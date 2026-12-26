"""Search candidate theorems and check selected imports against the current Lake project."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HOST = HERE.parent
PROJECTS = json.loads((HERE / "projects.json").read_text(encoding="utf-8"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile(r"[0-9a-f]{40}")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalogue():
    with (HERE / "theorems.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    seen = set()
    for key, p in PROJECTS.items():
        require(SHA.fullmatch(p["rev"]) and SHA.fullmatch(p["mathlib"]), f"{key}: missing pin")
        require(p["licence"] in {"MIT", "Apache-2.0"} and
                str(Path(p["root"]) / "LICENSE") in p["reviewed"], f"{key}: review licence")
        require(all(SHA.fullmatch(h) for h in p["reviewed"].values()), f"{key}: missing review")
        require(any(r["project"] == key and r["evidence"] != "source" for r in rows),
                f"{key}: no tested declarations")
    for r in rows:
        key, name, stage = r["project"], r["name"], r["evidence"]
        require(key in PROJECTS and all(r.values()) and int(r["line"]) > 0, f"bad row {r}")
        require((key, name) not in seen, f"duplicate {name}")
        seen.add((key, name))
        expected = "port" if key == "openai" else "probe"
        if "package" in PROJECTS[key]:
            expected = "import"
        require(stage in {"source", expected}, f"{name}: invalid evidence")
        if stage in {"port", "probe"}:
            require(r["module"] in PROJECTS[key]["modules"], f"{name}: missing probe")
    return rows


def path_for(p, module):
    prefix = p.get("vendor", {}).get(module.split(".")[0], p["root"])
    return str(Path(prefix) / (module.replace(".", "/") + ".lean"))


def search(rows, words):
    for r in rows:
        p = PROJECTS[r["project"]]
        text = " ".join([*r.values(), p["name"], p["licence"]]).casefold()
        if all(w.casefold() in text for w in words):
            print(f'{r["name"]} [{p["name"]}, {r["evidence"]}, {p["licence"]}]')
            print(f'  {r["statement"]} {r["reuse"]}')
            print(f'  https://github.com/{p["repo"]}/blob/{p["rev"]}/'
                  f'{path_for(p, r["module"])}#L{r["line"]}')


def pins(manifest):
    packages = json.loads(manifest)["packages"]
    require(len({p["name"] for p in packages}) == len(packages), "duplicate Lake package")
    return {p["name"]: (p.get("url", "").removesuffix(".git"), p.get("rev"), p.get("subDir"))
            for p in packages}


def validate_source(key, p, rows, repo):
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args])

    rev, root = p["rev"], Path(p["root"])

    def read(path):
        return git("show", f"{rev}:{path}")

    for path, digest in p["reviewed"].items():
        actual = git("rev-parse", f"{rev}:{path}").decode().strip()
        require(actual == digest, f"{path}: licence or provenance changed, review again")
        if Path(path).name == "LICENSE":
            marker = b"Apache License" if p["licence"] == "Apache-2.0" else b"MIT License"
            require(marker in read(path)[:256], f"{path}: unexpected licence header")
    for folder in {Path(path).parent for path in p["reviewed"]} | {root, Path(".")}:
        tree = f"{rev}:{folder}" if folder.parts else rev
        for file in git("ls-tree", "--name-only", tree).decode().splitlines():
            if file.upper().startswith(("LICENSE", "LICENCE", "NOTICE")):
                require(str(folder / file) in p["reviewed"], f"unreviewed {folder / file}")

    lean = read(root / "lean-toolchain").decode().strip()
    deps = pins(read(root / "lake-manifest.json"))
    require(lean == p["lean"], f"{key}: toolchain record is stale")
    for name in ("mathlib", "Physlib"):
        require(deps.get(name, (None, None))[1] == p[name.lower()], f"{key}: stale {name} pin")
    for r in rows:
        line = read(path_for(p, r["module"])).decode().splitlines()[int(r["line"]) - 1]
        require(r["name"].split(".")[-1] in line, f'{r["name"]}: stale source location')

    host = pins((HOST / "lake-manifest.json").read_bytes())
    conflicts = sorted(n for n in deps.keys() & host.keys() if deps[n] != host[n])
    if lean != (HOST / "lean-toolchain").read_text().strip():
        conflicts.append("Lean")
    if p.get("vendoredPhyslib"):
        conflicts.append("vendored Physlib")
    if "package" in p:
        package = p["package"]
        require(host.get(package) == ("https://github.com/" + p["repo"], rev, None),
                f"{package} dependency changed")
        if "hostPhyslib" in p:
            require(host.get("Physlib") == ("https://github.com/TonyXTYan/physlib",
                    p["hostPhyslib"], None), "unreviewed Physlib override")
            require(deps.get("Physlib") == ("https://github.com/leanprover-community/physlib",
                    p["physlib"], None), "unreviewed upstream Physlib source")
            conflicts = [item for item in conflicts if item != "Physlib"]
            print(f'{package} uses host Physlib {p["hostPhyslib"][:12]} instead of {p["physlib"][:12]}')
        require(not conflicts, "incompatible dependency pins: " + ", ".join(conflicts))
        require(git("rev-parse", "HEAD").decode().strip() == rev, f"wrong {package} checkout")
        require(not git("status", "--porcelain", "--", package, package + ".lean", *p["reviewed"],
                        "lean-toolchain", "lake-manifest.json"), f"dirty {package} sources")
    print(f'{p["name"]} {rev[:12]} {p["licence"]} | remaining pin differences: '
          + (", ".join(conflicts) or "none"), flush=True)
    return read


def check_axioms(rows, bridge, env):
    expected = {r["name"]: r["module"] for r in rows if r["evidence"] != "source"}
    modules = sorted(set(expected.values()) | {bridge})
    output = subprocess.check_output(["lean", "--run", "scout/Inventory.lean", *modules],
                                     cwd=HOST, env=env, text=True)
    found = set()
    local = set()
    for r in csv.DictReader(io.StringIO(output), delimiter="\t"):
        name, module = r["name"], r["module"]
        if module == bridge and r["kind"] == "theorem":
            local.add(name)
        elif name in expected:
            require(module == expected[name] and r["kind"] == "theorem", f"wrong origin: {name}")
            found.add(name)
        else:
            continue
        extra = set(filter(None, r["axioms"].split(", "))) - ALLOWED
        require(not extra, f"{name}: forbidden axioms {extra}")
        print(f'{name}: {r["axioms"] or "no axioms"}')
    require(local, "no bridge theorems checked")
    require(found and found == expected.keys(), f"missing imports {expected.keys() - found}")
    print(f"Checked {len(found)} external and {len(local)} bridge theorems")


def probe(key, repo, rows, port):
    p = PROJECTS[key]
    rows = [r for r in rows if r["project"] == key]
    if "package" in p:
        repo = HOST / ".lake/packages" / p["package"]
    require(repo and os.environ.get("LEAN_PATH"), "use lake env and supply a source repository")
    require(not port or key == "openai", "--port only applies to openai")
    read = validate_source(key, p, rows, repo)
    if "package" in p:
        check_axioms(rows, p["bridge"], os.environ)
        return

    # Only materialise the listed files from the reviewed revision. Never run an
    # external Lake configuration or add its package tree to the host search path.
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        flags = ["-DautoImplicit=false"] if key in {"openai", "atlas"} else [
            "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
        for mod in p["modules"] + [p["bridge"]]:
            path = Path(tmp) / (mod.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            if mod == p["bridge"]:
                data = (HERE / "probes" / path.name).read_bytes()
            else:
                data = read(path_for(p, mod))
                if port and mod.endswith(".ExtendedLorentz"):
                    # One type annotation in exists_local_retarded_branch at the pinned revision.
                    old = b"isOpen_Ioi.mem_nhds hsign"
                    require(data.count(old) == 1, "review the OpenAI Math port again")
                    data = data.replace(old, "(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hsign".encode())
            path.write_bytes(data)
            print("Building", mod, flush=True)
            subprocess.run(["lean", "-j2", *flags, "--root", tmp, "-o",
                            path.with_suffix(".olean"), path], cwd=HOST, env=env, check=True)
        check_axioms(rows, p["bridge"], env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("search").add_argument("words", nargs="*")
    audit = sub.add_parser("audit")
    audit.add_argument("key", choices=PROJECTS)
    audit.add_argument("repo", nargs="?", type=Path)
    audit.add_argument("--port", action="store_true", help="try the OpenAI Math type annotation")
    args = parser.parse_args()
    rows = catalogue()
    if args.action == "search":
        search(rows, args.words)
    else:
        probe(args.key, args.repo, rows, args.port)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        raise SystemExit(str(err)) from err
