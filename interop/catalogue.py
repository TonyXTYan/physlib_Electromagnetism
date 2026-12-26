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

if __package__:
    from . import family
else:
    import family

HERE = Path(__file__).resolve().parent
HOST = HERE.parent
PROJECTS = json.loads((HERE / "projects.json").read_text(encoding="utf-8"))
COMBINED = HERE / "combined"
LIBRARIES = json.loads((COMBINED / "sources.json").read_text(encoding="utf-8"))
SOURCES = {**PROJECTS, **LIBRARIES}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile(r"[0-9a-f]{40}")
COMBINED_THEOREMS = {"PhyslibInterop." + name for name in (
    "gap_ordinary", "boosted_gap", "carrier_eq_phasor", "beam_vacuumPhoton", "photon_gap",
)}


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


def bridges():
    with (HERE / "bridges.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    expected = set(LIBRARIES) | {"tau", "lean4em"}
    require({r["project"] for r in rows} == expected, "incomplete family catalogue")
    require({SOURCES[r["project"]]["repo"].split("/")[-1]
             for r in rows if r["evidence"] == "bridge"} == family.REQUIRED,
            "missing sibling bridge")
    for r in rows:
        p = SOURCES[r["project"]]
        require(SHA.fullmatch(p["rev"]) and SHA.fullmatch(p["reviewed"]["LICENSE"]),
                f'{p["name"]}: missing revision or licence review')
        require(all(r.values()) and int(r["line"]) > 0 and r["evidence"] in {"bridge", "import"},
                f"bad bridge row {r}")
    return rows


def path_for(p, module):
    prefix = p.get("vendor", {}).get(module.split(".")[0], p.get("root", ""))
    return str(Path(prefix) / (module.replace(".", "/") + ".lean"))


def search(rows, words):
    for r in rows:
        p = SOURCES[r["project"]]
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
    require(len(expected) == sum(r["evidence"] != "source" for r in rows),
            "duplicate theorem in audit")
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
    if bridge == "Combined":
        require(COMBINED_THEOREMS <= local, f"missing combined results {COMBINED_THEOREMS - local}")
    require(found and found == expected.keys(), f"missing imports {expected.keys() - found}")
    print(f"Checked {len(found)} imported and {len(local)} local theorems")


def combined_paths():
    """Only the six sibling packages may be replaced by path dependencies."""
    projects, external = family.check(HOST.parent)
    require((COMBINED / "lean-toolchain").read_text().strip() ==
            (HOST / "lean-toolchain").read_text().strip(), "combined toolchain mismatch")
    manifest = (COMBINED / "lake-manifest.json").read_bytes()
    resolved = pins(manifest)
    require(resolved.keys() == projects.keys() | external.keys(), "unexpected combined packages")
    paths = {}
    for entry in json.loads(manifest)["packages"]:
        key = entry["name"]
        if key in projects:
            path = (COMBINED / entry.get("dir", "")).resolve()
            require(entry["type"] == "path" and path == (HOST.parent / projects[key]).resolve(),
                    f"{key}: expected sibling checkout")
        else:
            path = COMBINED / ".lake/packages" / key
            url, rev, subdir = resolved[key]
            require(entry["type"] == "git" and (url, subdir, rev) == external[key]
                    and family.checkout_head(path) == rev, f"{key}: combined pin mismatch")
        paths[key] = path
    return paths, resolved


def check_module_owners(paths):
    """Detect one package shadowing another on the compiled module search path."""
    owners = {}
    for package, directory in paths.items():
        base = directory / ".lake/build/lib/lean"
        for file in base.rglob("*.olean"):
            module = file.relative_to(base)
            owner = owners.setdefault(module, package)
            require(owner == package, f"{module} belongs to both {owner} and {package}")
    print(f"{len(owners)} compiled module paths, no duplicates")


def check_combined(rows):
    """Check source links, licences and transitive axioms at the combined resolution."""
    require(str(COMBINED / ".lake/build/lib/lean") in os.environ.get("LEAN_PATH", "").split(os.pathsep),
            "run with lake env from interop/combined")
    paths, resolved = combined_paths()
    check_module_owners({**paths, "Interop": COMBINED})
    for key in sorted({r["project"] for r in rows}):
        p = SOURCES[key]
        package = p.get("package", "maxwell_helmholtz" if key == "lean4em" else key)
        directory = paths[package]
        if resolved[package][1]:
            require(resolved[package][:2] == ("https://github.com/" + p["repo"], p["rev"]),
                    f"{key}: source changed")
        files = {f.name for f in directory.iterdir()
                 if f.name.upper().startswith(("NOTICE", "LICENCE", "LICENSE"))}
        require(files == set(p["reviewed"]), f"{key}: review licence and notice files again")
        for file, digest in p["reviewed"].items():
            blob = subprocess.check_output(["git", "hash-object", file], cwd=directory, text=True)
            require(blob.strip() == digest, f"{key}: changed {file}")
        for r in rows:
            if r["project"] != key:
                continue
            path = path_for(p, r["module"])
            source = (directory / path).read_bytes()
            original = subprocess.check_output(
                ["git", "--no-replace-objects", "show", f'{p["rev"]}:{path}'], cwd=directory)
            require(original == source, f"{key}: source differs from permalink for {path}")
            lines = source.decode().splitlines()
            line = int(r["line"])
            require(line <= len(lines) and r["name"].split(".")[-1] in lines[line - 1],
                    f'{r["name"]}: stale source location')
        print(f'{p["name"]} {p["rev"][:12]} {p["licence"]}')
    check_axioms(rows, "Combined", os.environ)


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
    sub.add_parser("combined", help="check all six libraries in one compiled Lake project")
    audit = sub.add_parser("audit")
    audit.add_argument("key", choices=PROJECTS)
    audit.add_argument("repo", nargs="?", type=Path)
    audit.add_argument("--port", action="store_true", help="try the OpenAI Math type annotation")
    args = parser.parse_args()
    rows = catalogue()
    if args.action == "search":
        search(rows + bridges(), args.words)
    elif args.action == "combined":
        # The two Lean4EM results probed here are direct imports in Quantum Optics.
        imported = [r for r in rows if r["project"] in {"tau", "lean4em", "maxwell"}
                    and r["evidence"] != "source"]
        check_combined(imported + bridges())
    else:
        probe(args.key, args.repo, rows, args.port)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        raise SystemExit(str(err)) from err
