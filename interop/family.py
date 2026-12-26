"""Compare resolved Lake pins across sibling checkouts without running Lake."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from graphlib import CycleError, TopologicalSorter


REQUIRED = {
    "physlib_ColdAtoms", "physlib_Electromagnetism", "physlib_QuantumMechanics",
    "physlib_QuantumOptics", "physlib_Relativity", "physlib_StatisticalMechanics",
}


def read(path):
    try:
        return path.read_text(encoding="utf-8").strip()
    except (OSError, UnicodeError):
        raise ValueError(f"cannot read {path.parent.name}/{path.name}") from None


def package_name(entry, folder):
    name = entry.get("name") if isinstance(entry, dict) else None
    if not isinstance(name, str) or not name.strip():
        raise ValueError(f"{folder} has a missing package name")
    return name


def checkout_head(path):
    if not (path / ".git").exists():
        return None
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD"], cwd=path,
            stderr=subprocess.DEVNULL, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def check(root):
    folders = {p.name for p in root.glob("physlib_*") if p.is_dir()}
    missing = REQUIRED - folders
    if missing:
        raise ValueError("missing checkouts " + ", ".join(sorted(missing)))

    toolchain = None
    projects, dependencies, pins = {}, {}, {}
    for folder in sorted(folders):
        directory = root / folder
        lean = read(directory / "lean-toolchain")
        if not lean or (toolchain and lean != toolchain):
            raise ValueError(f"{folder} has a missing or incompatible lean-toolchain")
        toolchain = lean
        try:
            manifest = json.loads(read(directory / "lake-manifest.json"))
        except json.JSONDecodeError:
            raise ValueError(f"{folder}/lake-manifest.json is invalid JSON") from None
        project = package_name(manifest, folder)
        if project in projects:
            raise ValueError(f"{folder} duplicates {projects[project]} package {project}")
        projects[project] = folder
        dependencies[project] = set()
        if not isinstance(manifest.get("packages"), list):
            raise ValueError(f"{folder} has no package list")
        for entry in manifest["packages"]:
            name = package_name(entry, folder)
            if name in dependencies[project]:
                raise ValueError(f"{folder} has duplicate package {name}")
            dependencies[project].add(name)
            url, rev = entry.get("url"), entry.get("rev")
            if (entry.get("type") != "git" or not isinstance(url, str) or not url.strip()
                    or not isinstance(rev, str) or not re.fullmatch("[0-9a-fA-F]{40}", rev)):
                raise ValueError(f"{folder} lacks a resolved Git pin for {name}")
            pin = (url.rstrip("/").removesuffix(".git"), entry.get("subDir"), rev.lower())
            previous, source = pins.setdefault(name, (pin, folder))
            if previous != pin:
                raise ValueError(f"{folder} and {source} have incompatible pins for {name}")
        for name in ("Physlib", "mathlib"):
            if name not in dependencies[project]:
                raise ValueError(f"{folder} lacks {name}")

    # Lake lists inherited dependencies too. Only sibling manifests supply outgoing edges.
    try:
        TopologicalSorter(dependencies).prepare()
    except CycleError as error:
        raise ValueError("dependency cycle " + " -> ".join(error.args[1])) from None
    for name in sorted(projects.keys() & pins.keys()):
        (_, _, rev), source = pins[name]
        head = checkout_head(root / projects[name])
        if head and head != rev:
            print(f"warning: {source} pins {projects[name]} at {rev[:12]}, "
                  f"checkout HEAD is {head[:12]}")
    print(f"{len(projects)} checkouts, {toolchain}, {len(pins)} compatible Git pins")
    return projects, {name: pin for name, (pin, _) in pins.items() if name not in projects}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="parent of the physlib_* checkouts")
    try:
        check(parser.parse_args().directory)
    except ValueError as error:
        parser.exit(1, f"error: {error}\n")
