#!/usr/bin/env python3
"""Kill check for mutants.toml: every mutant must break the refinement build.

For each mutant: clone the repository into a fresh temporary directory (an APFS clone where
available), apply the textual change, re-extract the crate with Charon and Aeneas
(scripts/aeneas-extract.sh --write), and run `lake build` in refinement/. A mutant that still
builds survives, and the check fails. Needs charon and aeneas on PATH.
"""
import pathlib, shutil, subprocess, sys, tempfile, tomllib

root = pathlib.Path(__file__).resolve().parent.parent
mutants = tomllib.loads((root / "mutants.toml").read_text())["mutant"]

def clone(dst: pathlib.Path) -> None:
    # `cp -c` makes copy-on-write clones on APFS; fall back to a plain copy elsewhere.
    if subprocess.run(["cp", "-cR", str(root), str(dst)], capture_output=True).returncode != 0:
        shutil.copytree(root, dst, symlinks=True)

def build(work: pathlib.Path) -> bool:
    ex = subprocess.run([str(work / "scripts/aeneas-extract.sh"), "--write"],
                        capture_output=True, text=True)
    if ex.returncode != 0:
        return False
    b = subprocess.run(["lake", "build"], cwd=work / "refinement", capture_output=True, text=True)
    return b.returncode == 0

# Control: the unmutated clone must build, or a "kill" would mean nothing.
with tempfile.TemporaryDirectory() as tmp:
    work = pathlib.Path(tmp) / "repo"
    clone(work)
    if not build(work):
        sys.exit("FAIL: the unmutated clone does not build; no mutant result is meaningful")
    print("control builds")

only = set(sys.argv[1:])
survivors = []
for m in mutants:
    if only and m["name"] not in only:
        continue
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp) / "repo"
        clone(work)
        f = work / m["file"]
        text = f.read_text()
        if text.count(m["find"]) != 1:
            sys.exit(f"FAIL: {m['name']}: `find` must occur exactly once in {m['file']}")
        f.write_text(text.replace(m["find"], m["replace"]))
        if build(work):
            survivors.append(m["name"])
            print(f"SURVIVED {m['name']}")
        else:
            print(f"killed  {m['name']}")

if survivors:
    sys.exit(f"FAIL: {len(survivors)} mutant(s) survived: {', '.join(survivors)}")
print(f"OK: all {len(only) or len(mutants)} mutants killed")
