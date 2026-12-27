#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the research bundle. No package installation or downloads."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent


def require(value, message):
    if not value:
        raise RuntimeError(message)


def integrity(folder):
    listed = set()
    for line in (folder / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        f = (folder / name).resolve()
        require(folder in f.parents and f not in listed, "Invalid manifest entry " + name)
        require(hashlib.sha256(f.read_bytes()).hexdigest() == digest, "Mismatch in " + name)
        listed.add(f)
    require(listed, "Empty manifest")
    print("Verified", len(listed), "file digests in", folder.name, flush=True)


def run(folder, *argv, compare=None):
    print("Checking", " ".join(Path(a).name for a in argv), flush=True)
    env = os.environ.copy()
    for key in ("PYTHONOPTIMIZE", "LEAN_PATH"):
        env.pop(key, None)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    result = subprocess.run(argv, cwd=folder, env=env, check=True,
                            stdout=subprocess.PIPE if compare else None)
    if compare:
        require(result.stdout.splitlines() == (folder / compare).read_bytes().splitlines(),
                "Transcript differs from " + compare)
        print("Matched", compare, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--suite", choices=["all", "integrity", "formal", "survey", "density"], default="all")
    p.add_argument("--lean", default="lean", help="Lean 4.19.0 executable or absolute path")
    args = p.parse_args()
    py = (sys.executable, "-B")
    integrity(BASE)
    integrity(BASE / "formal")
    with tempfile.TemporaryDirectory(prefix="ant-") as d:
        root = Path(d) / "checks"
        shutil.copytree(BASE, root)
        src, formal, comp, density = (root / n for n in ("source", "formal", "computational", "density"))
        run(root, *py, "check_rows.py")
        run(src, *py, "figures.py")
        for f in sorted(src.iterdir()):
            if f.suffix in (".csv", ".svg"):
                require(f.read_bytes() == (BASE / "source" / f.name).read_bytes(), "Figure mismatch " + f.name)
        if args.suite in ("formal", "all"):
            run(formal, "sh", "verify.sh", args.lean)
            run(formal, *py, "generation/check_data.py")
            run(formal, *py, "negative_control.py", args.lean)
        if args.suite in ("survey", "all"):
            run(comp, *py, "verify.py")
            run(comp, *py, "Ant-Crosscheck.py", compare="crosscheck-output.txt")
        if args.suite in ("density", "all"):
            run(density, *py, "Verify-Density.py", "--replay", compare="verify-density.txt")
            exe = Path(d) / "check-samples"
            run(density, "c++", "-O3", "-std=c++17", "Check-Samples.cpp", "-o", str(exe))
            run(density, str(exe), compare="samples.txt")
    print("PASS | " + args.suite)


if __name__ == "__main__":
    main()
