# SPDX-License-Identifier: MIT
"""Regenerate the four embedded certificates in temporary storage.
Optional explanation of provenance. The Lean checker never calls this file.
Run with Python 3.9+ from any directory.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
source = (base.parent / "EverySquare.lean").read_text(encoding="utf-8")
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    shutil.copytree(base / "kit", root / "kit")
    work = root / "formal"
    shutil.copytree(base / "formal", work)
    for script, name in [("builddata", "Tables"), ("genrays", "Rays"),
                         ("gendetours", "Alternatives"), ("genextra", "MoreData")]:
        subprocess.run([sys.executable, "-B", script + ".py"], cwd=work, check=True)
        fragment = (work / (name + ".lean")).read_text(encoding="utf-8")
        fragment = "\n".join(line for line in fragment.splitlines()
                            if not line.startswith("import ")).strip()
        if name == "Tables":
            head, rows, tail = fragment.split('"')
            fragment = (head + '(String.intercalate ";" [\n   "' +
                        '",\n   "'.join(rows.split(";")) + '"])' + tail)
        if source.count(fragment) != 1:
            raise RuntimeError("Embedded data mismatch in " + name)
        print("Matched", name)
print("The four regenerated certificate blocks match the Lean source.")
