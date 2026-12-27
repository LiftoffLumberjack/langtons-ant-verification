# SPDX-License-Identifier: MIT
"""Optional challenge to the visit chart, with one starting square moved."""
from pathlib import Path
import subprocess
import sys
import tempfile

source = Path(__file__).with_name("EverySquare.lean").read_text(encoding="utf-8")
prefix = source.split("theorem start_check", 1)[0]
if prefix.count("[(1,3),(1,1)") != 1:
    raise ValueError("Cannot identify the exact starting pattern.")
probe = prefix.replace("[(1,3),(1,1)", "[(1,4),(1,1)") + """
theorem changed_rejected : checks (siteTest atlas) = false := by native_decide
#print axioms changed_rejected
end Ant
"""
with tempfile.TemporaryDirectory() as tmp:
    target = Path(tmp) / "ChangedSeed.lean"
    target.write_text(probe, encoding="utf-8")
    subprocess.run([sys.argv[1] if len(sys.argv)>1 else "lean", str(target)], check=True)
print("Confirmed that the original chart fails on the changed seed.")
