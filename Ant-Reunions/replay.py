"""Replay this package offline with Python, Node.js and Lean 4.37.1."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
old = root / "Ant-Clock-Gap"
modules = ("Exterior","Tables","Mixed","Interior","Neighbors","Progressions",
           "Cross","Geometry","Semantics","Divergence","Meetings","Spectrum","Bridge")


def run(args, cwd=root, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    print(p.stdout, end="", flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    print("1. Clean Lean build", flush=True)
    lean = os.environ.get("LEAN","lean")
    env = dict(os.environ, LEAN_PATH=".")
    env.setdefault("LEAN_NUM_THREADS", "2")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copy2(old/"lean-toolchain",work)
        version = run([lean,"--version"],work,env)
        if "version 4.37.1," not in version:
            raise SystemExit("Use Lean 4.37.1 for the pinned replay.")
        for name in modules:
            src = (old if name in modules[:3] else root) / (name+".lean")
            shutil.copy2(src,work)
            print("Checking "+name+".lean",flush=True)
            out = run([lean,"-s65536","-DwarningAsError=true","-o",name+".olean",
                       name+".lean"],work,env)
            for flag in ("sorryAx","native_decide","ofReduceBool"):
                if flag in out:
                    raise SystemExit("Unexpected proof dependency "+flag)
            for line in src.read_text().splitlines():
                if line.startswith("#print axioms ") and ("'"+line.split()[-1]+"'") not in out:
                    raise SystemExit("Missing dependency check for "+line)
    print("2. Earlier finite ant checks and reconstruction of the input records",flush=True)
    run(["node","verify124.js","86","103","166","21"],old/"Ant-Classification")
    run([sys.executable,"-B","audit.py"],old)
    print("3. Geometry and arithmetic cross-checks",flush=True)
    run([sys.executable,"-B","audit_reunion.py"])
    print("4. Onset examples and six direct simulations",flush=True)
    run([sys.executable,"-B","examples.py"])
    print("5. Interactive example checks",flush=True)
    run(["node","check-explorer.js"])
    print("PASS. Sharp maximum 14. Spectrum 0, 1, 2, 3, 4, 8, 9, 14.")


if __name__ == "__main__":
    main()
