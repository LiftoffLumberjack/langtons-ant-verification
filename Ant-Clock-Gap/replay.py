"""Offline verification. Python 3.9+, Node.js and Lean 4.37.1 (Std only)."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    print(p.stdout, end="", flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    print("1. Replay of the published finite ant checks", flush=True)
    run(["node","verify124.js","82","15","82","17"], root/"Ant-Classification")
    print("2. Independent normalization and exact Python checks", flush=True)
    run([sys.executable,"-B","audit.py"], root)
    print("3. Fresh Lean build", flush=True)
    lean = os.environ.get("LEAN","lean")
    env = dict(os.environ, LEAN_PATH=".")
    env.setdefault("LEAN_NUM_THREADS", "2")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copy2(root/"lean-toolchain",work)
        version = run([lean,"--version"],work,env)
        if "version 4.37.1," not in version:
            raise SystemExit("Use Lean 4.37.1 for the pinned replay.")
        for name in ("Mixed","Exterior","Tables","Ordered","Result"):
            shutil.copy2(root/(name+".lean"),work)
            print("Checking "+name+".lean",flush=True)
            out = run([lean,"-s65536","-DwarningAsError=true","-o",name+".olean",
                       name+".lean"],work,env)
            for flag in ("sorryAx","native_decide","ofReduceBool"):
                if flag in out:
                    raise SystemExit("Unexpected proof dependency "+flag)
            if name == "Result":
                for thm in ("gap","no_sync","only_four","realize_four"):
                    if "'Gap."+thm+"'" not in out:
                        raise SystemExit("Missing audit for "+thm)
    print("PASS. The clock formulas exclude zero and give the sharp gap of four.")


if __name__ == "__main__":
    main()
