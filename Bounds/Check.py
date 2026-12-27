"""Verify the geometric census and all seven C++ receipts. Full run is long."""
from pathlib import Path
import subprocess as sp
import tempfile, sys, os, json

here=Path(__file__).resolve().parent
os.chdir(here)
receipts=json.loads(Path("cluster.json").read_text())
def check(args, saved):
    result=sp.check_output(args)
    expected=receipts[saved].encode() if saved in receipts else Path(saved).read_bytes()
    if result!=expected: raise ValueError(saved)
    print("OK",saved,flush=True)

check([sys.executable,"-B","Census.py"],"Census.txt")
if "--full" in sys.argv:
    with tempfile.TemporaryDirectory() as temp:
        exe=str(Path(temp)/"cluster")
        sp.run([os.environ.get("CXX","c++"),"-O3","-std=c++17","Cluster.cpp","-o",exe],check=True)
        for label,args in [
            ("3-early",    [3,0,28,1]),
            ("3-families", [3,0,28,2]),
            ("4-early",    [4,4,60,1]),
            ("4-families", [4,4,60,2]),
            ("5-early",    [5,4,20,4]),
            ("5-middle",   [5,4,20,3]),
            ("5-families", [5,4,20,2]),
        ]:
            check([exe,*map(str,args)],label+".txt")
