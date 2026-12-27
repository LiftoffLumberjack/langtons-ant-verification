"""Replay the 9f and 9g proofs offline, using Python 3.9+ and C++17."""
from pathlib import Path
import argparse, difflib, hashlib, os, subprocess, sys, tempfile
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
    raise RuntimeError("Disable Python optimization. Assertions are required.")
root=Path(__file__).resolve().parent
chart=root/'chart'/'proof'
inputs=chart/'inputs'
strip=root/'strip'/'proof'
controls=root/'controls'
fresh=root/'fresh'
py=[sys.executable,'-B']
def log(*a):print(*a,flush=True)
def integrity():
    for row in (root/'SHA256SUMS').read_text().splitlines():
        h,name=row.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=h:
            raise ValueError('Mismatch in '+name)
    log('PASS file hashes')
def run(cwd,args):
    return subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,check=True).stdout
def compare(path,output):
    text=path.read_text()
    if text!=output:
        delta=difflib.unified_diff(text.splitlines(True),output.splitlines(True),fromfile=path.name,tofile="computed")
        print(''.join(delta)[:2500])
        raise ValueError('Receipt mismatch for '+str(path))
    log('PASS',path.relative_to(root))
def compile_cpp(src,*extra):
    exe=tmp/src.stem
    subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-UNDEBUG',*extra,src,'-o',exe],cwd=tmp,check=True)
    return exe
def demo():
    compare(controls/'demo.log',run(controls,py+['demo.py']))
def quick():
    compare(controls/'window.log',run(tmp,[compile_cpp(controls/'window.cpp')]))
    compare(chart/'audit_chart.log',run(chart,py+['audit_chart.py',inputs]))
    compare(chart/'challenge.log',run(chart,py+['challenge.py']))
def bands():
    compare(strip/'receipt.txt',run(strip,py+['bands.py',inputs]))
def alternate():
    log('Rebuilding the independent solver and replaying both targets for each reference')
    subprocess.run(py+[fresh/'verify.py',inputs],cwd=tmp,check=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--short',action='store_true',help='Recheck stored case coverage, finite trees and common suffix only')
    args=parser.parse_args()
    log('Running verify.py compare')
    integrity()
    compare(controls/'reconcile.log',run(controls,py+['reconcile.py']))
    log('PASS compare')
    log('Running results.py')
    subprocess.run(py+['results.py'],cwd=root,check=True)
    log('Running check_tail.py inputs')
    subprocess.run(py+['check_tail.py',inputs],cwd=root,check=True)
    if args.short:
        log('PASS short checks only. The two large exclusions were not rerun.')
    else:
        log('Running verify.py review')
        integrity()
        with tempfile.TemporaryDirectory() as d:
            tmp=Path(d).resolve()
            demo()
            quick()
            bands()
            alternate()
        log('PASS review')
        log('PASS article checks and review')
