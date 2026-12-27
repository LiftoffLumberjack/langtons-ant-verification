"""Run the checks in a clean temporary copy. Pass --full and/or --lean for long runs."""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

if not __debug__: raise SystemExit("Enable assertions.")
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--full',action='store_true',help='regenerate all the long C++ and Python results')
ap.add_argument('--lean',action='store_true',help='also rebuild the Lean proof')
opt=ap.parse_args()
root=Path(__file__).resolve().parent
def check(command,receipt=None,err=None,src=None):
    print("Running",*command,flush=True)
    r=subprocess.run(command,cwd=d,check=True,input=(d/src).read_bytes() if src else None,
        stdout=subprocess.PIPE if receipt else None,stderr=subprocess.PIPE if err else None)
    for name,data in [(receipt,r.stdout),(err,r.stderr)]:
        if name:
            if data!=(root/name).read_bytes(): raise ValueError('output differs for '+name)
            (d/name).write_bytes(data)
def py(script,receipt=None,*args):
    check([sys.executable,'-B',script+'.py',*args],receipt)
def build(program,exe=None):
    check([os.environ.get('CXX','c++'),'-std=c++17','-O3',program+'.cpp','-o',exe or program])
def cpp(program,receipt,*args,err=None,src=None):
    build(program)
    check(['./'+program,*args],receipt,err,src)
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    for row in (root/'SHA256SUMS').read_text().splitlines():
        sha,name=row.split('  ',1)
        if Path(name).name!=name or hashlib.sha256((root/name).read_bytes()).hexdigest()!=sha:
            raise ValueError('invalid file '+name)
        shutil.copyfile(root/name,d/name)
    print('File checksums agree.',flush=True)
    py('Check',None,*(['--full'] if opt.full else []))
    py('compare')
    py('remote','remote.txt')
    py('Spacing','spacing.txt')
    py('MoreSpacing','more.txt')
    py('summary','summary.txt')
    py('exceptions','exceptions.txt')
    py('joins','joins.txt')
    if opt.full:
        py('Corners','corners.txt')
        py('Atlas','atlas.txt')
        py('Spirals','verified.txt')
        cpp('Motif','Motif.txt',src='seeds.txt')
        py('Recheck','recheck.txt')
        cpp('Corridors','corridors.txt')
        cpp('Placement','placements.txt','40','0','0',src='boards.txt')
        check(['./Placement','40','0','1'],'delete-log.txt',src='deleted.txt')
        cpp('Triple','triple5.txt','2','0','2300','60')
        cpp('Deletions','Deletions.txt','50')
        cpp('Early','Early.txt')
        cpp('Last','Last.txt')
        cpp('Next','Next88.txt','11999','88')
        cpp('Beyond','Beyond.txt','88',err='defer.log')
        cpp('Order','Order.txt','88',err='order.log')
        for name in ('QuickRepair','Second'):
            build(name,'QuickRepair')
            py('VerifyFinal',name+'.txt')
        cpp('scan','additions.txt')
        py('density','density.txt')
    if opt.lean: check(['sh','replay.sh'])
    print('PASS', 'full computations' if opt.full else 'short checks only', 'with Lean' if opt.lean else 'without Lean')
