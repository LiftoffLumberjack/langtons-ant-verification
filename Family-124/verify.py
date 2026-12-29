"""Run in Ant-Ray-Check with Python 3.9+, assertions enabled. No network."""
import argparse,csv,hashlib,subprocess,sys,tempfile,zipfile,shutil,os
from pathlib import Path
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise SystemExit('Enable assertions')
root=Path(__file__).resolve().parent
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--source',action='store_true',help='reconstruct masks, progressions and joins in a temporary copy')
args.add_argument('--walks',action='store_true',help='compile and replay the new C++ checks')
opt=args.parse_args()
def check(b,s):
    if not b:raise SystemExit('Check failed: '+s)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
check(sha(root/'Ant-Review.zip')=='65a02355e09bcd51942626cdba4baed1b4e26260b6ac1c177a4decf5416b6a95','historical archive')
for line in (root/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1);check(sha(root/n)==h,n)
with tempfile.TemporaryDirectory() as t:
    w=Path(t)
    for f in root.iterdir():
        if f.is_file() and f.suffix in ('.cpp','.py','.zip','.csv','.txt'):shutil.copyfile(f,w/f.name)
    with zipfile.ZipFile(w/'Ant-Review.zip') as z:
        z.extractall(w)
    ar=w/'Ant-Review'
    rays=(ar/'Sweep/rays.txt').read_text().splitlines()[1:]
    check([' '.join(row.split()[1:]) for row in rays]==(w/'rays.txt').read_text().splitlines(),'plain ray list')
    check((ar/'remaining.csv').read_bytes()==(w/'remaining.csv').read_bytes(),'archived 8721')
    def py(*a,ref=None):
        print('Running',*a,flush=True)
        b=subprocess.check_output([sys.executable,'-B',*a],cwd=w)
        if ref:check(b.splitlines()==(root/ref).read_bytes().splitlines(),ref)
    py('overlap.py','Ant-Review',ref='overlap.log')
    py('audit.py')
    py('reconcile.py',ref='summary.log')
    for f in ('status.csv','tails.csv'):check(sha(w/f)==sha(root/f),f)
    if opt.source:
        py('Ant-Review/recount.py','--csv')
        check((ar/'remaining.csv').read_bytes()==(w/'remaining.csv').read_bytes(),'recount')
        py('Ant-Review/Sweep/verify.py','--quick')
        py('Ant-Review/Sweep/CheckAnnulus.py','640')
        py('Ant-Review/Sweep/ReplayJoins.py','704',ref='joins704.log')
        py('sieve.py','Ant-Review','--csv')
        check(sha(w/'progressions.csv')==sha(root/'progressions.csv'),'sieve')
        py('crosscheck.py','Ant-Review')
    if opt.walks:
        def run(name,inp,out,*params):
            print('Building and running',name,flush=True)
            subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3',name+'.cpp','-o',name],cwd=w,check=True)
            with open(w/out,'wb') as dst, open(w/inp,'rb') as src:
                subprocess.run([str(w/name),*params],stdin=src,stdout=dst,cwd=w,check=True)
        py('select_points.py')
        (w/'subset.txt').write_bytes(subprocess.check_output([sys.executable,'-B','subset.py'],cwd=w))
        run('rays','rays.txt','matches.csv','380','56000000')
        check(sha(w/'matches.csv')==sha(root/'matches.csv'),'rejoins')
        run('direct','subset.txt','direct.csv')
        check(sha(w/'direct.csv')==sha(root/'direct.csv'),'second implementation')
        run('test','points.txt','all.csv')
        py('reconcile.py','all.csv',ref='summary.log')
        check(sha(w/'highways.csv')==sha(root/'highways.csv'),'full replay')
    print('PASS', 'with source recomputation' if opt.source else '', 'with walk replay' if opt.walks else '')
