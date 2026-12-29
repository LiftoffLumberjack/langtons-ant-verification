"""Run the combined certificate checks. See README.md for the four modes."""
import argparse,hashlib,os,subprocess,sys,tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit('Enable assertions, and unset PYTHONOPTIMIZE.')
parser=argparse.ArgumentParser(description=__doc__)
group=parser.add_mutually_exclusive_group()
group.add_argument('--quick',action='store_true',help='check saved data and summation logic, no C++')
group.add_argument('--new',action='store_true',help='replay the new proofs only, assuming the earlier results')
group.add_argument('--full',action='store_true',help='include the expensive finite search through radius 640')
args=parser.parse_args()
for line in Path('SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise ValueError('File differs from manifest: '+name)
print('Manifest passed.',flush=True)
def run(cmd,ref=None,data=None):
    print('Running',Path(cmd[0]).name,*cmd[1:],flush=True)
    out=subprocess.check_output(cmd,input=data)
    if ref and out!=Path(ref).read_bytes():
        raise ValueError('Output differs from '+ref)
    return out
def py(script,ref=None,*params):
    return run([sys.executable,'-B',script+'.py',*params],ref)
if not args.quick and not args.new:
    subprocess.run([sys.executable,'-B','previous.py']+(['--full'] if args.full else []),check=True)
py('Rows')
py('Sweep')
py('West')
py('CheckAxis','AxisCounts.txt')
if not args.quick:
    with tempfile.TemporaryDirectory() as folder:
        def replay(name,ref,data=None):
            exe=str(Path(folder)/name)
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',name+'.cpp','-o',exe],check=True)
            run([exe],ref,data)
        for name in ('Triangle','Return','Split','Half'):
            replay(name,'half.txt' if name=='Half' else name+'.txt')
        replay('Timing','timing.txt')
        replay('Axis','AxisLog.txt',py('AxisData'))
        replay('East','EastLog.txt',Path('EastData.txt').read_bytes())
        replay('Network','NetworkLog.txt',Path('NetworkData.txt').read_bytes())
py('Complete','complete.txt','--check')
py('Complete','limits.txt','--limits')
py('Complete','rays.txt','--rays')
py('Examples','examples.txt')
print(Path('complete.txt').read_text(),end='')
print('PASS.', 'Saved receipts only.' if args.quick else 'New checks replayed.' if args.new else 'Including finite search.' if args.full else 'Using prior finite search receipts.')
