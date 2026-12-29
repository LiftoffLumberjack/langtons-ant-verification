"""Reproduce the certificates in this directory. See README.md for costs and scope."""
from pathlib import Path
import argparse, hashlib, os, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit("Run with assertions enabled and PYTHONOPTIMIZE unset.")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--full', action='store_true', help='also replay the large finite search and the earlier density check')
args = parser.parse_args()
for record in Path('SHA256SUMS').read_text().splitlines():
    digest, name = record.split('  ', 1)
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

def diagonal():
    data=[list(map(int,s.split())) for s in Path('additions.txt').read_text().splitlines()]
    points={(x,y) for x,y,t,h,*_ in data if abs(x)==abs(y) and h==1}
    assert len(points)==511
    assert points=={(x,s*x) for x in range(-128,129) for s in (-1,1)}-{(-3,3),(-6,-6)}

with tempfile.TemporaryDirectory() as folder:
    def build(name):
        exe=str(Path(folder)/name)
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',name+'.cpp','-o',exe],check=True)
        return exe
    py('FirstReads','first-reads.txt')
    py('Sweep')
    run([build('Plane')],'plane-open.txt',Path('witnesses.txt').read_bytes())
    run([build('Extra')],'extra-open.txt',Path('extra.txt').read_bytes())
    run([build('Jump')],'jump.txt')
    run([build('RingsProof')],'RingLog.txt',py('RingData'))
    py('RingCounts','RingCounts.txt')
    py('Assess','remaining.txt')
    py('Census','census.txt')
    py('CheckEdges','edges.txt')
    diagonal()
    py('Departure','departure.txt')
    py('CheckAnnulus','through640.txt','640')
    probe=build('Probe')
    outputs=b''.join(run([probe,str(x),str(y)]) for x,y in [(-641,622),(3999,-8028),(3999,-8024)])
    assert outputs==Path('probe.txt').read_bytes()
    if args.full:
        py('density','density.txt')
        py('CheckAnnulus',None,'640','--full')
print('PASS. Full replay.' if args.full else 'PASS. Used saved finite search receipts. Run --full to regenerate them.')
