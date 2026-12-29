"""Quick mode checks saved counts and the unchanged rays.
--full repeats the highway computations as well. This takes several minutes.
"""
import os,re,sys,subprocess as sp,tempfile
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise RuntimeError("Enable assertions.")
outer=int(next((s for s in sys.argv[1:] if s.isdigit()),'640'))
assert outer>=192 and outer%64==0
full='--full' in sys.argv
py=[sys.executable,'-B']
def verify(args,fn):
    actual=sp.check_output(args)
    if actual!=Path(fn).read_bytes(): raise ValueError(fn)
    print('Matched',fn,flush=True)
for script,receipt in [('exceptions.py','exceptions.txt'),('joins.py','joins.txt'),('summary.py','summary.txt')]:
    verify([*py,script],receipt)
sp.run([*py,'ReplayJoins.py',str(outer)],check=True)
mask=[0]*8
highways=65792
same=246
steps=0
with tempfile.TemporaryDirectory() as temp:
    exe=Path(temp)/'scan'
    if full:
        options=[os.environ.get('CXX','c++'),'-O3','-std=c++17']
        sp.run([*options,'scan.cpp','-o',str(exe)],check=True)
        verify([str(exe)],'additions.txt')
        sp.run([*options,'Annulus.cpp','-o',str(exe)],check=True)
    for r in range(192,outer+1,64):
        fn=f'r{r}.txt'
        if full: verify([str(exe),str(r-64),str(r)],fn)
        lines=Path(fn).read_text().splitlines()
        assert len(lines)==10
        n=4*64*(2*r-63)-128
        assert lines[0].startswith(f'annulus ({r-64},{r}] trials {n} unchanged 128 baseline-reads ')
        k=0
        for j in range(8):
            v=int(re.fullmatch(rf'mask {j}: (\d+)',lines[j+1]).group(1))
            k+=v;mask[j]+=v
        assert k==n
        x=re.fullmatch(rf'highways {n} unresolved 0 moves (\d+) max (\d+) at \((-?\d+),(-?\d+)\)',lines[9])
        elapsed,longest,a,b=map(int,x.groups())
        assert r-64<max(abs(a),abs(b))<=r and elapsed>=longest>0
        steps+=elapsed
        highways+=n
        same+=128
assert highways+same==(2*outer+1)**2-11 and highways==2*outer*(2*outer+1)
print('Through',outer,'highways',highways,'same omissions',same)
print('From radius 129 only, mask totals',mask,'moves',steps)
print('Through certificate, both holes',41329+mask[3]+mask[7],'including old square')
print('After contact, radius 129 outward, origin',sum(mask[4:]),'all three targets',mask[7])
