"""Cross-check the inventory directly from logged certificates. Python 3.9+."""
from pathlib import Path
from collections import Counter
import os,sys
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise SystemExit('Enable assertions.')
def read(name,n):
    return [tuple(map(int,line.split())) for line in Path(name).read_text().splitlines()[n:]]
families=Path('families.log').read_text().splitlines()
closed=set(map(int,families[0].split()[3:]))
assert len(closed)==95 and closed<=set(range(1,129))
rays=read('Sweep/rays.txt',1)
anchors=[]
for *_,x,y,u,v in read('Sweep/first-reads.txt',5):
    k=(640-max(abs(x),abs(y)))//4+1
    anchors.append((x+k*u,y+k*v,u,v))
assert len(set(anchors))==len(anchors)==8720 and len(set(rays))==len(rays)==24933
masks={r:255 for r in anchors}
logged=[];n=0
for line in Path('rays.log').read_text().splitlines():
    if line.startswith('proof '):
        i,k,p,K,B,extra,stop,side,drift,method=map(int,line.split()[1:])
        assert p in [1,2,4,8] and 0<=k<p and 0<=i<len(anchors)
        r=anchors[i]
        for j in range(k,8,p):
            assert masks[r] & (1<<j)
            masks[r]^=1<<j
        n+=1
    if line.startswith('original '):logged.append(tuple(map(int,line.split()[1:])))
assert n==10774
out=[];table=Counter()
for f,x,y,u,v in rays:
    m=(0 if f in closed else 255) if f else masks[x,y,u,v]
    table['main' if f else 'special','full' if m==0 else 'none' if m==255 else 'partial']+=1
    if m:out.append((f,x,y,u,v,m))
assert out==logged and len(out)==8721
print('Rows by group and exclusion status',sorted(table.items()))
print('Open rows',len(out),'of',len(rays))
print('Open residue classes modulo eight',sum(bin(r[-1]).count('1') for r in out))
if '--csv' in sys.argv:
    import csv
    with open('remaining.csv','w',newline='') as stream:
        w=csv.writer(stream)
        w.writerow(('family','x','y','dx','dy','open_mask'))
        w.writerows(out)
