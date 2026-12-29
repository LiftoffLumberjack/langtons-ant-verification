"""Independent integer-index comparison of the eight patterns with Ant-Review.
Usage: python3 -B overlap.py path/to/Ant-Review
"""
from pathlib import Path
import csv,sys,re
from collections import Counter
if not __debug__: raise SystemExit("Run with assertions")
root=Path(sys.argv[1]); sweep=root/'Sweep'
R=[(-15,-9,-4,-4),(-9,6,-4,4),(0,-9,4,-4),(10,8,4,4),(-8,-15,0,-4),(10,-2,4,0),(-8,-14,0,-4),(9,-2,4,0)]
Q={(-7,-9),(-5,-8),(-4,10),(1,12),(3,1),(5,-4),(-5,2)}
holes={(-3,3),(-2,9)}
def pt(r,i):
    x,y,u,v=r
    return x+i*u,y+i*v
def norm(p):return max(map(abs,p))
def start(r,L):return max(0,(L-norm(r[:2]))//4+1)
def advance(r,i):return (*pt(r,i),*r[2:])
def hits(A,B):
    x,y,u,v=A
    a,b,s,t=B
    X=a-x;Y=b-y
    D=u*t-v*s
    if D:
        i,j=X*t-Y*s,X*v-Y*u
        return i%D==0 and j%D==0 and i//D>=0 and j//D>=0
    if X*v!=Y*u:return False
    assert (s,t) in ((u,v),(-u,-v))
    n,k=(X,u) if u else (Y,v)
    return n%k==0 and ((u,v)==(s,t) or n//k>=0)
assert not any(hits(A,B) for i,A in enumerate(R) for B in R[:i])
def rows(path):return [tuple(map(int,r.split())) for r in path.read_text().splitlines()[1:]]
source=rows(sweep/'rays.txt')
with (root/'remaining.csv').open() as f:
    it=csv.reader(f);next(it)
    kept=[tuple(map(int,r)) for r in it]
assert len(set(source))==len(source)==24933 and len(kept)==8721
assert len(set(e[:-1] for e in kept))==len(kept) and set(e[:-1] for e in kept)<=set(source)
for A in [r[1:] for r in source]+R:
    assert all(c in (0,4,-4) for c in A[2:])
    assert norm(pt(A,1))==norm(A[:2])+4
assert min(norm(e[1:3]) for e in source)>640 and all(norm(q)<=640 for q in Q|holes)
overlap=[(f,A,B) for f,*row in source for A in [tuple(row)] for B in R if hits(A,B)]
assert not overlap,overlap
print("zero intersections in all",len(source)*len(R),"ray pairs, including",len(kept)*len(R),"open-row pairs")
tails={advance(r,start(r,640)) for r in R}
special=[tuple(map(int,row.split()[-4:])) for row in (sweep/'first-reads.txt').read_text().splitlines()[5:]]
assert len(special)==8720
found=[(i+1,advance(a,start(a,640))) for i,a in enumerate(special) if advance(a,start(a,640)) in tails]
assert len(found)==8 and set(a for i,a in found)==tails
print('one-based special row after header, first member outside B(640), stride',found)
old=[]
for line in (sweep/'joins.txt').read_text().splitlines()[:8]:
    x,y,u,v,k=map(int,re.findall(r'-?\d+',line))
    old.append((x,y,u,v))
assert set(old)=={advance(r,int(i in (1,2))) for i,r in enumerate(R)}
def within(rs,L):
    points=[pt(r,k) for r in rs for k in range(start(r,L))]
    assert len(set(points))==len(points)
    return set(points)
for j in [128,552,640]:
    new=within(R,j);orig=within(old,j)
    assert not (new&(Q|holes))
    assert new-orig=={(0,-9),(-9,6)} and orig<new
    print('radius',j,'new',len(new),'old',len(orig),'all reached exceptions',len(new|Q),'incl invisible',len(new|Q|holes))
rows0=[tuple(map(int,r.split())) for r in (sweep/'additions.txt').read_text().splitlines()]
assert {r[:2] for r in rows0 if r[3]==0}==within(R,128)|Q
assert sum(r[3] for r in rows0)==65792
count=65792
for j in range(192,641,64):
    receipt=(sweep/f'r{j}.txt').read_text().splitlines()
    n=(2*j+1)**2-(2*(j-64)+1)**2
    non=len(within(R,j)-within(R,j-64))
    assert non==128 and receipt[0].startswith(f'annulus ({j-64},{j}] trials {n-non} unchanged {non} ')
    assert receipt[-1].startswith(f'highways {n-non} unresolved 0 ')
    count+=n-non
assert count==1639680 and count+len(new|Q|holes)==1281**2-11
print('through radius 640 highway receipts',count,'same holes',len(new|Q|holes))
# Independently count first-read positions on S in the two published time windows.
S={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),(-6,-6),(4,1),(0,6)}
x=y=0; dx,dy=0,1
black=set(S); eligible=set()
for t in range(5000000):
    q=x,y
    if q not in S: eligible.add(q)
    if q in black:
        black.remove(q); dx,dy=-dy,dx
    else:
        black.add(q);dx,dy=dy,-dx
    x+=dx;y+=dy
    if t+1 in (300000,5000000):
        maxradius=max(map(norm,eligible)); exc=eligible&(within(R,maxradius)|Q)
        print('time',t+1,'eligible',len(eligible),'max radius',maxradius,'matches',len(exc),'outside B(552)',sorted(e for e in exc if norm(e)>552),flush=True)
        assert (len(eligible),len(exc))==((73274,257) if t<300000 else (1242579,1099))
