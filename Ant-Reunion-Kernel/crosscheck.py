"""Independent sanity check of the finite examples, outside the proof."""
from collections import defaultdict
from pathlib import Path
import csv, re, sys
from itertools import product
from hashlib import sha256

D=((0,1),(1,0),(0,-1),(-1,0))
def walk(z,T,expect):
    black={z}
    path=[]
    x=y=d=0
    for n in range(T+104):
        if n==T:
            assert (x,y)==expect
            saved=black.copy()
        if n>=T: path.append((x,y,d))
        d=(d+(-1 if (x,y) in black else 1))%4
        black.symmetric_difference_update({(x,y)})
        dx,dy=D[d]
        x+=dx;y+=dy
    u,v=x-path[0][0],y-path[0][1]
    assert d==path[0][2] and abs(u)==abs(v)==2
    # Compare the two boards in the translating frame at every future read.
    diff=saved.symmetric_difference({(a-u,b-v) for a,b in black})
    limit=max((u*a+v*b for a,b in diff),default=-10**10)
    for a,b,_ in path:
        while u*a+v*b<=limit:
            assert (a,b) not in diff
            a+=u;b+=v
    def pose(t):
        q,i=divmod(t-T,104)
        assert q>=0
        a,b,h=path[i]
        return a+q*u,b+q*v,h
    return z,T,(u,v),pose
seeds={}
for src in sorted(Path(__file__).resolve().parent.glob('Witness*.lean')):
    for s in src.read_text(encoding='utf-8').splitlines():
        if s.startswith('private def '):
            tag,n=s.split()[2][0],int(s.split()[2][1:])
            x,y,_,t,p,h,b,c,m,l=map(int,re.findall(r'\d+',s.split(':=')[1]))
            seeds[tag,n]=walk((b-x,c-y),t,(m-x,l-y))
with open(Path(__file__).with_name('examples.csv'),newline='') as f:
    rows=list(csv.DictReader(f))
assert [int(r['count']) for r in rows]==list(range(18))+[104]
for row in rows:
    n=int(row['count'])
    a,t,d,F=seeds['a',n]
    b,s,e,G=seeds['b',n]
    assert (*a,*b)==tuple(int(row[c]) for c in ('x1','y1','x2','y2'))
    assert a!=b
    T=max(s,t)
    # Different displacements admit only finitely many equalities in each residue.
    times=[] if d!=e else [k for k in range(T,T+104) if F(k)==G(k)]
    assert n==len(times)
    print(n,a,b,T,'distinct drifts' if d!=e else 'equal drift')
print('All 19 distinct-board witnesses passed directly from the motion rule.')
