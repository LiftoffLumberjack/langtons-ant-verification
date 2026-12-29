"""Which of these sufficient tests applies to an arbitrary integer point?
Run without arguments for a census. Run with x y for a single position.
"""
from pathlib import Path
from fractions import Fraction
from itertools import product
from collections import defaultdict,Counter
import os,sys
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise SystemExit('Enable assertions.')
from FirstReads import OFF,E,S
from joins import visits,rays,holes
from RingData import early,origin,period

families={}
labels={}
for j,(a,b,k) in enumerate(E.PLAN):
    for s in (-1,1):
        if b==1 and s!=(-1 if j%2==0 else 1):continue
        for m in OFF:
            idx=len(families)+1
            families[idx]=(j,s,m)
            labels[j,s,m]=idx
assert len(families)==128
rules=defaultdict(list)
grid=set(product(range(1,129),range(4),range(4)))
left=set(grid)

def integer_rows(name):
    return [tuple(map(int,r.split())) for r in Path(name).read_text().splitlines()]

for name,uncovered,N,size in [('witnesses.txt','plane-open.txt',237,1719),
                                ('extra.txt','extra-open.txt',30,42)]:
    cover=set()
    entries=integer_rows(name)
    assert len(entries)==N
    for idx,j,s,m,l,h,p,k,t,B,stop,method in entries:
        assert families[idx]==(j,s,m) and 32<=l<=144 and 32<=h<=144 and p in (1,2,4)
        assert (name=='extra.txt')==(method==3)
        for x,y in product(range(l%p,4,p),range(h%p,4,p)):
            key=idx,x,y
            assert key in left
            cover.add(key);left.remove(key)
        rules[idx].append((l,h,p,method))
    assert grid-cover==set(integer_rows(uncovered)) and len(cover)==size
jump=Path('jump.txt').read_text().splitlines()
assert jump[-1]=='18 residue pairs passed'
pairs=set()
for l in jump[1:-1]:
    x,y,start,end,*_=map(int,l.split())
    assert 118<=x<122 and 118<=y<124
    if y%2==0:assert end-start==(x+y+1)*(24*(x+y)+132)
    pairs.add((x%4,y%6))
assert pairs=={(x,y) for x,y in product(range(4),range(6)) if x%2 or not y%2}
for x,y in product(range(4),range(4)):
    if all((x,k%6) in pairs for k in range(y,12,4)):
        left.discard((124,x,y))
assert len(left)==279 and len(grid-left)==1769

def test(q):
    x,y=q
    if q in S:return 'Occupied in the eleven-mark start.'
    if q in holes:return 'Never encountered. Both holes persist.'
    if max(abs(x),abs(y))<=640:return 'Excluded by the finite square calculation.'
    for a,d,*_ in rays:
        c=0 if d[0] else 1
        k=(q[c]-a[c])//d[c]
        if k>=0 and tuple(u+k*v for u,v in zip(a,d))==q:
            return 'Proved to leave the same two omissions by rejoining the spiral.'
    if abs(abs(x)-abs(y))<=16:
        p,z=origin(q)
        if (p,z%period) in early:return 'Proved highway by diagonal strip certificates.'
    (n,j,kind,c,m),_,_=visits(q,(0,0))[0]
    assert n>=64
    a,b,_=E.PLAN[j]
    T=6076+256*n*n+2584*n+sum(32*(u+v*n)+k for u,v,k in E.PLAN[:j])
    T+=m+32*((a+b*n) if kind else c)
    if not kind:
        for s in (-1,1):
            if (j,s,m) not in labels:continue
            L=s*(c-int(b==2 or s<0)*n)
            H=n-L
            if min(L,H)<32:continue
            idx=labels[j,s,m]
            info=f'First contact {T}, family {idx}, L={L}, H={H}. '
            if idx==124 and L>=118 and H>=118 and (L%2 or not H%2):
                return info+'Proved highway by Jump.cpp.'
            for lo,hi,p,mode in rules[idx]:
                if L>=lo and H>=hi and (L-lo)%p==(H-hi)%p==0:
                    return info+f'Proved highway by insertion mode {mode} at ({lo},{hi}) with period {p}.'
            return info+'Unresolved by these tests.'
    return f'First contact {T}, residual ray (row {j}, fixed {kind}, copy {c}, offset {m}). Unresolved by these tests.'

if __name__=='__main__':
    if len(sys.argv)==3:
        q=tuple(map(int,sys.argv[1:]))
        result=test(q)
        if 'Unresolved' in result:
            for line in Path('probe.txt').read_text().splitlines():
                if q==tuple(map(int,line.split()[:2])):
                    result=result.split('Unresolved')[0]+'Proved highway by separate direct replay. '+line
        print(result)
    else:
        print('Covered',len(grid-left),'of',len(grid),'residue classes')
        print('Lower density',Fraction(len(grid-left),len(grid)))
        counts=Counter(i for i,j,k in left)
        print('Full families',128-len(counts),'partial',sum(n<16 for n in counts.values()),'untreated',sum(n==16 for n in counts.values()))
        print('Remaining classes in the main proof for L,H >= 144')
        print('label row sign offset Lmod4 Hmod4')
        for idx,u,v in sorted(left):print(idx,*families[idx],u,v)
