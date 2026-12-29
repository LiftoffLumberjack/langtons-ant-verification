"""Alternative count by triangular lattice sums. Does not read the sieve program or its output."""
import sys, csv, math
from fractions import Fraction
from pathlib import Path
from collections import Counter
if not __debug__: raise ValueError('Enable assertions')
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'Sweep'))
from Complete import rules,limits
from Census import offset
from RingData import cases, move, origin
from joins import rays as rejoins
assert [max(map(abs,a)) for a,*_ in rejoins]==[15,13,13,10,15,14,10,9]
labels=set(map(int,(root/'families.log').read_text().splitlines()[1].split()[-33:]))
assert len(labels)==33
with (root/'remaining.csv').open() as stream:
    next(stream)
    rows=[tuple(map(int,r)) for r in csv.reader(stream)]
assert labels=={r[0] for r in rows if r[0]}
assert Counter(r[0] for r in rows if r[0])==Counter({i:sum(limits[i])-64 for i in labels})
assert all(m==255 for f,x,y,u,v,m in rows if f)
# Count all points in each incomplete family, subtract all its proved rectangles.
def triangle(n):return (n+1)*(n+2)//2 if n>=0 else 0
def main(R):
    t=0
    for i in labels:
        N=(R-offset[i])//4
        t+=triangle(N-64)
        for l,h,p,q,name in rules[i]:
            assert q%p==0 and 240%q==0
            for a in range(l,l+q,p):
                assert offset[i]+4*(a+h)<=3500
                t-=triangle((N-a-h)//q)
    return t
# Expand the original individual diagonal witnesses at actual coordinates.
R0=4096
ring=set()
for x,y,c,b,p,t in cases:
    if p:
        for j in range(0,2000,p):
            z=move((x,y),j)
            if max(map(abs,z))>R0+960:break
            ring.add(z)
    else:ring.add((x,y))
    assert max(abs(x),abs(y))<R0
counts=Counter()
for f,x,y,u,v,m in rows:
    if f:continue
    for j in range(8):
        if not (m>>j)&1:continue
        for k in range(j,2000,8):
            z=(x+u*k,y+v*k);r=max(map(abs,z))
            if r>R0+960:break
            if z not in ring:counts[r]+=1
def special(R):
    if R>R0+960:
        cycles,delta=divmod(R-R0,960)
        return special(R0+delta)+cycles*(special(R0+960)-special(R0))
    return sum(v for r,v in counts.items() if r<=R)
def total(R):return main(R)-main(640)+special(R)
for R,v in [(640,0),(1024,522599),(2048,2409648),(4096,6309593),(10000,17553576),(100000,188955764),(1000000,1902977639),(1000000000,1904467258889)]:
    assert total(R)==v,(R,total(R),v)
    print(R,total(R))
assert all(main(r+960)-main(r)==1587420 for r in range(R0,R0+960))
assert Fraction(total(R0+960)-total(R0),960)==Fraction(60943,32)
print('PASS. Alternative aggregate count and linear coefficient')
