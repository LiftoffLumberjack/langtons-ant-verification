"""Extract the precontact templates and the complete candidate checklist."""
from pathlib import Path
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
here=Path(__file__).resolve().parent
base=here if (here/'joins.py').exists() else here.parent.parent/'next'/'Bounds'
sys.path.insert(0,str(base))
from joins import E,edge,words,table,rays

def sign(x):
    return 1 if x>0 else -1

def move(p,m):
    return tuple(x+4*m*sign(x)for x in p)

def origin(p):
    m=(max(map(abs,p))-125)//4
    return move(p,-m),m

def templates():
    for x,y,dx,dy,ex,ey,a,b,row,fixed,i,bit in E.templates(words):
        for c in (0,a-1):
            assert max(abs(x+ex*c),abs(y+ey*c))<=28
        assert max(abs(dx+b*ex),abs(dy+b*ey),abs(dx),abs(dy))<=4
    assert edge<=30
    print(sum(map(len,table.values())))
    for (x,y),lst in table.items():
        for rec in lst:
            print(x,y,*map(int,rec))

# One base for every ray of interest. Its first mark strictly outside
# the old box is move(p,1).
phases=sorted((x,y)for x,y in product(range(-128,129),repeat=2)
              if max(abs(x),abs(y))>=125 and abs(abs(x)-abs(y))<=16)
assert len(phases)==528
period=60
joins=set()
for a,d,old,new in rays:
    if all(d):
        assert d==tuple(4*sign(x)for x in a)
        p,m=origin(a)
        assert m<0 and p in phases and move(p,m)==a
        joins.add(p)
assert len(joins)==4

# earliest[p,j] is the start index of a certified progression which
# contains every subsequent index congruent to j modulo the common period.
early={}
cases=[]
for line in (here/'RingWitness.txt').read_text().splitlines():
    x,y,k,width,r,t=row=tuple(map(int,line.split()))
    p,m=origin((x,y))
    assert m>=0 and move(p,m)==(x,y) and p in phases and p not in joins
    assert 1<=r<=6 and period%r==0
    for j in range(m%r,period,r):
        early[p,j]=min(m,early.get((p,j),m))
    cases.append(row)
witnesses=len(cases)
for (p,j),m in sorted(early.items()):
    for n in range(j or period,m,period):
        cases.append((*move(p,n),0,0,0,0))

if __name__=='__main__':
    templates()
    print(len(cases))
    for row in cases:
        print(*row)
