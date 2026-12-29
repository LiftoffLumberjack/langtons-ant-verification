"""Build an exact checklist of proved axis classes, including finite gaps."""
from pathlib import Path
from math import lcm
from RingData import templates
if not __debug__:raise SystemExit('Enable assertions.')
here=Path(__file__).resolve().parent
witnesses=[tuple(map(int,line.split())) for line in (here/'AxisWitness.txt').read_text().splitlines()]
period=lcm(*(4*w[4] for w in witnesses))
axes=[(1,0),(-1,0),(0,1),(0,-1)]
covered={}
for x,y,k,w,p,t,u in witnesses:
    R=max(abs(x),abs(y))
    a=(x//R,y//R)
    assert a in axes and (x,y)==(R*a[0],R*a[1])
    for j in range(R%(4*p),period,4*p):
        assert (a,j) not in covered
        covered[a,j]=R
cases=witnesses.copy()
for (a,j),R in sorted(covered.items()):
    for r in range(641+(j-641)%period,R,period):
        cases.append((a[0]*r,a[1]*r,0,0,0,0,0))
def applies(q):
    x,y=q
    return (x==0 or y==0) and (x<=0 or x%48 not in (12,28))
for a in axes:
    for j in range(period):
        r=j+period
        assert ((a,j) in covered)==applies((a[0]*r,a[1]*r))
assert period%48==0 and len(covered)*24==95*period
if __name__=='__main__':
    templates()
    print(len(cases))
    for row in cases:print(*row)
