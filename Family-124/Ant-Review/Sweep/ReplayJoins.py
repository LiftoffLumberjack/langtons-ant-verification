"""Separate replay of every unchanged addition in the chosen annulus.
The exact visit-template reduction used by joins.py is in TurnWords.md.
"""
from joins import rays,shift,certify
import sys
if not __debug__:raise RuntimeError('Enable assertions')
outer=int(sys.argv[1]) if len(sys.argv)>1 else 640
lo=128
if outer<=lo or outer%64: raise ValueError('Use an outer radius multiple of 64 above 128.')
seen=set()
for a,d,old,new in rays:
    def radius(p):return max(map(abs,p))
    assert radius(shift(a,d,1))==radius(a)+4
    # Each increasing extremal coordinate has stride four outward.
    assert any(abs(x)==radius(a) and x*s>0 and abs(s)==4 for x,s in zip(a,d))
    k=0
    while radius(shift(a,d,k))<=outer:
        p=shift(a,d,k)
        if radius(p)>lo:
            assert p not in seen
            certify(p,(0,0),old,new)
            seen.add(p)
        k+=1
for r in range(lo+64,outer+1,64):
    n=sum(r-64<radius(p)<=r for p in seen)
    assert n==128
    print('Replayed',n,'joins in',r-64,'< radius <=',r)
assert len(seen)==2*(outer-lo)
print('PASS. All',len(seen),'additions still miss exactly (-3,3) and (-2,9).')
