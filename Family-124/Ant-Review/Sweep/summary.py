"""Cross-check that the certificates cover every initially white site of the box.
Run scan.cpp, exceptions.py, and joins.py too. See Single.md."""
from joins import S,holes,rays,singles,shift
from itertools import product
from pathlib import Path
from collections import Counter
import sys
if not __debug__:raise RuntimeError("Enable assertions")
r=128
rows=Path(sys.argv[1] if len(sys.argv)>1 else 'additions.txt').read_text().splitlines()
expected={q for q,*_ in singles}|{(-5,-8)}
for a,d,*_ in rays:
    for i in range(128):
        z=shift(a,d,i)
        if max(map(abs,z))<=r:expected.add(z)
seen=set();left=set();hist=Counter()
for line in rows:
    x,y,i,end,t,mask,low,p,q=map(int,line.split())
    key=(x,y)
    assert key not in seen and end in (0,1) and mask in range(4)
    seen.add(key)
    if not end:left.add(key)
    else:hist[mask]+=1
assert seen==set(product(range(-r,r+1),repeat=2))-S-holes
assert left==expected and len(left)==244
print("Highways",sum(hist.values()),"including both former holes by certificate time",hist[3])
print("Same two omissions",len(left)+len(holes),"including the two unvisited placements")
print("Total possible additions",len(seen)+len(holes))
