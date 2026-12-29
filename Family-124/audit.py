"""Verify the exported geometry and Tables 6 to 8 using Python's standard library.
Run next to progressions.csv and Ant-Review.zip. This check does not certify dynamics.
"""
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction
from zipfile import ZipFile
import io, csv, hashlib
if not __debug__: raise RuntimeError('Run without optimization')
here=Path(__file__).resolve().parent
source=here/'Ant-Review.zip'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='65a02355e09bcd51942626cdba4baed1b4e26260b6ac1c177a4decf5416b6a95'
with ZipFile(source) as archive:
    raw=archive.read('Ant-Review/remaining.csv').decode()
rows=[tuple(map(int,r)) for r in list(csv.reader(io.StringIO(raw)))[1:]]
assert len(rows)==8721
period={};classes=defaultdict(dict);slope=Counter();frequencies=Counter()
radii=(640,1024,2048,4096,10000,100000,1000000,1000000000)
expected=(0,522599,2409648,6309593,17553576,188955764,1902977639,1904467258889)
counts=Counter();last=0;finite=Counter();infinite=set()
with (here/'progressions.csv').open() as stream:
    reader=csv.reader(stream)
    assert next(reader)==['source_row','family','x','y','dx','dy','terms']
    for r in reader:
        i,f,x,y,u,v=map(int,r[:6]);assert 1<=i<=len(rows)
        g,a,b,dx,dy,m=rows[i-1]
        assert f==g
        j,p=((x-a)//dx,u//dx) if dx else ((y-b)//dy,v//dy)
        assert 0<=j<p and (a+j*dx,b+j*dy,dx*p,dy*p)==(x,y,u,v)
        assert p==period.setdefault(i,p) and j not in classes[i]
        assert all(m & (1<<((j+p*t)%8)) for t in range(8))
        start=max(abs(x),abs(y));step=4*p
        assert start==max(abs(a),abs(b))+4*j>640
        assert max(abs(x+u),abs(y+v))==start+step
        terms=None if r[6]=='inf' else int(r[6])
        classes[i][j]=terms
        if terms is None:
            infinite.add(i);frequencies[p]+=1;slope[bool(f)]+=Fraction(1,step)
        else:
            assert terms>0
            finite[i]+=terms;last=max(last,start+(terms-1)*step)
        for R in radii:
            n=max(0,1+(R-start)//step)
            counts[R]+=n if terms is None else min(n,terms)
assert frequencies=={4:23271,8:9856,12:3696,16:3296,120:6495}
assert slope=={True:Fraction(26457,16),False:Fraction(8029,32)}
assert tuple(counts[r] for r in radii)==expected
assert len(classes)==8478 and len(infinite)==8423
assert sum(len(r) for r in classes.values())==48634
assert last==1289 and sum(finite.values())==17607
assert sum(v for i,v in finite.items() if i not in infinite)==3204
assert classes[309]=={0:24,1:24,2:24,3:24} and 866 not in classes
assert classes[101]=={0:None,1:24,2:None,3:24}
assert rows[308]==(9,670,532,4,0,255)
assert all(i in infinite for i,r in enumerate(rows,1) if r[0]==0)
print('PASS. Source hash, row mapping, masks, within-row disjointness, Tables 6–8 and examples.')
print('243 empty rows, 55 finite-only rows containing 3,204 sites, 8,423 infinite rows.')
print('The infinite rows contain an additional 14,403 sites in finite pieces.')

# Extra geometry check, independent of first-read proofs. For rays in a common
# residue bucket a collision must occur at the same radius r0+4t on both.
from itertools import combinations
with ZipFile(source) as archive:
    inventory=[tuple(map(int,line.split())) for line in archive.read('Ant-Review/Sweep/rays.txt').decode().splitlines()[1:]]
assert len(inventory)==len(set(inventory))==24933
assert {row[:5] for row in rows}<=set(inventory)
detours=[(-15,-9,-4,-4),(4,-13,4,-4),(-13,10,-4,4),(10,8,4,4),
         (-8,-15,0,-4),(-8,-14,0,-4),(10,-2,4,0),(9,-2,4,0)]
groups=defaultdict(lambda:defaultdict(dict))
for f,x,y,u,v in inventory+[(-1,*d) for d in detours]:
    r=max(abs(x),abs(y))
    assert (f==-1 or r>640) and max(abs(u),abs(v))==4 and max(abs(x+u),abs(y+v))==r+4
    t,m=divmod(r,4)
    group=groups[m,x%4,y%4][u,v]
    intercept=x-t*u,y-t*v
    assert intercept not in group
    group[intercept]=t
for bucket in groups.values():
    for ((u,v),left),((w,z),right) in combinations(bucket.items(),2):
        a,b=u-w,v-z
        # At an intersection (c-x,d-y) must be t times (a,b).
        possible=defaultdict(list)
        for (x,y),t0 in left.items():possible[b*x-a*y].append((x,y,t0))
        for (c,d),t1 in right.items():
            for x,y,t0 in possible.get(b*c-a*d,()):
                t,rem=divmod(c-x,a) if a else divmod(d-y,b)
                assert rem or t<max(t0,t1)
print('PASS. All 24,933 review rays and the eight detour rays are mutually disjoint.')
