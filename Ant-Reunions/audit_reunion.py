"""Independent integer audit, including the exterior comparison and viewer data."""
from pathlib import Path
import json
import re

import examples
from exterior_check import C, R, at, box, data

root = Path(__file__).resolve().parent
drift = {"sw":(-2,-2), "se":(2,-2), "nw":(-2,2), "ne":(2,2)}
words = re.findall(r'\| \.(\w+) => "([NEWS]{104})"', (root/"Geometry.lean").read_text())
assert len(words) == 4
assert {','.join(map(str,drift[k])):v for k,v in words} == data["W"]
expected = {4:14,12:9,20:3,28:2,44:2,60:2,68:3,76:3,84:3,92:8,100:4,108:2,
            116:1,124:4,132:3,140:2,244:1,252:2}
for uv,table in C.items():
    assert max(n for key,n in table.items() if any(key)) == 17
    assert all(table[-a,-b,-g] == n for (a,b,g),n in table.items())
    assert {g:n for (a,b,g),n in table.items() if a == b == 0 and g > 0 and g%8 == 4} == expected
print("PASS  Four 104-letter words. Geometric maximum apart from identity is 17.")
print("Frequencies by positive lag congruent to 4 modulo 8", sorted(expected.items()))

sw = C[-2,-2]
def clock(n,l):
    return 256*n*n+6838*n+157085-140*l


def rows(z):
    for d in range(-9,10):
        n,r = divmod(d-31-z[5],4)
        if r == 0 and n%2 == 1 and n >= 59:
            yield d,n


def small(z,d,n):
    for l in range(30,n-28,4):
        g = clock(n,l)-z[-1]
        if abs(g) <= 446:
            yield (l,n-l),z[:2],d,g,sw[z[4],d,-g]


finite = [y for z in box if z[2:4]==(-2,-2) for d,n in rows(z) for y in small(z,d,n)]
assert sorted(finite) == [((34,51),(58,27),0,116,1), ((38,47),(58,27),0,-444,0),
                          ((50,39),(62,27),0,12,9)]
print("Mixed finite comparisons",finite)
tails = {tuple(r[:2]):r for r in R if r[3:5]==[-2,-2]}
assert set(tails) == {(150,21),(150,25),(150,27),(26,167)}
assert all(r[5] == 0 and r[11]%8 == 0 for r in tails.values())
# For fixed d the row n varies affinely with k. The two extreme clock
# differences are at most quadratic. Three evaluations certify their
# affine formulas. At each k these bounds enclose every admissible L.
bounds = {}
for key,r in tails.items():
    if key == (150,25):
        assert (r[6],r[11]) == (69,0)
        continue
    for d,n0 in rows(at(r)):
        ends = []
        for k in range(3):
            z = at(r,k)
            n = n0-k*(r[11]//4)
            assert z[5]+31+4*n == d and n%2 == 1
            ends.append((clock(n,n-29)-z[-1],clock(n,30)-z[-1]))
        lo,hi = ends[0]
        a,b = ends[1][0]-lo,ends[1][1]-hi
        assert ends[2] == (lo+2*a,hi+2*b)
        bounds[key,d]=(lo,a,hi,b)
        if (key,d) not in [((150,21),0),((150,21),8)]:
            assert (lo>446 and a>=0) or (hi< -446 and b<=0)
assert len(bounds) == 8
assert bounds[(150,21),0][2:] == (-198268,24)
lo,a,hi,b = bounds[(150,21),8]
assert (lo,a,hi,b) == (-24424,3560,-8464,4120)
assert hi+b < -446 and lo+7*a > 446
off = [y for k in range(2,7) for y in small(at(tails[150,21],k),8,173+4*k)]
assert len(off)==7 and [p for p in off if p[-1]]==[((86,103),(166,21),8,176,2)]
print("Mixed off-row comparisons",off)
for g in expected:
    for lag in (-g,g):
        s=(lag-4)//8+24784
        w=abs(s)
        k,a = 70*w-23*s,3*w-s
        assert 0<=a<=k and 3*k-70*a==s
        z = at(tails[150,21],k)
        assert clock(z[0]+21,30+4*a)-z[-1]==lag
assert {0,*expected.values()} == {0,1,2,3,4,8,9,14}
print("PASS  All 36 signed lags, mixed rows and exact spectrum.")
html = (root/"Ant-Reunions.html").read_text(encoding="utf8")
pairs = json.loads(html.split("const data = ")[1].split(";")[0])
word = html.split("const word = '")[1].split("'")[0]
assert len(pairs)==5
for pair,m in zip(pairs,[14,14,2,1,9]):
    records=[]
    for l,h,t,x,y in pair:
        records.append(examples.onset(l,h))
        assert records[-1] == (t,x,y,word)
    start=max(r[0] for r in records)
    a,b=[list(examples.poses(r,start))[:104] for r in records]
    assert sum(p==q for p,q in zip(a,b)) == m
    if m==14:
        assert sum(p[:2]==q[:2] for p,q in zip(a,b)) == 28
        assert a[37]==a[41] and a[37][2]=='S'
print("PASS  All ten viewer input records compared with the unrotated onset formulas.")
