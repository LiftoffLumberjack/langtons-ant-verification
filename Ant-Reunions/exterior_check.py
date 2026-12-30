"""Exact eventual equal-clock, equal-pose reunion check for exterior pairs.

Run python3 exterior_check.py [path/to/Ant-Classification]. Uses only standard Python.
Assumes the published classification theorem and its checked calculator data.
"""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Do not disable the assertions.")
path = (Path(sys.argv[1]) if len(sys.argv) > 1 else
        Path(__file__).resolve().parent /
        'Ant-Clock-Gap' / 'Ant-Classification')
html = (path / 'calculator.html').read_text(encoding='utf8')
data = json.loads(html.split('const f=makeClassifier(')[1].split(')\n// END')[0])
P, R = data['P'], data['R']
assert len(P) == 987 and len(R) == 32
assert all(len(row) == 8 and row[5] in (0, 1) for row in P)
assert all(len(row) == 13 and row[5] in (0, 1) for row in R)


def at(row, k=0):
    """Return (L, H, u, v, p, b, G) on the published progression."""
    L, H, T, u, v, p, b, f, dL, dH, dT, db, df = (row + [0]*5)[:13]
    L += dL*k
    H += dH*k
    n = L + H
    G = 256*n*n + 3064*n + 32*L + 8729 + T + f + k*(dT + df)
    return L, H, u, v, p, b + k*db, G


def events(word, u, v):
    """All feasible (p2-p1,b2-b1,G2-G1) and their multiplicities."""
    assert len(word) == 104 and abs(u) == abs(v) == 2
    # Each incoming heading is the step just taken to reach this pose.
    steps = dict(N=(0, 1), S=(0, -1), E=(1, 0), W=(-1, 0))
    poses = [(0, 0, word[0])]
    for direction in word[1:] + word[0]:
        x, y, _ = poses[-1]
        dx, dy = steps[direction]
        poses.append((x+dx, y+dy, direction))
    assert poses.pop() == (u, v, word[0])
    counts = Counter()
    for i, (x, y, d) in enumerate(poses):
        for j, (z, w, e) in enumerate(poses):
            if d != e:
                continue
            # q = complete periods elapsed on first run minus second.
            for dp in (-1, 0, 1):
                q, rem = divmod(dp + z - x, u)
                if rem == 0:
                    counts[dp, y-w+q*v, i-j+104*q] += 1
    return counts


C = {}
for drift, word in data['W'].items():
    uv = tuple(map(int, drift.split(',')))
    C[uv] = events(word, *uv)
assert len(C) == 4 and all(len(t) == 1169 and t[0, 0, 0] == 104 for t in C.values())
B, M = (max(abs(key[i]) for t in C.values() for key in t) for i in (1, 2))
assert (B, M) == (9, 446)

candidates = []


def check(a, b):
    if a[2:4] != b[2:4] or abs(a[5]-b[5]) > B or abs(a[6]-b[6]) > M:
        return
    delta = tuple(y-x for x, y in zip(a[4:], b[4:]))
    assert C[a[2:4]][delta] == 0, (a, b, delta)
    candidates.append((a[:2], b[:2], delta))


# Positive leading coefficient. The minimum first difference is at k = 0.
assert min(r[8]+r[9] for r in R) > 0
assert min(at(r, 1)[-1] - at(r)[-1] for r in R) == 178780 > M
box = [at(p) for p in P]
assert min(at(r, 16)[-1] for r in R) - max(p[-1] for p in box) == 3460 > M
# Covers pairs with at least one rectangle point. Same-ray pairs fail above.
for a, b in combinations(box, 2):
    check(a, b)
for r in R:
    for k in range(16):
        a = at(r, k)
        for b in box:
            check(a, b)
assert len(candidates) == 4

D = 192


def square(r):
    """D² G(k) = (a k + b)² + c. Leading coefficient fixed by contact."""
    g = at(r)[-1]
    a = D*16*(r[8]+r[9])
    b, rem = divmod(D*D*(at(r, 1)[-1]-g) - a*a, 2*a)
    assert rem == 0 and a > 0 and b > 0
    return a, b, D*D*g - b*b


stats = Counter()
rows = []
for (i, r), (j, t) in combinations(enumerate(R, 1), 2):
    if r[3:5] != t[3:5]:
        continue
    stats['equal drift'] += 1
    a, b, c = square(r)
    d, e, f = square(t)
    m = gcd(a, d)
    h = (b-e) % m
    assert 0 < h < m
    # If vertical separation starts too large and cannot decrease, stop.
    if ((t[6]-r[6] > B and t[11] >= 0 >= r[11]) or
            (r[6]-t[6] > B and r[11] >= 0 >= t[11])):
        continue
    stats['vertical range'] += 1
    # X=ak+b, Y=dl+e. Then s=X-Y is h mod m and X+Y >= b+e.
    # |s(X+Y) + c-f| <= M D² bounds s separately for either sign.
    bound = M*D*D
    lo = -max(0, (bound+c-f)//(b+e))
    hi = max(0, (bound+f-c)//(b+e))
    assert hi-lo < m
    s = lo + (h-lo) % m
    if s > hi:
        continue
    stats['possible difference'] += 1
    # D²(G2-G1) = f-c+s²-2s(ak+b). The remaining bound is linear.
    A, T = f-c+s*s-2*s*b, 2*s*a
    rows.append((i, j, s, a//m, -d//m, (s-b+e)//m, A//D**2, -T//D**2))
    assert A % D**2 == T % D**2 == 0
    if T < 0:
        A, T = -A, -T
    k_min = max(0, -((bound-A)//T))
    k_max = (bound+A)//T
    for k in range(k_min, k_max+1):
        l, rem = divmod(a*k+b-s-e, d)
        if not rem and l >= 0:
            stats['close clocks'] += 1
            check(at(r, k), at(t, l))

assert stats == {'equal drift': 137, 'vertical range': 47,
                 'possible difference': 7, 'close clocks': 4}
assert len(candidates) == 7
print('Distinct progressions', dict(stats))
print('Ray pair i,j (1-based), s, U,V,W,A,T for Uk+Vl=W and G2-G1=A+Tk')
for row in rows:
    print(row)
print('Pairs inside both bounds and (delta p, delta b, delta G)')
for record in candidates:
    print(record)
print('PASS. All seven miss. No distinct exterior pair has recurrent pose agreement.')
