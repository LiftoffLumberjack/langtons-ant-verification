#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the spiral exceptions from scan.cpp. See Single.md and TurnWords.md.
Derived from Payden Miller's MIT-licensed check13.py (LICENSE)."""
from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

FIXED = {(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),(-6,-6)}
PLAN = [(2,1,108),(1,1,181),(7,2,69),(6,2,181),(2,1,44),(3,1,181),
        (3,1,44),(3,1,69),(7,2,181),(8,2,69),(2,1,108),(4,1,69)]
OFFSETS = {32:0,108:64,181:204,69:609,44:1115}
def turn(x, y, u, v, bit):
    u, v = (-v, u) if bit else (v, -u)
    return x + u, y + v, u, v


def simulate(length):
    blacks = SEED.copy()
    pose = (0, 0, 0, 1)
    for _ in range(length):
        point = pose[:2]
        bit = int(point in blacks)
        yield (*pose, bit)
        blacks ^= {point}
        pose = turn(*pose, bit)


def draw(pose, word):
    path = []
    for bit in word:
        path.append((*pose, bit))
        pose = turn(*pose, bit)
    return path, pose


def templates(words):
    # In lap n the actual pose equals pose shifted by (dx*n, dy*n).
    pose = (14, -14, 0, 1)
    dx, dy = 4, -4
    for block, (a, b, k) in enumerate(PLAN):
        assert 0 <= a <= 8 and b >= 0 and k != 32
        assert dx % 4 == dy % 4 == 0
        if a or b:
            path, end = draw(pose, words[32])
            ex, ey = end[0] - pose[0], end[1] - pose[1]
            assert pose[2:] == end[2:] and (ex, ey) == (4*pose[2], 4*pose[3])
            for i, (x, y, _, _, bit) in enumerate(path):
                yield x, y, dx, dy, ex, ey, a, b, block, 0, i, bit
            pose = (pose[0] + a*ex, pose[1] + a*ey, *pose[2:])
            dx, dy = dx + b*ex, dy + b*ey
        path, pose = draw(pose, words[k])
        for i, (x, y, _, _, bit) in enumerate(path):
            yield x, y, dx, dy, 0, 0, 1, 0, block, 1, i, bit
    assert pose == (18, -18, 0, 1) and (dx, dy) == (4, -4)


def table(words):
    data = defaultdict(list)
    for x, y, dx, dy, ex, ey, a, b, block, fixed, i, bit in templates(words):
        # Use the axis along which repetitions have zero displacement.
        swap = bool(ex or (fixed and not dx))
        p, q, f, j, w = (y, x, dy, dx, ex) if swap else (x, y, dx, dy, ey)
        assert all(v % 4 == 0 for v in (f, j, w))
        p, q, f, j, w = p//4, q//4, f//4, j//4, w//4
        assert abs(f) == 1 and abs(j) <= 1 and max(abs(p), abs(q)) <= 7
        if not fixed:
            assert abs(w) == 1 and abs(b + j*w) <= 1
        data[x % 4, y % 4].append((swap, p, q, f, j, w, a, b, block, fixed, i, bit))
    return data


def verify(cases):
    global SEED
    samples=[]
    common=None
    for SEED in cases:
        trace=list(simulate(10000))
        candidates=[t for t in range(8200) if trace[t][:4]==(14,-14,0,1) and
                    ''.join('RL'[r[-1]] for r in trace[t:t+32])=='RRRRLLLLRLRRRRLRLLLLRRRRLRLLLLRL']
        assert len(candidates)==1,(SEED,candidates)
        start=candidates[0]
        prefix=defaultdict(list)
        for x,y,_,_,bit in trace[:start]:
            prefix[x,y].append(bit)
        assert all(max(abs(x//4),abs(y//4))<=7 for x,y in set(prefix)|SEED)
        words={k:[row[-1] for row in trace[start+t:start+t+k]] for k,t in OFFSETS.items()}
        if common is None: common=words
        assert words==common
        samples.append((SEED,start,prefix))
    data=table(common)
    tested=0
    # A clipped pair has both magnitudes at most 46. Check the entire box.
    for X, Y in product(range(-46, 47), repeat=2):
        for rx, ry in product(range(4), repeat=2):
            visits = []
            for swap, p, q, f, j, w, a, b, block, fixed, i, bit in data[rx, ry]:
                normal, tangent = (Y, X) if swap else (X, Y)
                n = f * (normal - p)
                if n < 0:
                    continue
                d = tangent - q - j*n
                c = w*d
                if fixed:
                    if d != 0:
                        continue
                elif not 0 <= c < a + b*n:
                    continue
                visits.append((n, block, fixed, c, i, bit))
            visits.sort()
            assert all(u[:-1] != v[:-1] for u, v in zip(visits, visits[1:]))
            point = (4*X + rx, 4*Y + ry)
            for seed,start,prefix in samples:
                bits=prefix.get(point,[]) + [v[-1] for v in visits]
                assert bool(bits)==(point not in {(-3,3),(-2,9)}),(seed,point)
                assert all(bit==((point in seed)^(j%2)) for j,bit in enumerate(bits)),(seed,point)
            tested+=1
    assert tested==138384
    for seed,start,_ in samples:
        print("Verified",len(seed),"marks with prefix",start,"and exactly two holes",sorted(seed-FIXED))

if __name__=="__main__":
    from pathlib import Path
    import re,sys
    lines=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('receipt.txt')).read_text().splitlines()
    cases=[]
    for line in lines:
        if not line.startswith("UNRESOLVED"):continue
        seed={tuple(map(int,p)) for p in re.findall(r'\((-?\d+),(-?\d+)\)',line)}
        assert FIXED<=seed and len(seed)==int(line.split()[1]) and seed not in cases
        cases.append(seed)
    assert len(cases)==8 and sum(len(s)==11 for s in cases)==1
    assert lines[-1].endswith("unresolved 8")
    verify([s for s in cases if (-5,-8) not in s])
    PLAN[4:6]=[(2,1,108),(2,1,181)]
    PLAN[10]=(3,1,44)
    OFFSETS[44]=1564
    verify([s for s in cases if (-5,-8) in s])
