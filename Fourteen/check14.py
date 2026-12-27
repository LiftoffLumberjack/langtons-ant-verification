#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Separate turn-word certificate of complete coverage. Python 3.9+.
The proof uses the finite prefixes and five finite turn words.
The all-time check enumerates coordinate classes.
Adapted from the MIT code in langtons-ant-verification, computational/check.py.
"""
from collections import Counter, defaultdict
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

COMMON = {(-4,-2), (-3,-2), (-3,1), (-13,-6), (-10,-18), (-9,-11),
          (4,1), (-5,-1), (-8,-6), (-4,8), (2,9), (-2,8)}
STARTS = [(6156, COMMON | {(-10,-7), (-12,-1)}),
          (6224, COMMON | {(-6,-7), (-13,-7)})]
# Each row denotes V^(a+b*n) followed by F_k.
PLAN = [(2,1,108), (1,1,181), (0,1,108), (0,0,44), (3,1,69),
        (7,2,69), (2,1,108), (2,1,181), (3,1,44), (3,1,69),
        (1,1,44), (0,0,108), (2,1,181), (7,2,181), (3,1,44), (4,1,69)]

THIRD = [(6136, (COMMON - {(-10,-18), (-9,-11)}) |
          {(-6,-9), (-8,-11), (-4,-15), (-12,-1)})]
OTHER_PLAN = PLAN.copy()
OTHER_PLAN[6], OTHER_PLAN[7], OTHER_PLAN[14] = (2,1,44), (3,1,181), (2,1,108)

def turn(x, y, u, v, bit):
    u, v = (-v, u) if bit else (v, -u)
    return x + u, y + v, u, v

def simulate(seed, length):
    blacks = set(seed)
    x, y, u, v = 0, 0, 0, 1
    for _ in range(length):
        bit = int((x, y) in blacks)
        yield x, y, u, v, bit
        blacks ^= {(x, y)}
        x, y, u, v = turn(x, y, u, v, bit)

def draw(pose, word):
    path = []
    for bit in word:
        path.append((*pose, bit))
        pose = turn(*pose, bit)
    return path, pose

def symbolic(plan):
    # The 32, 44, 69, 108 and 181 bit strings are taken from just one
    # trajectory. Each is a guess which the rest of the code must verify.
    t, seed = STARTS[0]
    bits = [a[-1] for a in simulate(seed, t+1800)][t:]
    V = bits[:32]
    F = {k: bits[j-t:j-t+k] for j,k in
         [(6220,108), (6360,181), (6789,69), (6649,44)]}
    assert all(len(w)==k for k,w in F.items())
    words = defaultdict(list)
    pose = (14, -14, 0, 1)
    dx, dy = 4, -4
    for block, (a,b,k) in enumerate(plan):
        assert 0 <= a <= 7 and b >= 0
        if a or b:
            path, end = draw(pose,V)
            ex, ey = end[0]-pose[0], end[1]-pose[1]
            assert pose[2:] == end[2:] and (ex,ey)==(4*pose[2],4*pose[3])
            for i,(x,y,u,v,r) in enumerate(path):
                words[x%4,y%4].append((x//4,y//4,dx//4,dy//4,ex//4,ey//4,
                                       a,b,block,0,i,r))
            pose = pose[0]+a*ex, pose[1]+a*ey, *pose[2:]
            dx, dy = dx+b*ex, dy+b*ey
        path,pose = draw(pose,F[k])
        for i,(x,y,u,v,r) in enumerate(path):
            words[x%4,y%4].append((x//4,y//4,dx//4,dy//4,0,0,1,0,block,1,i,r))
    assert pose==(18,-18,0,1) and (dx,dy)==(4,-4)
    return words

def table(plan):
    out=defaultdict(list)
    for residue, rows in symbolic(plan).items():
        for x,y,dx,dy,ex,ey,a,b,block,fixed,i,r in rows:
            # Pick the axis along which the repeat has zero displacement.
            swap = bool(ex or (fixed and not dx))
            p,q,f,j,w = (y,x,dy,dx,ex) if swap else (x,y,dx,dy,ey)
            assert abs(f)==1 and abs(j)<=1 and max(abs(p),abs(q))<=7
            if not fixed:
                assert abs(w)==1 and abs(b+j*w)<=1 and 0<=a<=7
            out[residue].append((swap,p,q,f,j,w,a,b,block,fixed,i,r))
    return out

def verify(starts,plan):
    data=table(plan)
    prefixes=[]
    for length,seed in starts:
        assert len(seed)==14
        reads=defaultdict(list)
        for step,(x,y,u,v,bit) in enumerate(simulate(seed,length+1)):
            if step==length:
                assert (x,y,u,v)==(14,-14,0,1)
                break
            reads[x,y].append(bit)
        assert all(max(abs(x//4),abs(y//4))<=7 for x,y in set(reads)|seed)
        prefixes.append((reads,seed,Counter()))
    # It suffices to clip min(|X|, |Y|) and ||X|-|Y|| separately at 22.
    # See the proof note. The larger square below contains those cases.
    for X,Y in product(range(-44,45),repeat=2):
        for rx,ry in product(range(4),repeat=2):
            visits = []
            for swap,p,q,f,j,w,a,b,block,fixed,i,r in data[rx,ry]:
                normal,tangent=(Y,X) if swap else (X,Y)
                n=f*(normal-p)
                if n<0: continue
                d=tangent-q-j*n
                c=w*d
                if (d!=0 if fixed else not 0<=c<a+b*n): continue
                visits.append((n,block,fixed,c,i,r))
            visits.sort()
            assert all(a[:-1]!=b[:-1] for a,b in zip(visits,visits[1:]))
            point=(4*X+rx,4*Y+ry)
            tail=[v[-1] for v in visits]
            for reads,seed,hist in prefixes:
                bits=reads.get(point,[])+tail
                assert bits and all(bit==((point in seed)^(j%2))
                                    for j,bit in enumerate(bits)), (point,bits)
                hist[len(bits)]+=1
    for (length,_),(_,_,hist) in zip(starts,prefixes):
        print("Verified",length,"steps before the expanding spiral.",
              sum(hist.values()),"representatives. Visit range",min(hist),max(hist))

if __name__=="__main__":
    verify(STARTS,PLAN)
    verify(THIRD,OTHER_PLAN)
