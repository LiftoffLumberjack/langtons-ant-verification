#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""A second computer-assisted check of the main Langton's ant claims.
Python 3.9+, no packages or data files. Run with python3 Ant-Crosscheck.py.

The 15-cell seed was reported by Not a chance and a friend, as recorded at
https://nasqret.github.io/langton/ . The proposed double-lap lengths and
the four rays come from the main manuscript. This program shares those inputs
and the mathematical idea of indexing visits, but no executable code,
fixed turn strings or generated files with the original checkers.

Instead of clipping coordinates, partition the lattice into octants and
prove the needed inequalities on unbounded integer regions by their
constant terms and slopes. An undecided sign stops the check. This is
an additional check by the same investigator, not outside peer review.
"""
from collections import defaultdict
from itertools import product
from functools import cmp_to_key
from typing import NamedTuple

if not __debug__:
    raise RuntimeError('Run Python without -O')

# North is positive y. The leftmost column is x=-1, top row y=3.
rows = ['..#....','.......','..#....','...#...','....##.','...#.##',
        '#..##..','..##...','.......','..#....','.......','.#.....']
seed = {(i-1,3-j) for j,row in enumerate(rows) for i,v in enumerate(row) if v=='#'}
assert len(seed)==15
# Each row gives the count of 32-move copies in lap 0, the count in
# lap 1, and the length of the following fixed part.
schedule = [(2,4,181),(2,4,181),(1,2,44),(1,2,69),(0,1,108),(0,1,181),
            (4,6,69),(4,6,69),(1,2,108),(0,1,181),(1,2,44),(2,3,69)]

def turn(u,v,black):
    return (-v,u) if black else (v,-u)

def observe():
    ink=seed.copy()
    x,y,u,v=0,0,0,1
    while True:
        dark=(x,y) in ink
        yield x,y,u,v,dark
        if dark: ink.remove((x,y))
        else: ink.add((x,y))
        u,v=turn(u,v,dark)
        x+=u
        y+=v

# Recover every fixed and repeated word from a fresh simulation.
walk=observe()
past=defaultdict(list)
for t in range(2118):
    x,y,u,v,r=next(walk)
    past[x,y].append(r)
assert len(past)==502
assert max(max(abs(x),abs(y)) for x,y in set(past)|seed)<32
words={}
observations=[]
for lap in range(2):
    for row in schedule:
        for length in [32]*row[lap]+[row[2]]:
            trace=[next(walk) for _ in range(length)]
            observations.extend(trace)
            word=tuple(z[4] for z in trace)
            assert word==words.setdefault(length,word)

# A segment starts at (x,y)+n*(dx,dy) and has a+b*n copies.
# The next copy in that same lap is displaced by (p,q).
class Segment(NamedTuple):
    x:int; y:int; dx:int; dy:int; a:int; b:int; p:int; q:int; size:int
segments=[]
by_residue=defaultdict(list)
def build():
    x,y,u,v=11,-7,0,1
    dx,dy=4,-4
    for first,second,k in schedule:
        for size,a,b in [(32,first,second-first),(k,1,0)]:
            startu,startv=u,v
            p=q=0
            for step,black in enumerate(words[size]):
                X,Y=x+p,y+q
                by_residue[X%4,Y%4].append((len(segments),step,X,Y,u,v,black))
                u,v=turn(u,v,black)
                p+=u
                q+=v
            if b:
                assert (u,v)==(startu,startv) and abs(p)+abs(q)==4 and not p*q
            assert dx%4==dy%4==0
            segments.append(Segment(x,y,dx,dy,a,b,p if b else 0,q if b else 0,size))
            x+=a*p
            y+=a*q
            dx+=b*p
            dy+=b*q
    # Inductive equality of pose between the end of lap n and start of n+1.
    assert (x,y,u,v,dx,dy)==(15,-11,0,1,4,-4)
    assert sum(s.size*s.a for s in segments)==1880
    assert sum(s.size*s.b for s in segments)==512
    assert sum(map(len,by_residue.values()))==1688
build()
# Check the join with the prefix and reconstruct two entire laps,
# including every incoming heading. The final pose of lap n is already
# checked algebraically in build(), including for unbounded n.
assert observations[0][:4]==(11,-7,0,1)
assert next(walk)[:4]==(19,-15,0,1)
off=0
for lap in range(2):
    for seg in segments:
        for copy in range(seg.a+seg.b*lap):
            x0=seg.x+lap*seg.dx+copy*seg.p
            y0=seg.y+lap*seg.dy+copy*seg.q
            assert observations[off][:2]==(x0,y0)
            off+=seg.size
assert off==len(observations)

# Triples represent c + p*s + q*t for all independent integers s,t >= 0.
zero=(0,0,0)
def add(a,b):
    return a[0]+b[0],a[1]+b[1],a[2]+b[2]
def sub(a,b):
    return a[0]-b[0],a[1]-b[1],a[2]-b[2]
def times(k,a):
    return k*a[0],k*a[1],k*a[2]
def shift(a,k):
    return a[0]+k,a[1],a[2]
def scalar(k):
    return k,0,0
def divide(a,k):
    assert abs(k)==4 and a[0]%4==a[1]%4==a[2]%4==0
    return a[0]//k,a[1]//k,a[2]//k
def sign(a):
    c,p,q=a
    if c>0 and p>=0 and q>=0: return 1
    if c<0 and p<=0 and q<=0: return -1
    if a==zero: return 0
    raise ArithmeticError(('unresolved affine sign',a))
def compare(a,b):
    # Order by lap, segment, copy and move. All tests are exact throughout
    # the region, even if its two unbounded parameters grow unequally.
    for t,z in zip(a,b):
        if t!=z:return sign(sub(t,z))
    return 0

def history(X,Y):
    """Recover the entire ordered visit list as functions on one region."""
    assert X[1]%4==X[2]%4==Y[1]%4==Y[2]%4==0
    site=X[0],Y[0]
    if X[1:]!=(0,0) or Y[1:]!=(0,0):
        # One component strictly outside the prefix and seed for the whole region.
        assert any(abs(c)>=32 and c*p>=0 and c*q>=0 for c,p,q in (X,Y))
    events=[]
    for j,m,x,y,u,v,color in by_residue[site[0]%4,site[1]%4]:
        seg=segments[j]
        rx,ry=shift(X,-x),shift(Y,-y)
        # Solve (rx,ry) = lap*(dx,dy) + copy*(p,q).
        if seg.p or (not seg.q and not seg.dx):
            lap=divide(ry,seg.dy)
            residual,step=sub(rx,times(seg.dx,lap)),seg.p
        else:
            lap=divide(rx,seg.dx)
            residual,step=sub(ry,times(seg.dy,lap)),seg.q
        if sign(lap)<0:continue
        if step:
            index=divide(residual,step)
            if sign(index)<0:continue
            if sign(shift(sub(times(seg.b,lap),index),seg.a))<=0:continue
        else:
            if sign(residual):continue
            index=zero
        events.append(((lap,scalar(j),index,scalar(m)),u,v,color))
    events.sort(key=cmp_to_key(lambda a,b: compare(a[0],b[0])))
    assert all(compare(e[0],f[0])<0 for e,f in zip(events,events[1:]))
    return past.get(site,[]),events

def verify_plane():
    # For x=4X+r, y=4Y+s, write the absolute values of X,Y in
    # nondecreasing order as h,h+g. Every octant is covered, including
    # the boundaries. Each h,g is either a singleton 0..11, or 12 plus
    # its own arbitrary nonnegative integer. No bound on that integer.
    total=tails=0
    counts=set()
    for r,s in product(range(4),repeat=2):
        for a,b in product(range(13),repeat=2):
            h=(4*a,4*int(a==12),0)
            g=(4*b,0,4*int(b==12))
            for sx,sy in product([-1,1],repeat=2):
                for x,y in [(h,add(h,g)),(add(h,g),h)]:
                    X,Y=shift(times(sx,x),r),shift(times(sy,y),s)
                    site=X[0],Y[0]
                    before,L=history(X,Y)
                    bits=before+[e[3] for e in L]
                    assert 1<=len(bits)<=12+(site==(0,0))
                    assert all(z==((site in seed)^bool(i%2)) for i,z in enumerate(bits))
                    if site==(0,0):assert len(bits)==13
                    counts.add(len(bits))
                    total+=1
                    tails+=a==12 or b==12
    assert counts==set(range(1,14))
    print('PASS: all',total,'regions, including',tails,'unbounded regions (boundaries overlap).')
    print('Every site has 1 to 13 visits. The origin alone has 13.')

# For each ray, n is the parameter of the first contact.
# Fields: name, marker at n=0, drift sign, block, linear and constant terms.
rays=[('NW',(-14,6),(-1,1),8,2008,3480),
      ('NE',(8,13),(1,1),7,1944,3283),
      ('SW',(-5,-16),(-1,-1),4,1816,2797),
      ('SE',(13,-7),(1,-1),0,1624,2130)]

def projected_bound(j0,origin,forward):
    # Bound the whole pre-contact history along the incoming heading.
    # Complete older laps have an extra four units of clearance.
    def proj(x,y):
        return (x-origin[0])*forward[0]+(y-origin[1])*forward[1]
    bound=max(proj(x,y) for x,y in set(past)|seed)
    for entries in by_residue.values():
        for j,m,x,y,u,v,black in entries:
            s=segments[j]
            for i,l in [(0,0),(s.a-1,s.b)]:
                # Endpoint of a run. Both position and lap drift are affine.
                assert (s.dx+l*s.p)*forward[0]+(s.dy+l*s.q)*forward[1]<=4
                bound=max(bound,proj(x+i*s.p,y+i*s.q)-(4 if j>j0 else 0))
    return bound

def verify_ray(name,origin,drift,block,A,B):
    sx,sy=drift
    rayx,rayy=origin
    # Summing over laps gives 2118+1624n+256n^2 before the current lap.
    assert A==1624+sum(s.b*s.size for s in segments[:2*block])
    assert B==2118+12+sum(s.a*s.size for s in segments[:2*block])
    # For n>=48 all computations below are symbolic on the entire ray.
    # The other 48 values are evaluated separately.
    for k in range(49):
        n=(k,int(k==48),0)
        X=shift(times(4*sx,n),rayx)
        Y=shift(times(4*sy,n),rayy)
        old,L=history(X,Y)
        assert not old and L
        key,u,v,dark=L[0]
        j0=2*block+int(segments[2*block].a+k*segments[2*block].b==0)
        assert key==(n,scalar(j0),zero,scalar(12)) and not dark
        assert u*sx+v*sy==1
        bound=projected_bound(j0,origin,(u,v))
        a,b=u,v
        x=y=0
        field={}
        path=[]
        for t in range(174+8*104):
            if (x,y) not in field:
                prev,occ=history(shift(X,x),shift(Y,y))
                prior=len(prev)+sum(compare(z[0],key)<0 for z in occ)
                field[x,y]=((X[0]+x,Y[0]+y) in seed)^bool(prior%2)^((x,y)==(0,0))
            r=field[x,y]
            path.append((x,y,a,b,r))
            field[x,y]=not r
            a,b=turn(a,b,r)
            x+=a
            y+=b
        for first,second in zip(path[174:],path[278:]):
            assert second==(first[0]+2*sx,first[1]+2*sy,*first[2:])
        assert (x,y,a,b)==(path[174][0]+16*sx,path[174][1]+16*sy,*path[174][2:4])
        assert path[173][4]!=path[277][4]
        word=[z[4] for z in path[174:278]]
        assert all(word!=word[i:]+word[:i] for i in range(1,104))
        # The last copy is ahead of pre-contact activity, the 174-step
        # transition and copy zero. The next translated copy therefore
        # reads exactly the same translated recent history. Induct.
        front=[u*z[0]+v*z[1] for z in path]
        assert min(front[-104:])>max(bound,max(front[:278]))
    print('PASS:',name,'for every n >= 0. Contact = 256n^2 +',A,'n +',B)

if __name__=='__main__':
    verify_plane()
    for ray in rays:verify_ray(*ray)
    print('PASS: four escape directions, onset 174 moves after contact, least period 104.')
    print('Scope excludes the density bound, survey, detours and reverse construction.')
