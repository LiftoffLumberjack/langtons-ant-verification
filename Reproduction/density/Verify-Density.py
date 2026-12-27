#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""A second, offline check of the nine-family escape bound.
Requires only Python 3.9 or newer. Run with python3 Verify-Density.py.
Add --replay for 27 extra direct comparisons against ordinary simulation.
All verification checks are active even with python -O.

Input: 15-cell seed, double-lap schedule and nine strip families in the supplement.
The 15-cell configuration is attributed to Not a chance and a friend.
The infinite baseline proof uses a separately computed double-lap
fold, following the approach of Gundersen, offroad-ant, Cai and Naskrecki.
For the outgoing highway we check complete forward half-plane equality
(compare R. L. Cao Hu, Proposition 8.1). See the paper and the accompanying notes
for the induction arguments. This is a mathematical audit in Python,
not a proof-assistant formalization.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def require(ok, *why):
    if not ok:
        raise ValueError(why)


# Use the complex plane for rotations. All coordinates encountered in
# complex arithmetic below are small exactly representable integers.
def xy(z):
    return int(z.real), int(z.imag)


def ray(z):
    return max(abs(int(z.real)), abs(int(z.imag)))


SEED = {1+3j,1+1j,2,3-1j,4-1j,2-2j,4-2j,5-2j,-1-3j,
        2-3j,3-3j,1-4j,2-4j,1-6j,-8j}
# Number of copies of V is a+b*n. Last column is fixed-word length.
BLOCKS = [(2,2,181),(2,2,181),(1,1,44),(1,1,69),(0,1,108),(0,1,181),
          (4,2,69),(4,2,69),(1,1,108),(0,1,181),(1,1,44),(2,1,69)]
V = 'RRRRLLLLRLRRRRLRLLLLRRRRLRLLLLRL'
# Block, V offset, outward normal, u, v, exit signs, time bound D, lower cost L.
CASES = [
    (2,12,-1,12,-4,-1-1j,14644,60),
    (4, 0,-1j,14,-5,-1-1j,11190,32),
    (4,12,-1j,16,-5,1-1j,14488,60),
    (6,12,1,15,-9,1+1j,14328,60),
    (7, 0,1j,11,-8,1+1j,11030,32),
    (7,12,1j,13,-8,-1+1j,14328,60),
    (8, 0,-1,12,-6,-1+1j,11190,32),
    (8,12,-1,14,-6,-1-1j,14488,60),
    (10,12,-1j,18,-7,1-1j,14644,60)]
COMPASS = {1+1j:'NE',1-1j:'SE',-1-1j:'SW',-1+1j:'NW'}


class Walk:
    def __init__(self, black, p=0, h=1j):
        self.black = set(black)
        self.p, self.h = p, h

    def step(self):
        p = self.p
        left = p in self.black
        self.black.symmetric_difference_update((p,))
        self.h *= 1j if left else -1j
        self.p += self.h
        return 'L' if left else 'R'

    def word(self, steps):
        return ''.join(self.step() for _ in range(steps))


def decode():
    # Recover the four unspecified words from the first ordinary lap.
    ant = Walk(SEED)
    prefix = {0} | SEED
    for _ in range(2118):
        prefix.add(ant.p)
        ant.step()
    require((ant.p, ant.h) == (11-7j, 1j), 'prefix')
    fixed = {}
    for a, _, length in BLOCKS:
        require(ant.word(32*a) == V*a, 'wall')
        w = ant.word(length)
        require(fixed.setdefault(length, w) == w, 'inconsistent fixed word')
    require(len(fixed) == 4, 'missing fixed word')
    return fixed, max(map(ray, prefix))


@dataclass(frozen=True)
class Event:
    # Each occurrence is at p + n*s + i*jump for 0 <= i < a+b*n.
    # A fixed letter occurs exactly once, with jump=0.
    block: int
    offset: int
    p: complex
    h: complex
    s: complex
    jump: complex
    a: int
    b: int
    turn: str

    def edges(self):
        return ((self.p,self.s), (self.p + (self.a-1)*self.jump, self.s + self.b*self.jump))


def geometry(fixed):
    p, s, h = 11-7j, 4-4j, 1j
    events = []
    for j, (a,b,length) in enumerate(BLOCKS):
        anchor, entering = p, h
        for m, turn in enumerate(V):
            events.append(Event(j,m,p,h,s,4*entering,a,b,turn))
            h *= 1j if turn == 'L' else -1j
            p += h
        require((p,h) == (anchor+4*entering, entering), 'wall displacement')
        p = anchor + a*4*entering
        s += b*4*entering
        for m, turn in enumerate(fixed[length]):
            events.append(Event(j,m,p,h,s,0,1,0,turn))
            h *= 1j if turn == 'L' else -1j
            p += h
    require((p,s,h) == (15-11j,4-4j,1j), 'lap displacement')
    return events


def lap(n, fixed):
    return ''.join(V*(a+b*n) + fixed[length] for a,b,length in BLOCKS)


# The double lap beginning at n=3 can be expanded using these bands.
BANDS = ((-12,9),(-18,8))
START = 3


def fold(p):
    def move(v, lo, hi):
        return v+4 if v < lo else v-4 if v >= hi else v
    x,y = xy(p)
    return complex(move(x,*BANDS[0]), move(y,*BANDS[1]))


def verify_baseline(events, fixed):
    # Each coordinate projection of one letter label is a singleton or
    # a step-four interval. Check endpoint drift against the preimage
    # operation. Equality of drift persists at every later lap.
    for lo,hi in BANDS:
        require(hi-lo >= 4, 'narrow band')
    for e in events:
        require(e.a + e.b*START >= 1 and e.b >= 0, 'empty label')
        for axis,(lo,hi) in enumerate(BANDS):
            (x,s),(y,t) = sorted((xy(p+START*v)[axis],xy(v)[axis]) for p,v in e.edges())
            require((x-y)%4 == s%4 == t%4 == 0 and s <= t, 'interval order')
            l = lo + (x-lo)%4
            h = hi-1 - (hi-1-x)%4
            ls = -4 if x<=l else (0 if x<=h else 4)
            rs = 4 if y>=h else (0 if y>=l else -4)
            require((s,t)==(ls,rs), 'preimage endpoint',e,axis)
    ant = Walk(SEED)
    ant.word(2118)
    for n in range(START):
        w = lap(n, fixed)
        require(ant.word(len(w)) == w, 'pre-fold mismatch',n)
    board, read = ant.black.copy(), set()
    for t in lap(START, fixed):
        read.add(ant.p)
        require(ant.step() == t, 'base mismatch')
    # Pull back all initial black cells through the fold. Every preimage
    # differs by at most 4 along each axis.
    pulled = {z+complex(i,j) for z in board for i,j in product((-4,0,4),repeat=2)
              if fold(z+complex(i,j))==z}
    delta = ant.black ^ pulled
    # A discrepancy must never meet a future read. At the next lap the
    # first image under F matters, then F^2, and so on.
    images = set()
    for p in delta:
        p = fold(p)
        while p not in images:
            require(p not in read, 'fold discrepancy read',p)
            images.add(p)
            q = fold(p)
            require(q==p or ray(q) <= ray(p), 'wrong fold')
            p = q
    print('Baseline  | %d labels, %d base sites, %d discrepancies, %d safe images'
          % (len(events),len(read),len(delta),len(images)))


# All coordinates from here on use the frame centered at first contact.
# c0,d0 are deliberately smaller than 100,101. C=c-c0 and E=d-d0 are
# nonnegative. A triple (v,s,t) denotes v+s*C+t*E.
C0, D0 = 40, 41
XMIN, XMAX, PAD, CUT = -12, 8, 48, 64
YMIN, YMAX = -4*C0-PAD, 4*D0+PAD
PAST = 5


def dominates(p,q):
    # Sufficient for p(C,E) >= q(C,E) on the entire nonnegative quadrant.
    return all(a>=b for a,b in zip(p,q))


def clip(lo,hi):
    # Intersect a step-four progression of rows with the moving window,
    # rounding the endpoints of the window to the same residue.
    require(dominates(hi,lo), 'progression inverted',lo,hi)
    require(all((s-t)%4==0 for s,t in zip(lo,hi)), 'step residue')
    bottom = (YMIN+(lo[0]-YMIN)%4, -4, 0)
    top = (YMAX-(YMAX-lo[0])%4, 0, 4)
    # With b=2 the unrestricted expression can have coefficients 2.
    # For integer laps those slopes must still preserve the residue.
    require((lo[1]+lo[2])%4==0 and (2*lo[1])%4==0, 'parity')
    if (hi[0]<bottom[0] and dominates(bottom,hi)) or (lo[0]>top[0] and dominates(lo,top)):
        return None
    if dominates(bottom,lo):
        lo=bottom
    if dominates(hi,top):
        hi=top
    require(dominates(lo,bottom) and dominates(top,hi) and dominates(hi,lo), 'clip',lo,hi)
    for z,s,t in (lo,hi):
        if z < -CUT-4:
            require((s,t)==(-4,0), 'lower endpoint',z,s,t)
        elif z > CUT+4:
            require((s,t)==(0,4), 'upper endpoint',z,s,t)
        else:
            require(-CUT+4<z<CUT-4 and (s,t)==(0,0), 'interior endpoint',z,s,t)
    return lo[0],hi[0]


def prior_board(events, prefix_radius, case):
    j,m,r,u,v,escape,delay,increment = case
    A,B,_ = BLOCKS[j]
    require(B in (1,2) and (C0+D0+1-A)%B==0, 'starting parity')
    n0 = (C0+D0+1-A)//B
    require(n0>PAST and prefix_radius-(4*n0+u)<XMIN, 'early prefix')
    # Previous laps k >= 6 cannot reach x >= -12. Endpoint bounds are
    # checked in main(). They hold at every lap, including lap zero.
    require(19-4*(PAST+1)-u<XMIN and 19-u<=XMAX, 'old activity')
    trigger, black, tally = None, set(), 0
    for k in range(PAST+1):
        for e in events:
            partial = k==0 and e.block==j
            if k==0 and (e.block>j or (partial and not e.jump)):
                continue
            # c,d index a copy in the triggering block. k is the number
            # of laps back from n. Local coordinates at copy 0.
            X,Y = xy((e.p+(n0-k)*e.s)/r)
            X -= 4*n0+u
            Y -= -4*n0+v+4*C0
            sx,sy = xy(e.s/r)
            sx -= 4
            sy += 4
            dx,dy = xy(e.jump/r)
            count = e.a + e.b*(n0-k)
            require(count>0 and sx<=0 and sx+e.b*dx<=0, 'bad drift')
            if partial:
                require((dx,dy)==(0,4), 'trigger direction')
                if e.offset==m:
                    require((X,Y+4*C0,sx,sy)==(0,0,0,0),'trigger location')
                    require(trigger is None,'second trigger')
                    trigger = e.h/r
            # The entire horizontal projection shifts monotonically
            # left or stays put. Intersect with x>=XMIN.
            left,right = sorted([(X,sx),(X+(count-1)*dx,sx+e.b*dx)])
            if right[0] < XMIN:
                continue
            require(right[1]==0 and right[0]<=XMAX, 'right bound')
            require(left[0]<=XMIN or left[1]==0, 'left bound')
            xrows = range(right[0],max(XMIN,left[0])-1,-4)
            # Endpoints' derivatives are first calculated per unit n.
            # Then n=n0+(C+E)/B, with the common subtraction of 4*C.
            def row(z,t):
                require(t%B==0, 'nonintegral coefficient')
                q = (z,t//B-4,t//B)
                require(B==2 or (q[1]%4==0 and q[2]%4==0), 'residue')
                return q
            f = row(Y,sy)
            if partial:
                # Copies i<c count in full. The last one i=c contributes
                # precisely those V letters preceding offset m.
                g = (Y+4*(C0-1+int(e.offset<m)),0,0)
                require(sy==0,'partial y slope')
            else:
                g = row(Y+(count-1)*dy,sy+e.b*dy)
            if dy<0:
                f,g=g,f
            interval=clip(f,g)
            if interval is None:
                continue
            low,high=interval
            for x in xrows:
                tally += 1
                for y in range(low,high+1,4):
                    require((x,y)!=(0,0), 'premature trigger')
                    black.symmetric_difference_update((complex(x,y),))
    require(trigger is not None, 'missing trigger')
    black.add(0)
    return black,trigger,tally


def check_trace(case,black,heading):
    # The anchor is shorter than the one in the draft. 12 cycles give
    # ample room for a half-plane disjoint from every pre-contact read.
    j,m,r,u,v,direction,D,L = case
    T = D+(C0-100)*L+(D0-101)*76
    require(T>0,'anchor duration')
    drift = 2*direction/r
    require(drift.real==2 and abs(drift.imag)==2, 'bad exit normal')
    ant = Walk(black,0,heading)
    pos,hd,turns = [],[],[]
    proof_time=T+11*104
    for t in range(proof_time+104):
        if t==proof_time:
            saved=ant.black.copy()
        x,y=xy(ant.p)
        require(x>=XMIN and YMIN<=y<=YMAX, 'outside checked area',t,x,y)
        pos.append(ant.p)
        hd.append(ant.h)
        turns.append(ant.step())
    pos.append(ant.p)
    hd.append(ant.h)
    # Record the oriented crossing edges. Record departures, not arrivals,
    # when measuring the number of extra steps per tile.
    def crossings(k):
        return [(int(z.real),int((q-z).imag)) for z,q in zip(pos,pos[1:])
                if min(z.imag,q.imag)==k-1 and max(z.imag,q.imag)==k]
    nums=[]
    for k,cost in [(-CUT,L),(CUT,76)]:
        log=crossings(k)
        require(log and log==crossings(k+4),'crossing logs differ',j,m,k)
        require(sum(k<=z.imag<k+4 for z in pos[:-1])==cost,'tile duration')
        require(all((z.imag<k)==(z.imag<k+4) for z in (pos[0],pos[-1])),
                'start or finish inside tile')
        nums.append(len(log))
    # One common y translation (possibly zero) applies to the entire
    # tail. Everything up to T is below the guard in the x coordinate.
    tail=pos[T:]
    require(all(z.imag < -CUT for z in tail)
            or all(-CUT+4 <= z.imag < CUT for z in tail)
            or all(z.imag >= CUT+4 for z in tail), 'tail uses copied band')
    for t in range(T,proof_time+1):
        require((pos[t]+drift,hd[t])==(pos[t+104],hd[t+104]),'bad cycle pose')
        if t<proof_time:
            require(turns[t]==turns[t+104],'bad cycle turns')
    word=turns[-104:]
    require(all(word!=word[i:]+word[:i] for i in range(1,104)),'shorter period')
    fence=int(min(z.real for z in pos[proof_time:-1]))
    require(fence>max(XMAX,max(z.real for z in pos[:T])), 'insufficient guard')
    old={z+drift for z in saved if z.real>=fence}
    new={z for z in ant.black if z.real>=fence+2}
    require(old==new,'forward half-plane fails',j,m)
    return T,*nums,fence


def replay(anchors):
    # Independent diagnostic only. Expand the small board directly, then
    # compare with the entire local board from a single ordinary run.
    targets = []
    for case,board,heading in anchors:
        j,m,r,u,v,*_ = case
        a,b,_ = BLOCKS[j]
        for c,d in [(C0,D0),(C0+1,D0+3),(100,101)]:
            n,rem = divmod(c+d+1-a,b)
            require(rem==0, 'replay parity')
            t = 2118 + 256*n*n + 1624*n + 32*c + m
            t += sum(32*(i+k*n)+l for i,k,l in BLOCKS[:j])
            mark = r*complex(4*n+u,-4*n+v+4*c)
            targets.append((t,r,mark,heading,c,d,board))
    ant = Walk(SEED)
    time = 0
    for t,r,mark,h,c,d,board in sorted(targets,key=lambda z:z[0]):
        while time<t:
            ant.step()
            time += 1
        require((ant.p,ant.h)==(mark,h*r) and mark not in ant.black, 'direct pose',t)
        local = {(z-mark)/r for z in ant.black}
        actual = {z for z in local if z.real>=XMIN and -4*c-PAD<=z.imag<=4*d+PAD}
        # Copy the four rows in each band and move everything beyond it.
        def rows(y):
            if y < -CUT:
                return [y-4*(c-C0)]
            if y < -CUT+4:
                return range(y,y-4*(c-C0)-1,-4)
            if y < CUT:
                return [y]
            if y < CUT+4:
                return range(y,y+4*(d-D0)+1,4)
            return [y+4*(d-D0)]
        expected = {complex(x,v) for x,y in map(xy,board) for v in rows(y)}
        require(actual | {0} == expected,'direct board',t,c,d)
    print('Replay | %d full window checks, %d ordinary steps' % (len(targets),time))


def main():
    parser = argparse.ArgumentParser(description='Check the 3/32 escape bound.')
    parser.add_argument('--replay',action='store_true',help='also replay 27 contact boards')
    args = parser.parse_args()
    fixed,prefix_radius=decode()
    events=geometry(fixed)
    require(len(SEED)==15 and len(V)==32, 'input sizes')
    require(sum(32*a+length for a,b,length in BLOCKS)==1880
            and sum(32*b for a,b,length in BLOCKS)==512, 'lap length')
    verify_baseline(events,fixed)
    require(all(ray(p)<=19 and ray(s)<=4 for e in events for p,s in e.edges()),
            'global endpoint envelope')
    require(C0+D0==81 and -CUT>YMIN+4 and CUT+4<YMAX, 'anchor limits')
    print('Block step exit  mod4  intervals  anchor  low/high crossings  guard')
    residues=set()
    weights=Counter()
    constants=Counter()
    anchors=[]
    for case in CASES:
        j,m,r,u,v,direction,D,L=case
        a,b,_=BLOCKS[j]
        residue=tuple(k%4 for k in xy(r*(u+1j*v)))
        require(residue not in residues,'duplicate residue',residue)
        residues.add(residue)
        # 0 <= c <= a+b*n-1. Check both endpoint laws against 4*n+18.
        require(abs(u)<=18 and abs(v)<=18 and abs(v+4*(a-1))<=18
                and abs(4*b-4)<=4 and 4*39+u>prefix_radius, 'place bound')
        require(4*((C0+D0+1-a)//b)+u>prefix_radius,'initially white')
        require(a+b*202>=202,'row empty at 202')
        weights[COMPASS[direction]] += b
        constants[COMPASS[direction]] += a-201
        black,h,tally=prior_board(events,prefix_radius,case)
        anchors.append((case,black,h))
        T,cross1,cross2,fence=check_trace(case,black,h)
        print('%5d %4d %4s  %d,%d %9d %8d %8d/%-6d %8d' %
              (j,m,COMPASS[direction],*residue,tally,T,cross1,cross2,fence))
    slope,offset=sum(weights.values()),sum(constants.values())
    require(len(CASES)==9 and (slope,offset)==(12,-1793),'count')
    require(all(a+82*b>=82 for a,b,_ in BLOCKS), 'short thresholds')
    require(offset+9*(201-C0-D0)==-713, 'short count')
    if args.replay:
        replay(anchors)
    print('For n >= 202, the original thresholds give %d*n%+d sites.' % (slope,offset))
    print('For n >= 82, the shorter thresholds give 12*n-713 sites.')
    print('Direction lower bounds:',', '.join(k+' '+str(Fraction(weights[k],128))
                                               for k in sorted(weights)))
    print('PASS | lower limit for permanent escape >=', Fraction(slope,128))


if __name__ == '__main__':
    main()
