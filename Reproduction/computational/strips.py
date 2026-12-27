#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""A positive density of single marks force escape. Read Strips.md first.
The pre-contact board is represented by vertical arithmetic progressions
whose endpoints stay near the two ends of a strip or the trigger.
"""
import check as C
from collections import Counter, defaultdict
from functools import lru_cache
if not __debug__:
    raise RuntimeError('Enable assertions')
# Block number, offset in V, orientation of outward normal, marked cell
# constants in the outward frame, and the sign of tangential escape.
# Outward normals 0,1,2,3 = N,E,S,W.
CASES = [
 (2,12,3,12,-4,1), (4,0,2,14,-5,-1), (4,12,2,16,-5,1),
 (6,12,1,15,-9,1), (7,0,0,11,-8,-1), (7,12,0,13,-8,1),
 (8,0,3,12,-6,-1), (8,12,3,14,-6,1), (10,12,2,18,-7,1)]
LIMIT=40                  # half width of normal strip
PAD=100                   # margin beyond either end in tangent coordinate
MIN=100                   # required c,d
KEEP=22                   # double laps back
CUT=120                   # cut just before each of rows CUT, CUT+4
REPS=12
TABLE=C.symbols()

@lru_cache(maxsize=None)
def families(k):
    ans=[]
    for (rx,ry),rows in TABLE.items():
        for swap,p,q,f,j,w,a,b,i,part,m,h,r in rows:
            def xy(n,z):
                u,v=p+f*n,q+j*n+w*z
                if swap: u,v=v,u
                return C.rotate(4*u+rx,4*v+ry,2-k)
            x,y=xy(0,0)
            X,Y=xy(1,0)
            u,v=xy(0,1)
            ans.append((x,y,X-x,Y-y,u-x,v-y,a,b,i,part,m,(h+1-k)%4,r))
    return ans

def formulas(case):
    """Return (x, low, high) with inclusive y endpoints at step 4.
    An endpoint is (s,z) meaning z-4*c for s=-1, z for s=0,
    and z+4*d for s=1. True for all allowed c,d en bloc.
    """
    I,M,k,x0,y0,sgn=case
    A,B,_=C.PLAN[I]              # c+d+1 = A+B*n
    assert B in (1,2) and 2*MIN+1-A>=98*B
    nmin=98
    pieces=[]
    touched=0
    high=-10**6
    def relative(Y,e):
        # Absolute tangent coordinate Y*n+e, before centering.
        if Y==-4:return (-1,e-y0)
        if Y==4*(B-1):return (1,e-y0+4*(1-A))
        assert B==1 and Y==4 and 4*nmin+e-y0-4*(A-1)>PAD
        return None       # strictly above the whole window
    def add(u,lo,hi):
        if lo is None:return
        if hi is None:
            v=PAD-((PAD-lo[1])%4)
            hi=1,v
        assert -LIMIT<=u<=LIMIT
        assert lo[0]<=hi[0] and (lo[1]-hi[1])%4==0
        assert lo[1]<=hi[1] or lo[0]<hi[0]
        assert max(abs(lo[1]),abs(hi[1]))<=PAD
        pieces.append((u,lo,hi))
    for x,y,X,Y,v,w,a,b,i,part,m,h,r in families(k):
        # max relative x over the whole lap for a given lap index.
        ends=[(0,0)] if part else [(0,0),(a-1,b)]
        for z,l in ends:
            assert X+v*l in (-4,0,4) and Y+w*l in (-4,0,4)
            high=max(high,x+v*z-x0)
            assert x+v*z-x0-4*(KEEP+1)<-LIMIT
        if (i,part,m)==(I,0,M):
            assert (x,y,X,Y,v,w,r)==(x0,y0,4,-4,0,4,0)
            incoming=h
            touched+=1
        for j in range(KEEP+1): # earlier lap n-j or start of current lap
            if j==0 and i>I:continue
            if j==0 and i==I:
                if part:continue
                # Copies before c, plus the current one up to M-1.
                assert v==0 and X==4 and w==4 and Y==-4
                add(x-x0,(-1,y-y0),(0,y-y0-(4 if m>=M else 0)))
                continue
            # Whole family on lap n-j. Remove those always too far in.
            L=a-1-b*j
            if max(x-X*j+v*z-x0+(X+v*l-4)*nmin for z,l in
                   ([(0,0)] if part else [(0,0),(L,b)])) < -LIMIT:
                continue
            if v==0:
                assert X==4
                u=x-4*j-x0
                if abs(u)>LIMIT:continue
                lo=relative(Y,y-Y*j)
                hi=lo if part else relative(Y+w*b,y-Y*j+w*L)
                if w<0:lo,hi=hi,lo
                add(u,lo,hi)
            else:
                assert not part and abs(v)==4 and w==0
                # A horizontal run. Check each candidate column. The
                # copy bounds are affine in n and cannot change truth.
                ht=relative(Y,y-Y*j)
                if ht is None:continue
                for u in range(-LIMIT,LIMIT+1):
                    val=u+x0-x+X*j
                    if val%4:continue
                    z,t=val//v,(4-X)//v
                    def stable(c,d):
                        val=c+d*nmin
                        assert (val>=0 and d>=0) or (val<0 and d<=0)
                        return val>=0
                    if stable(z,t) and stable(L-z,b-t): add(u,ht,ht)
    assert high<=20 and touched==1
    prefix=C.simulate(C.SEED,(0,0,0),2118)[0]
    old=set(C.SEED)|{(x,y) for x,y,_,_ in prefix}
    assert max(C.rotate(x,y,2-k)[0] for x,y in old)<x0+4*nmin-LIMIT
    return pieces,incoming,high

def board(pieces,c,d):
    hits=Counter()
    def height(e):
        s,t=e
        return t+4*{-1:-c,0:0,1:d}[s]
    for x,lo,hi in pieces:
        for y in range(height(lo),height(hi)+1,4):hits[x,y]+=1
    assert hits[0,0]==0
    return {(x,y) for (x,y),count in hits.items() if count%2} | {(0,0)}

def sample(case,c,d,detail=False):
    I,M,k,x0,y0,sgn=case
    pieces,h,high=formulas(case)
    b=board(pieces,c,d)
    path,_,_=C.simulate(b,(0,0,h),30000)
    end=104*REPS
    # Find a translated suffix before the finite simulation leaves the strip.
    jumps=[p== (x+2,y+sgn*2,h,r) for p,(x,y,h,r) in zip(path[104:],path)]
    n=0
    for j,same in enumerate(jumps):
        n=n+1 if same else 0
        if n==end-104:break
    assert n==end-104
    start=j+1-n
    path=path[:start+end]
    assert all(-LIMIT<=x<=LIMIT and -4*c-PAD<=y<=4*d+PAD for x,y,h,r in path)
    assert min(x for x,_,_,_ in path[-104:])>max(high,max(x for x,_,_,_ in path[:start+104]))
    assert min(y for _,y,_,_ in path[start-1:])>-CUT+5 or max(y for _,y,_,_ in path[start-1:])<-CUT-5
    assert max(y for _,y,_,_ in path[start-1:])<CUT-5
    # Each cut lies between rows r-1 and r. A crossing records the
    # precise column and direction of motion, in temporal order.
    cuts=defaultdict(list)
    for (x,y,h,r),(X,Y,H,R) in zip(path,path[1:]):
        if Y!=y:cuts[max(y,Y)].append((x,Y-y))
    counts=[]
    for q in [-CUT,CUT]:
        assert cuts[q]==cuts[q+4], (case,q,cuts[q],cuts[q+4])
        counts.append(sum(q<=y<q+4 for x,y,h,r in path))
    print('block',I,'step',M,'at',c,d,'offset',start,'increments',*counts,'normal bound',high,'escape',C.rotate(2,2*sgn,k))
    return start,*counts
if __name__=='__main__':
    for case in CASES:
        sample(case,100,101)
