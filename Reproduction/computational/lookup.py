#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Exact site queries for the unperturbed 15-square walk. No dependencies."""
import argparse
from collections import defaultdict
import check as c

prefix = defaultdict(list)
for t, (x,y,h,r) in enumerate(c.simulate(c.SEED,(0,0,0),2118)[0]):
    prefix[x,y].append((t,h,r))
c.TABLE = c.symbols()

def time_of(key):
    n,block,part,j,m = key
    t = 2118 + 1880*n + 256*n*(n-1)
    t += sum(32*(a+b*n)+k for a,b,k in c.PLAN[:block])
    a,b,k = c.PLAN[block]
    return t + 32*(a+b*n if part else j) + m

def events(x,y):
    """All (pre-move time, incoming heading as 0=N to 3=W, old color)."""
    return prefix.get((x,y),[]) + [(time_of(k),h,r) for k,h,r in c.visits(x,y)]

def test():
    # Recompute steps by vector rotation, no time formula in this loop.
    x=y=0
    dx,dy=0,1
    black=set(c.SEED)
    direct=defaultdict(list)
    for t in range(200000):
        bit=int((x,y) in black)
        if -40<=x<=40 and -40<=y<=40:
            direct[x,y].append((t,c.STEP.index((dx,dy)),bit))
        if bit:
            black.remove((x,y))
            dx,dy=-dy,dx
        else:
            black.add((x,y))
            dx,dy=dy,-dx
        x,y=x+dx,y+dy
    for x in range(-40,41):
        for y in range(-40,41):
            assert direct[x,y]==events(x,y), (x,y)
    print('All times, headings and colors match for 6,561 sites through 200,000 moves.')
    assert events(4008,4013)[0][0]==257947283
    for name,x,y,h,_,a,b in c.DIRECTIONS:
        sx,sy=c.rotate(1,1,h)
        for n in (0,1,500,10**30):
            assert events(x+4*n*sx,y+4*n*sy)[0]==(256*n*n+a*n+b,h,0)
    print('All four contact formulas also match the site index through n = 10^30 (sampled).')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('point',nargs='*',type=int,metavar='coordinate')
    cli.add_argument('--test',action='store_true')
    args=cli.parse_args()
    if args.test:
        test()
    elif len(args.point)!=2:
        cli.error('give coordinates x y, or use --test')
    else:
        records=events(*args.point)
        print('Site',tuple(args.point),'has',len(records),'reads on the original walk.')
        print('Move count | Incoming heading | Color before turn')
        for t,h,r in records:
            print(t,'|','NESW'[h],'|','black' if r else 'white')
