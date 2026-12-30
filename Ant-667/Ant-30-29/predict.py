"""Exact family 124 predictions. Run replay.py to verify the proof first."""
from pathlib import Path
import csv
import sys
from functools import lru_cache
root=Path(__file__).resolve().parent
def rows(stem):
    with (root/(stem+'.csv')).open() as f:
        r=csv.reader(f)
        next(r)
        for row in r:yield tuple(map(int,row))
def contact(l,h):
    n=l+h
    return 256*n*n+3064*n+32*l+8729
def delay(l,h):
    return 3602*l+3774*h+149006
@lru_cache(None)
def finite():
    return {(l,h):(t,x,y,d,u,v) for l,h,c,t,x,y,d,u,v,j in rows('Outside')}
@lru_cache(None)
def rays():
    return list(rows('Exterior'))
def extend(r,k):
    l,h,a,b,t,s,u,v,x,y,d,i,j,*_=r
    return t+s*k,x+i*k,y+j*k,d,u,v
def lookup(l,h):
    if l<=0 or h<=0 or l%4!=2 or h%2!=1:
        raise ValueError('Require positive L = 2 mod 4 and positive odd H')
    if l>=30 and h>=29:return delay(l,h),-11,-4*(l+h)-38,3,-2,-2
    if (l,h) in finite():return finite()[l,h]
    for r in rays():
        x,y,a,b=r[:4]
        k=(l+h-x-y)//(a+b)
        if k>=0 and (x+k*a,y+k*b)==(l,h):return extend(r,k)
    raise RuntimeError('No matching certificate')
if __name__=='__main__':
    l,h=map(int,sys.argv[1:])
    t,x,y,d,u,v=lookup(l,h)
    c=contact(l,h)
    print('Extra mark',(4*l-1,-4*(l+h)-24))
    print('Contact',c,'delay',t,'onset',c+t)
    print('Onset pose',(x,y),['north','east','south','west'][d])
    print('Translation per 104 moves',(u,v))
    print('Matches 3602 L + 3774 H + 149006',t==delay(l,h))
