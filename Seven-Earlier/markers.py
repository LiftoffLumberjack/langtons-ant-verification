# SPDX-License-Identifier: MIT
"""Exact symbolic analysis of the eight-turn flag on seven verified charts.
Run with Python 3.9+ with assertions enabled, from the proof directory.
No finite time cutoff is used.
"""
import re
from pathlib import Path
from itertools import product
from collections import defaultdict
from functools import lru_cache
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
indices = [-18,-17,-16,-15,-14,-13,-4]
def read(n):
    source = Path(f'Case{-n}.lean').read_text()
    sections = re.findall(r'^  "([^"]+)"',source,re.M)
    table = {}
    for line in ';'.join(sections).split(';'):
        key,*rows = line.split(':')
        key = tuple(map(int,key.split(',')))
        assert len(key)==4 and key not in table and len(rows)==16
        table[key]=[]
        for row in rows:
            nums=list(map(int,row.split(',')))
            assert len(nums)%6==0 and all(0<=d<8 for d in nums[5::6])
            table[key].append([nums[i:i+6] for i in range(0,len(nums),6)])
    assert len(table)==3697
    return table

# Affine triple (c,u,v) denotes c + u*U + v*V with U,V arbitrary naturals.
def cap(c,u,v):
    if c>=21 and u>=0 and v>=0: return 21
    if c<=-21 and u<=0 and v<=0: return -21
    assert u==v==0
    return c

def schedule(n):
    table=read(n)
    @lru_cache(maxsize=8192)
    def visits(x,y,p,q,r,s):
        # x + 4p*U + 4q*V, y + 4r*U + 4s*V
        X,i=divmod(x,4)
        Y,j=divmod(y,4)
        key=cap(X,p,q),cap(Y,r,s),cap(X+Y,p+r,q+s),cap(X-Y,p-r,q-s)
        out=[]
        for a,b,c,d,e,h in table[key][4*i+j]:
            # Terms 1,U,V,U^2,UV,V^2.
            B,C=b+2*d*X,c+2*e*Y
            t=(a+b*X+c*Y+d*X*X+e*Y*Y,B*p+C*r,B*q+C*s,
               d*p*p+e*r*r,2*(d*p*q+e*r*s),d*q*q+e*s*s)
            out.append((t,h))
        return out
    def matches(x,y,p,q,r,s,t,h):
        for step,bit in enumerate((0,1,0,1,0,0,1,1)):
            if h//4!=bit: return False
            if step==7: return True
            direction=(h+1-2*bit)%4
            x+=(0,1,0,-1)[direction]
            y+=(1,0,-1,0)[direction]
            t=(t[0]+1,)+t[1:]
            hits=[hh for tt,hh in visits(x,y,p,q,r,s) if tt==t and hh%4==direction]
            assert len(hits)==1
            h=hits[0]
        raise AssertionError()
    rays=[]
    checked=0
    for a,b in product(range(27),repeat=2):
        if max(a,b)<26: continue  # finite interior
        for swap,sx,sy,i,j in product([0,1],[-1,1],[-1,1],range(4),range(4)):
            # a is the smaller absolute coarse coordinate, b the difference.
            x,y=4*sx*(a+swap*b)+i,4*sy*(a+(1-swap)*b)+j
            p,q=sx*(a==26),sx*swap*(b==26)
            r,s=sy*(a==26),sy*(1-swap)*(b==26)
            for start,h in visits(x,y,p,q,r,s):
                checked+=1
                if not matches(x,y,p,q,r,s,start,h): continue
                assert b==26 and a<26
                c0,cu,cv,uu,uv,vv=start
                assert cu==uu==uv==0 and vv==256
                # k=V+m. Use a common representative 728 <= B < 1240.
                m=(cv-728)//512
                B=cv-512*m
                C=c0-256*m*m-B*m
                rays.append((B,C,x,y,q,s,m))
    assert len(set(t[:2] for t in rays))==len(rays)>0
    print(f'n={n} checked={checked} symbolic visit entries')
    groups=defaultdict(list)
    for B,C,x,y,q,s,m in sorted(rays):
        print(f'  B={B} C={C} x={x-4*m*q}+({4*q})k y={y-4*m*s}+({4*s})k k>={m}')
        groups[B].append(C)
    return dict(groups)

if __name__=='__main__':
    for n in indices:
        print(schedule(n))
