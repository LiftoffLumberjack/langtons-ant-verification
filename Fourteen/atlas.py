# SPDX-License-Identifier: MIT
"""Guess chart entries by exact interpolation. Only Lean certifies the chart."""
from itertools import product
from fractions import Fraction
from collections import defaultdict

# Internal order B, C, A. See verify.py for the mapping to Lean files.
common=[(-3,-2),(-4,-2),(-5,-1),(-3,1),(-8,-6),(4,1),(-13,-6),(-4,8),(2,9),(-2,8)]
seeds=[common+extra for extra in [
 [(-10,-7),(-9,-11),(-10,-18),(-12,-1)],
 [(-6,-7),(-9,-11),(-10,-18),(-13,-7)],
 [(-6,-9),(-8,-11),(-4,-15),(-12,-1)]]]

def observations(seed,D):
    x=y=h=0
    B=set(seed)
    cells=defaultdict(list)
    for t in range(450000):
        p=x,y
        b=p in B
        if -4*D<=x<4*D+4 and -4*D<=y<4*D+4:
            cells[p].append((t,h+4*b))
        h=(h+1-2*b)%4
        B.symmetric_difference_update([p])
        x+=(h==1)-(h==3)
        y+=(h==0)-(h==2)
    return cells

def matrix(points):
    # For a finite key, a ray, or a sector, choose independent point rows.
    pivots=[]
    for j,(x,y) in enumerate(points):
        row=[Fraction(a) for a in (1,x,y,x*x,y*y)]
        coeff=[Fraction(0)]*len(pivots)+[Fraction(1)]
        for p,r,c,i in pivots:
            v=row[p]
            row=[a-b*v for a,b in zip(row,r)]
            for k,b in enumerate(c): coeff[k]-=b*v
        if not any(row):continue
        p=next(i for i,a in enumerate(row) if a)
        row,coeff=[a/row[p] for a in row],[a/row[p] for a in coeff]
        pivots.append((p,row,coeff,j))
        if len(pivots)==5:break
    def fit(ts):
        answer=[0]*5
        for p,r,c,i in pivots[::-1]:
            a=sum(w*ts[q[3]] for w,q in zip(c,pivots))-sum(w*v for w,v in zip(r,answer))
            if a.denominator!=1:raise ValueError("nonintegral")
            answer[p]=int(a)
        return answer
    return fit
def chart(cells,D,K):
    groups=defaultdict(list)
    clip=lambda x:max(-K,min(K,x))
    for x,y in product(range(-D,D+1),repeat=2):
        groups[tuple(map(clip,(x,y,x+y,x-y)))].append((x,y))
    # First reject incompatible read lists.
    for key,points in groups.items():
        for r,s in product(range(4),repeat=2):
            first=None
            for x,y in points:
                a=tuple(c for t,c in cells[x*4+r,y*4+s])
                if (not a and (x*4+r,y*4+s)!=(-10,-2)) or (first is not None and first!=a):raise ValueError((key,r,s,x,y))
                first=a
    for key,points in groups.items():
        fit=matrix(points)
        data=[','.join(map(str,key))]
        for r,s in product(range(4),repeat=2):
            events=[cells[x*4+r,y*4+s] for x,y in points]
            fields=[]
            for col in zip(*events):
                stamp=fit([t for t,c in col])
                a,b,c,d,e=stamp
                if any(a+b*x+c*y+d*x*x+e*y*y!=tc[0] for (x,y),tc in zip(points,col)):raise ValueError("mismatch")
                fields.extend(stamp+[col[0][1]])
            data.append(','.join(map(str,fields)))
        yield ':'.join(data)
def make(seed):
    D=28
    cells=observations(seed,D)
    for K in range(5,12):
        try: table=list(chart(cells,D,K))
        except ValueError:continue
        return K,table,max(map(len,cells.values())),len(cells[0,0])
    raise ValueError("no suitable chart")
