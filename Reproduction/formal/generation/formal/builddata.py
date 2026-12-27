# SPDX-License-Identifier: MIT
import sys
sys.path.insert(0,'../kit')
from lookup import c,prefix,time_of
from itertools import product
from functools import lru_cache

@lru_cache(None)
def equation(row):
    swap,p,q,f,j,w,a,b,block,part,m,g,r=row
    def T(X,Y):
        N,M=(Y,X) if swap else (X,Y)
        n=f*(N-p)
        z=w*(M-q-j*n)
        return time_of((n,block,part,z,m))
    A=T(0,0)
    B=(T(1,0)-T(-1,0))//2
    C=(T(0,1)-T(0,-1))//2
    XX=T(1,0)-A-B
    YY=T(0,1)-A-C
    return A,B,C,XX,YY,g+4*r
def stamps(X,Y,r,s):
    result=[]
    x,y=X*4+r,Y*4+s
    for t,h,z in prefix.get((x,y),[]):result.append((t,(t,0,0,0,0,h+4*z)))
    for row in c.TABLE[r,s]:
        swap,p,q,f,j,w,a,b,block,part,m,g,bit=row
        N,M=(Y,X) if swap else (X,Y)
        n=(N-p)*f
        if n<0:continue
        v=M-q-j*n
        if (part and v!=0) or (not part and not 0<=v*w<a+b*n):continue
        data=equation(row)
        t=data[0]+X*data[1]+Y*data[2]+X*X*data[3]+Y*Y*data[4]
        result.append((t,data))
    return tuple(z[1] for z in sorted(result))

grid={}
for x,y in product(range(-21,22),repeat=2):
    grid[x,y]=tuple(stamps(x,y,r,s) for r,s in product(range(4),repeat=2))
for K in range(3,16):
    seen={}
    def clip(n):return min(K,max(-K,n))
    def key(x,y):return tuple(map(clip,[x,y,x+y,x-y]))
    for (x,y),v in grid.items():
        if seen.setdefault(key(x,y),v)!=v:break
    else: break
print('K',K,'cells',len(seen),'templates',len(set(seen.values())))
with open('Tables.lean','w') as out:
    print('import Atlas\nnamespace Ant\n',file=out)
    print('def atlas : Atlas := parseAtlas "',file=out,end='')
    for i,(k,v) in enumerate(seen.items()):
        if i:print(';',file=out,end='')
        print(','.join(map(str,k)),file=out,end='')
        for visits in v:
            print(':'+','.join(str(a) for e in visits for a in e),file=out,end='')
    print('"\nend Ant',file=out)
