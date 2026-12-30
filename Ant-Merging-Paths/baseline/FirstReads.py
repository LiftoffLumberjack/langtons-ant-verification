"""Complete first-read partition on S from double lap 64 onward.
Use Python 3.9+ with assertions enabled. Reuses joins.py and exceptions.py.
SPDX-License-Identifier: MIT. Copyright (c) 2026 Payden Miller.
"""
from joins import E, words, table, edge, S
if not __debug__: raise SystemExit("Enable assertions")
N=64
OFF=(0,1,2,10,11,12,15,21)
index={(j,kind,m):(x,y,dx,dy,ex,ey,a,b,bit)
       for x,y,dx,dy,ex,ey,a,b,j,kind,m,bit in E.templates(words)}

def nonneg(z,i,j):
    if z>=0 and i>=0 and j>=0: return True
    if z<0 and i<=0 and j<=0:return False
    raise ValueError(('varies',z,i,j))
def zero(z,i,j):
    if z==i==j==0:return True
    if z>0 and i>=0 and j>=0:return False
    if z<0 and i<=0 and j<=0:return False
    raise ValueError(('equality',z,i,j))

def first(j,kind,m,n1,n2,c,ci,cj):
    """Check the first-read status of one letter for all i,j' >= 0.
    n = N+n1*i+n2*j', copy = c+ci*i+cj*j'.
    """
    x,y,dx,dy,ex,ey,na,nb,bit=index[j,kind,m]
    if kind:assert c==ci==cj==0
    else:
        assert 0<=c<na+nb*N and 0<=ci<=nb*n1 and 0<=cj<=nb*n2
    X=x+dx*N+ex*c;Y=y+dy*N+ey*c
    xx=(X,dx*n1+ex*ci,dx*n2+ex*cj)
    yy=(Y,dy*n1+ey*ci,dy*n2+ey*cj)
    assert any(abs(z)>edge and z*i>=0 and z*k>=0 for z,i,k in (xx,yy))
    assert all(k%4==0 for k in xx[1:]+yy[1:])
    xx=tuple(z//4 for z in xx);yy=tuple(z//4 for z in yy)
    earlier=False
    self_found=False
    for swap,p,q,f,g,w,a,b,r,part,o,_ in table[X%4,Y%4]:
        (u,ui,uj),(v,vi,vj)=(yy,xx) if swap else (xx,yy)
        n=f*(u-p);ni=f*ui;nj=f*uj
        if not nonneg(n,ni,nj):continue
        d=v-q-g*n;di=vi-g*ni;dj=vj-g*nj
        l=w*d;li=w*di;lj=w*dj
        if part:
            if not zero(d,di,dj):continue
        elif not nonneg(l,li,lj) or not nonneg(a+b*n-l-1,b*ni-li,b*nj-lj):
            continue
        for z,az,bz in ((n-N,ni-n1,nj-n2),(r-j,0,0),(part-kind,0,0),
                        (l-c,li-ci,lj-cj),(o-m,0,0)):
            if not zero(z,az,bz):
                if z<0:earlier=True
                break
        else:
            assert not self_found
            self_found=True
    assert self_found
    if not earlier:assert not bit
    return (not earlier,X,Y,dx*n1+ex*ci,dy*n1+ey*ci)

def rays(j,a,b):
    for c in range(32):yield c,0
    if b==2:
        for u in range(-31,32):yield N+u,1
    for u in range(-31,a):yield b*N+u,b

def early():
    stream=E.simulate(6076+256*N*N+2584*N)
    seen={next(stream)[:2] for _ in range(6076)}
    assert len(seen)==1386 and S<=seen
    for n in range(N):
        before=len(seen)
        for _ in range(2840+512*n):
            seen.add(next(stream)[:2])
        assert len(seen)-before==128*n+656
    assert len(seen)==301418 and max(max(abs(x),abs(y)) for x,y in seen)==280

def verify():
    early()
    assert len(index)==sum(32+k for _,_,k in E.PLAN)
    assert S=={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),(-6,-6),(4,1),(0,6)}
    count=0
    anchors=[]
    for j,(a,b,k) in enumerate(E.PLAN):
        assert b in (1,2)
        for s in (-1,1):
            if b==1 and s!= (1 if j%2 else -1):continue
            f=int(b==2 or s<0)
            fresh=[]
            for m in range(32):
                if first(j,0,m,1,1,f*N+s*32,f+s,f)[0]:
                    fresh.append(m)
            assert tuple(fresh)==OFF
            count+=len(fresh)
        for c,ci in rays(j,a,b):
            for m in range(32):
                yes,x,y,dx,dy=first(j,0,m,1,0,c,ci,0)
                if yes:anchors.append((j,0,m,c,ci,x,y,dx,dy))
        for m in range(k):
            yes,x,y,dx,dy=first(j,1,m,1,0,0,0,0)
            if yes:anchors.append((j,1,m,0,0,x,y,dx,dy))
    assert count==128 and len(anchors)==8720 and sum(z[1] for z in anchors)==272
    assert all(dx or dy for *_,dx,dy in anchors)
    print('Two-parameter families',count)
    print('Fresh rays from V',sum(1 for z in anchors if z[1]==0))
    print('Fresh rays from fixed words',sum(1 for z in anchors if z[1]==1))
    print('Total rays',len(anchors))
    return anchors

if __name__=='__main__':
    rows=verify()
    print('row fixed offset copy64 copyStride x64 y64 dx dy')
    for z in rows:print(*z)
