"""Prove eight infinite families of additions preserve both omissions.
Also verify a small number of individual placements. Python 3.9 or later."""
import exceptions as E
from collections import defaultdict,Counter
from functools import lru_cache

if not __debug__:raise RuntimeError("Enable assertions")
S=E.FIXED | {(4,1),(0,6)}
E.SEED=S.copy()
holes={(-3,3),(-2,9)}
T=list(E.simulate(10000))
words={k:[r[-1] for r in T[6076+off:6076+off+k]] for k,off in E.OFFSETS.items()}
table=E.table(words)
prefix=defaultdict(list)
heads={}
for t,(x,y,u,v,b) in enumerate(T[:6076]):
    prefix[x,y].append(((-1,0,0,0,t),(0,)*5,(u,v)))
prior=set(prefix)|S
edge=max(max(abs(x),abs(y)) for x,y in prior)
pose=(14,-14,0,1)
for row,(a,b,k) in enumerate(E.PLAN):
    for kind,word in enumerate((words[32],words[k])):
        pieces,p=E.draw(pose,word)
        for i,(_,_,u,v,_) in enumerate(pieces):heads[row,kind,i]=(u,v)
        if kind:pose=p
        else:
            assert p[2:]==pose[2:]
            pose=E.draw(pose,word*a)[1]
assert pose==(18,-18,0,1)

# Affine values are pairs (constant, slope) in the unbounded integer l >= 0.
def ge(x,s):
    assert (x>=0 and s>=0) or (x<0 and s<=0),(x,s)
    return x>=0
def eq(x,s):
    if s==0:return x==0
    assert x*s>0 or x%s!=0,(x,s)
    return False
def compare(a,b):
    for x,y,u,v in zip(a[0],b[0],a[1],b[1]):
        if x==y:
            assert u==v
        else:
            assert (x-y)*(u-v)>=0,(a,b)
            return -1 if x<y else 1
    return 0
@lru_cache(None)
def visits(p0,move):
    x,y=p0;dx,dy=move
    assert dx%4==dy%4==0
    if dx or dy:assert any(c*d>0 and abs(c)>edge for c,d in zip(p0,move))
    X,Y=x//4,y//4
    dX,dY=dx//4,dy//4
    found=prefix.get(p0,[]).copy()
    for swap,p,q,f,j,w,a,b,row,kind,i,bit in table[x%4,y%4]:
        z,t,dz,dt=(Y,X,dY,dX) if swap else (X,Y,dX,dY)
        n,dn=f*(z-p),f*dz
        if not ge(n,dn):continue
        d,dd=t-q-j*n,dt-j*dn
        c,dc=w*d,w*dd
        if kind:
            if not eq(d,dd):continue
        elif not ge(c,dc) or not ge(a+b*n-1-c,b*dn-dc):continue
        found.append(((n,row,kind,c,i),(dn,0,0,dc,0),heads[row,kind,i]))
    found.sort()
    assert all(compare(a,b)<0 for a,b in zip(found,found[1:]))
    return found

def certify(q,move,old,new):
    assert q not in S
    e=visits(q,move)[0]
    pose=(*q,*e[2])
    def run(n,changed):
        v=Counter()
        p=pose
        for _ in range(n):
            a=p[:2]
            assert a not in holes
            events=visits(a,move)
            before=sum(compare(j,e)<0 for j in events)
            bit=(a in S)^((before+v[a])%2)^(changed and a==q)
            if not changed:
                j=events[before+v[a]]
                assert j[2]==p[2:]
            v[a]+=1
            p=E.turn(*p,bit)
        return p,v
    p,A=run(old,False)
    r,B=run(new,True)
    assert p==r,(q,p,r)
    for z in A.keys()|B.keys():
        events=visits(z,move)
        before=sum(compare(j,e)<0 for j in events)
        remaining=len(events)-before-A[z]
        assert remaining>=0 and before+B[z]+remaining>0,(q,z)
        if remaining:assert (A[z]-B[z]+(q==z))%2==0,(q,z)
# (anchor, stride, original segment length, modified segment length)
rays=[((-15,-9),(-4,-4),143,159),((4,-13),(4,-4),143,159),
      ((-13,10),(-4,4),143,159),((10,8),(4,4),143,159),
      ((-8,-15),(0,-4),31,43),((-8,-14),(0,-4),49,21),
      ((10,-2),(4,0),31,43),((9,-2),(4,0),49,21)]
# The cases at (-5,-8) and at the two unseen points are handled separately.
singles=[((3,1),881,881),((-5,2),10,18),((-7,-9),360,348),
         ((0,-9),143,159),((5,-4),653,669),((-9,6),143,159),
         ((-4,10),33,1),((1,12),43,55)]
def shift(a,d,k):return tuple(x+k*y for x,y in zip(a,d))
def all_checks():
    for a,old,new in singles:certify(a,(0,0),old,new)
    for a,d,old,new in rays:
        for k in range(20):certify(shift(a,d,k),(0,0),old,new)
        certify(shift(a,d,20),d,old,new)
        print("Certified",a,"+",d,"k for k >= 0")
    print("Certified all eight rays and eight single placements.")
if __name__=='__main__':all_checks()
