"""Independent count of large-parameter classes, corridors, and finite exclusions."""
from AxisData import covered,period
from RingData import origin,early,period as ring_period
from joins import rays as same_rays
from Census import df,offset,radius,same,diagonal
from Assess import families,labels,grid,left,S,E,visits,test
from FirstReads import index
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction
import math,sys
if not __debug__: raise ValueError("Enable assertions")
rules=defaultdict(list)
for (i,u,v),(l,h) in df.items():
    assert (u,v)==(l%4,h%4)
    rules[i].append((l,h,4,4,'Earlier'))
def append(i,l,h,p,q,label):
    assert 32<=l and 32<=h and p%4==q%4==0
    assert (i,l%4,h%4) in left
    rules[i].append((l,h,p,q,label))
def data(name,skip=1):
    return [tuple(map(int,line.split())) for line in Path(name).read_text().splitlines()[skip:] if line!='PASS']
for l,h,on,t1,t2,x,y,d,stop,B in data('half.txt'):
    assert on==4622*l+5586*h+436587 and x==-4*(l+h)-39 and y==123 and d==0
    append(124,l,h,4,4,'Half')
for i,l,h,b,e,t,x,y in data('Triangle.txt'):
    assert i in (35,43)
    a=l+h-2 if i==35 else h+4
    if (l+h)%2:assert e-b==(a-2)*(24*a+168)
    else:assert (b,e)==(-1,-1)
    append(i,l,h,4,4,'Triangle')
for label,q in [('Return',4),('Split',8)]:
    for l,h,b,e,t,x,y in data(label+'.txt'):
        j=l+h-(l+h)%2
        assert e-b==(j+1)*(24*j+132)-312
        append(115,l,h,4,q,label)
proofs=iter(Path('NetworkData.txt').read_text().splitlines())
network=[]
for line in proofs:
    i,j,s,m,l,h,p,num,mode,shift,t,x,y=map(int,line.split())
    assert (j,s,m)==families[i] and p in (4,8,12,16) and abs(x)==abs(y)==2
    for _ in range(num):assert len(next(proofs).split())==8
    append(i,l,h,p,p,'Network')
    network.append((i,l,h,p,t,x,y))
assert len(network)==388
def check_log():
    lines=Path("NetworkLog.txt").read_text().splitlines()
    assert lines[0]=='label L H period stop dx dy' and lines[-1]=='PASS 388'
    assert [tuple(map(int,line.split())) for line in lines[1:-1]]==network

# Check disjointness of residue grids, independent of all cutoffs.
measures=Counter()
width=[0,0];limits={};rays=[]
for i in range(1,129):
    r=rules[i];a=math.lcm(*(p for l,h,p,q,label in r));b=math.lcm(*(q for l,h,p,q,label in r))
    done=set()
    for l,h,p,q,label in r:
        for u,v in product(range(l%p,a,p),range(h%q,b,q)):
            assert (u,v) not in done,(i,u,v,label)
            done.add((u,v))
        measures[label]+=Fraction(16,p*q)
    assert len(done)==a*b,(i,len(done),a*b)
    # For the correct residue, a value greater than start minus stride reaches the start.
    L=max([31]+[l-p for l,h,p,q,label in r])
    H=max([31]+[h-q for l,h,p,q,label in r])
    limits[i]=(L+1,H+1)
    j,s,m=families[i]
    x,y,dx,dy,ex,ey,na,nb,_=index[j,0,m]
    f=int(nb==2 or s<0)
    def loc(l,h):
        n=l+h;c=f*n+s*l
        return x+dx*n+ex*c,y+dy*n+ey*c
    for k,limit in enumerate((L,H)):
        for z in range(32,limit+1):
            l,h=(z,32) if k==0 else (L+1,z)
            p=loc(l,h);q=loc(l+k,h+1-k)
            rays.append((i,*p,q[0]-p[0],q[1]-p[1]))
assert sum(measures.values())==2048
# The remaining first-read rays are produced by FirstReads.py.
for row in data('first-reads.txt',5):rays.append((0,*row[-4:]))
assert len(rays)==25381 and sum(i==0 for i,*_ in rays)==8720
for i,x,y,u,v in rays:
    assert max(abs(u),abs(v))==4 and all(z in (-4,0,4) for z in (u,v))
    r=radius((x,y))
    assert any(abs(z)==r and z*d>0 and abs(d)==4 for z,d in [(x,u),(y,v)])
    if u*v:
        assert x*u>0 and y*v>0
        width[1]=max(width[1],abs(abs(x)-abs(y)))
    else:width[0]=max(width[0],abs(x if not u else y))

# The four eastward classes not covered by the first axis table.
east=Path('EastLog.txt').read_text().splitlines()
assert east[-1]=='PASS 4 rays 29 finite'
expected={}
for x in [1356,1372,1404,1420]:
    for y in range(x,640,-96):
        expected[y]=96 if y==x else 0
assert (0,1,88,0,0,272,0,4,0) in data('first-reads.txt',5)
for line in east[1:-1]:
    x,step,first,t,dx,dy=map(int,line.split())
    n=x//4-4
    assert step==expected.pop(x) and x==4*n+16
    assert (n,0,1,0,88)==visits((x,0),(0,0))[0][0]
    assert first==6076+256*n*n+2584*n+32*(n+2)+88
    assert abs(dx)==abs(dy)==2 and t>104
assert not expected and period%96==0
assert {(a,j) for a in [(1,0),(-1,0),(0,1),(0,-1)] for j in range(period) if (a,j) not in covered}=={((1,0),j) for j in range(period) if j%96 in (12,28,60,76)}

def trim(row):
    i,x,y,u,v=row
    k=max(0,(640-radius((x,y)))//4+1)
    x+=k*u;y+=k*v
    assert radius((x,y))>640
    if not x or not y:
        assert (not x and not u) or (not y and not v)
        return 'axis'
    for (a,b),(c,d),*_ in same_rays:
        if (c,d)!=(u,v):continue
        j=(x-a)//u if u else (y-b)//v
        if j>=0 and (x,y)==(a+j*u,b+j*v):return 'join'
    if u*v and abs(abs(x)-abs(y))<=16:
        p,z=origin((x,y))
        if all((p,j) in early for j in range(ring_period)):return 'strip'
    return i,x,y,u,v
trimmed=[trim(row) for row in rays]
kept=[t for t in trimmed if isinstance(t,tuple)]
assert len(set(kept))==len(kept)
assert len(kept)==24933
assert all(x*y and abs(x)!=abs(y) for i,x,y,u,v in kept)
def main_count(R):
    total=0
    for i,group in rules.items():
        for l,h,p,q,label in group:
            assert q%p==0
            # Split the first parameter into subprogressions of stride q.
            for t in range(q//p):
                k=(R-offset[i]-4*(l+h+t*p))//(4*q)
                if k>=0:total+=(k+1)*(k+2)//2
    return total

def report():
    print('Pairs modulo four, weighted by fraction covered')
    for label,n in sorted(measures.items()):print(label,n)
    print('Network periods',sorted(Counter(r[3] for r in network).items()))
    print('Full families',len(rules),'of 128')
    print('Sufficient simultaneous thresholds',*(max(t) for t in zip(*limits.values())))
    print('Containing rays',len(rays),'axis width',width[0],'diagonal width',width[1])
    print('Removed',sorted(Counter(t for t in trimmed if isinstance(t,str)).items()),'remaining rays',len(kept))
    print('Radius choices mainOutside provenHighways excluded left')
    old=main_count(640)
    for R in [640,1024,2048,4096,10000,100000,1000000,1000000000]:
        A=(2*R+1)**2-len(S)
        n=main_count(R)-old
        axis=4*(R-640)
        h=1639680+n+diagonal(R)+axis
        b=h+1270+same(R)
        assert b<=A and A-1640950-n<=len(rays)*((R-640+3)//4)
        assert A-b<=len(kept)*((R-640+3)//4)
        print(R,A,n,h,b,A-b)

if __name__=='__main__':
    if '--rays' in sys.argv:
        print('family x y dx dy')
        for row in kept:print(*row)
    elif '--limits' in sys.argv:
        print('family row sign offset sufficientL sufficientH')
        for i,r in limits.items():print(i,*families[i],*r)
    else:
        if '--check' in sys.argv: check_log()
        report()
