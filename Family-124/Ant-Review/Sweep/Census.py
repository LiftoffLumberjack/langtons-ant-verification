"""Count a disjoint subset of the provable exclusions in any square of radius >=640."""
from Assess import families,rules,left,grid,period,early,rays,S,test
from FirstReads import index
from RingData import joins,phases
from itertools import product
from fractions import Fraction
import sys
if not __debug__:raise RuntimeError("Enable assertions.")
def radius(p):
    return max(map(abs,p))
df={}
offset={}
for label,(j,s,m) in families.items():
    x,y,dx,dy,ex,ey,a,b,bit=index[j,0,m]
    f=int(b==2 or s<0)
    U=(x,dx+(f+s)*ex,dx+f*ex)
    V=(y,dy+(f+s)*ey,dy+f*ey)
    if U[1]!=U[2]: U,V=V,U
    assert abs(U[1])==4 and U[1]==U[2] and {abs(V[1]),abs(V[2])}=={0,4}
    d=U[0]*U[1]//4
    assert 14<=d<=27 and 128-abs(V[0])>16
    offset[label]=d
    # Give each residue the least starting pair for its infinite rectangle.
    for u,v in product(range(4),repeat=2):
        key=(label,u,v)
        starts=[(l+(u-l)%4,h+(v-h)%4) for l,h,p,_ in rules[label] if (u-l)%p==(v-h)%p==0]
        if label==124 and (u%2 or not v%2):
            starts.append((118+(u-118)%4,118+(v-118)%4))
        if starts:
            best=min(starts)
            assert all(best[0]<=a and best[1]<=b for a,b in starts)
            df[key]=best
assert set(df)==grid-left and len(df)==1769
assert not (joins&{p for p,j in early})
assert len(joins)==4 and {p for p,j in early}<=set(phases)
def bulk(R):
    total=0
    for (label,u,v),(l,h) in df.items():
        k=(R-offset[label]-4*(l+h))//16
        if k>=0:total+=(k+1)*(k+2)//2
    return total
def diagonal(R):
    total=0
    for p,j in early:
        # p at index zero lies in the old box. All positive indices for this
        # residue are covered, using the individual checks for any initial gap.
        total+=((R-radius(p))//4-j)//period-((640-radius(p))//4-j)//period
    return total
def same(R):
    total=0
    for a,d,*_ in rays:
        assert any(abs(x)==radius(a) and x*y>0 and abs(y)==4 for x,y in zip(a,d))
        if all(d):assert abs(abs(a[0])-abs(a[1]))<=16
        else:assert min(map(abs,a))<=8
        total+=(R-radius(a))//4-(640-radius(a))//4
    return total
def census(R):
    assert R>=640
    A=(2*R+1)**2-len(S)
    b=bulk(R)-bulk(640)
    c=diagonal(R)
    e=same(R)
    h=1639680+b+c
    total=h+1270+e
    assert 0<=total<=A
    print(R,A,b,c,e,h,total,A-total,round(float(Fraction(100*total,A)),6))
if __name__=='__main__':
    print('radius choices mainOutside diagonalHighwaysOutside joinsOutside allHighways excluded uncounted excludedPercent')
    for R in list(map(int,sys.argv[1:])) or [640,641,1024,2048,4096,10000,100000,1000000,1000000000]:
        census(R)
