"""Count necessary locations using the review archive. No new orbit simulations.
Run python3 -B sieve.py path/to/Ant-Review. Python 3.9+, assertions on.
The imported scripts change directory, so resolve paths at entry.
"""
from pathlib import Path
import sys, csv, math
from fractions import Fraction
from collections import Counter
if not __debug__: raise ValueError('Enable assertions')
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'Sweep'))
from Complete import rules, limits, families, index, kept, origin, early, ring_period, trimmed
def readcsv():
    with (root/'remaining.csv').open() as stream:
        r=csv.reader(stream)
        assert next(r)==['family','x','y','dx','dy','open_mask']
        return [tuple(map(int,x)) for x in r]
rows=readcsv()
assert len(rows)==len(set(x[:5] for x in rows))==8721
assert set(x[:5] for x in rows)<=set(kept)
assert Counter(x for x in trimmed if isinstance(x,str))=={'axis':16,'join':8,'strip':424}
assert sum(bin(z[-1]).count('1') for z in rows)==66825
# Reconstruct L,H and their increments on the main boundary rays.
main={}
for f,(A,B) in limits.items():
    row,s,m=families[f]
    x,y,dx,dy,ex,ey,a,b,_=index[row,0,m]
    g=int(b==2 or s<0)
    def point(l,h):
        n=l+h;c=g*n+s*l
        return x+n*dx+c*ex,y+n*dy+c*ey
    for dl,top in enumerate((A,B)):
        for z in range(32,top):
            l,h=(z,32) if dl==0 else (A,z)
            X,Y=point(l,h)
            u,v=point(l+dl,h+1-dl)
            u-=X;v-=Y
            skip=max(0,(640-max(abs(X),abs(Y)))//4+1)
            l+=skip*dl;h+=skip*(1-dl)
            key=f,*point(l,h),u,v
            assert key not in main
            main[key]=(l,h,dl,1-dl)
assert len(main)==16661 and set(main)=={r for r in kept if r[0]}
# For each ray k=0,1,... return (period, list of first forbidden indices).
# None means no cutoff. An index t on residue j excludes k=t,t+period,...
def sieve(r):
    f,x,y,u,v,mask=r
    assert 1<=mask<=255
    if f:
        assert mask==255
        L,H,a,b=main[r[:5]]
        P=math.lcm(*(p if a else q for l,h,p,q,_ in rules[f]))
        cuts=[]
        for j in range(P):
            X,Y=L+a*j,H+b*j
            selected=[(l,h) for l,h,p,q,_ in rules[f] if (X-l)%p==0 and (Y-h)%q==0]
            assert len(selected)==1
            l,h=selected[0]
            if (not a and X<l) or (not b and Y<h):cuts.append(None)
            else:cuts.append(j+P*((max(0,l-X,h-Y)+P-1)//P))
        return P,cuts
    near=bool(u*v and abs(abs(x)-abs(y))<=16)
    P=math.lcm(8,ring_period) if near else 8
    if near:
        base,t=origin((x,y))
        assert t>0 and origin((x+u,y+v))==(base,t+1)
    # RingCounts and RingProof include every positive earlier gap on a proved phase.
    return P,[j if not (mask>>(j%8))&1 or (near and (base,(t+j)%ring_period) in early)
              else None for j in range(P)]
Rs=[640,1024,2048,4096,10000,100000,1000000,1000000000]
count=Counter();stats=Counter();slope=Fraction();finite=0;last=0;classes=Counter()
for r in rows:
    f,x,y,u,v,mask=r
    D=max(abs(x),abs(y))
    assert D>640 and max(abs(u),abs(v))==4 and (abs(x+u)==D+4 or abs(y+v)==D+4)
    p,C=sieve(r)
    n=C.count(None)
    z=sum((c-j)//p for j,c in enumerate(C) if c!=None)
    grp='main' if f else 'special'
    stats[grp,'infinite' if n else 'finite' if z else 'empty']+=1
    stats[grp,'slope']+=Fraction(n,4*p)
    stats[grp,'finite points']+=z
    slope+=Fraction(n,4*p)
    finite+=z
    for j,c in enumerate(C):
        if c==None:classes[p]+=1
        elif c>j:last=max(last,D+4*(c-p))
        else:continue
        for R in Rs:
            K=(R-D)//4
            if c!=None:K=min(K,c-1)
            count[R]+=max(0,1+(K-j)//p)
print('Ray status',sorted(stats.items()))
print('Unbounded progressions by index period',sorted(classes.items()))
print('Coefficient',slope,'finite terms',finite,'last finite radius',last)
print('R, remaining locations, known exceptions outside 640, total non-highway upper bound')
joins=[15,13,13,10,15,14,10,9]
for R in Rs:
    J=sum((R-r)//4-(640-r)//4 for r in joins)
    print(R,count[R],J,1270+J+count[R])
# Validate the whole-tail description, then optionally export one row per nonempty progression.
assert sum(classes.values())==46614
assert slope==Fraction(60943,32) and finite==17607
assert count[1000000]==1902977639
if '--csv' in sys.argv:
    dest=Path(__file__).resolve().with_name('progressions.csv')
    with dest.open('w',newline='') as stream:
        out=csv.writer(stream)
        out.writerow(('source_row','family','x','y','dx','dy','terms'))
        for i,r in enumerate(rows,1):
            f,x,y,u,v,m=r
            p,C=sieve(r)
            for j,c in enumerate(C):
                if c!=j:out.writerow((i,f,x+j*u,y+j*v,p*u,p*v,'inf' if c is None else (c-j)//p))
