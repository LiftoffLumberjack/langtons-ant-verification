"""Check a mapping using Cartesian coordinates, apart from its generator.
All row numbers are one-based data rows. Run with Python 3.9+, no -O."""
from collections import defaultdict,Counter
from pathlib import Path
import csv,sys,hashlib,math
if not __debug__:raise SystemExit("Enable assertions")
root=Path(__file__).resolve().parent
def table(name):
 with (root/name).open() as f:return [tuple(map(int,l)) for l in list(csv.reader(f))[1:]]
def plain(name):
 return [tuple(map(int,line.split())) for line in (root/name).read_text().splitlines()]
def digest(name):return hashlib.sha256((root/name).read_bytes()).hexdigest()
assert digest('families.txt')=='b3379224b39ec559870585f4aed7cf32bd1b93266b11ee363fd337238f632b69'
assert digest('tails-after-97.csv')=='04c2df1c39a0dfc5abdeeb35fd3c6d12cd9842cc36b8544c220da042aff71f08'
rays=[(-15,-9,-4,-4),(-9,6,-4,4),(0,-9,4,-4),(10,8,4,4),(-8,-15,0,-4),(10,-2,4,0),(-8,-14,0,-4),(9,-2,4,0)]
singles={(-7,-9),(-5,-8),(-4,10),(1,12),(3,1),(5,-4),(-5,2)}
def exc(x,y):
 if (x,y) in singles:return True
 for a,b,u,v in rays:
  k=(x-a)//u if u else (y-b)//v
  if k>=0 and (x,y)==(a+k*u,b+k*v):return True
 return False
def basis(row):
 k,x,y,t,w,d,o=row
 sx=w if x>=0 else -w
 sy=w if y>=0 else -w
 return ((sx,0) if abs(x)>abs(y) else (0,sy)),(sx,sy)
def coords(row,x,y):
 (a,b),(c,d)=basis(row)
 det=a*d-b*c
 m=x*d-y*c;n=a*y-b*x
 assert det and m%det==n%det==0
 m//=det;n//=det
 assert m>=0 and n>=0 and (not m or row[3]&1) and (not n or row[3]&2)
 return m,n
fam=plain('families.txt')
tails=table('tails-after-97.csv')
assert len(fam)==22354 and len(tails)==46413
assert len(set((r[1],r[2])for r in fam))==len(fam)
back={i for i,(_,x,y,*r) in enumerate(fam,1) if exc(x,y)}
assert back=={2935,3361,6601,6602,9880,9895,10754,11572}
def mapping():
 cases=defaultdict(list)
 for n,j,k,s,i in table('mapping.csv'):
  assert 1<=n<=len(tails) and j==tails[n-1][0] and 0<=i<=len(fam)
  assert k>=0 and s>=0 and (i or not s)
  cases[n].append((k,s,i))
 assert len(cases)==len(tails)
 return cases
def check(rows):
 direct={(x,y) for x,y,c,e,dx,dy in table('residual.csv') if abs(dx)==abs(dy)==2}
 assert len(direct)==73
 hits=set();used=set();count=Counter();sources=set();hist=Counter();affected=set()
 for n,(src,tag,x,y,u,v,_) in enumerate(tails,1):
  parts=rows[n];hist[tag]+=1
  mod,={s for k,s,i in parts if s}
  starts={}
  finite=set()
  for k,s,i in parts:
   xx=x+k*u;yy=y+k*v
   if s:
    assert k%mod not in starts
    starts[k%mod]=k;count['infinite']+=1
   else:
    assert k not in finite;finite.add(k);count['singletons']+=1
   if not i:
    assert (xx,yy) in direct and not exc(xx,yy)
    hits.add((xx,yy));affected.add(n);sources.add(src);continue
   assert i not in back
   r=fam[i-1]
   coords(r,xx-r[1],yy-r[2]);coords(r,s*u,s*v)
   used.add(i)
  assert set(starts)==set(range(mod))
  assert finite=={j for r,k in starts.items() for j in range(r,k,mod)}
  count['period one']+=mod==1
  count['one family from term zero']+=len(parts)==1
 assert hits==direct and len(affected)==33 and len(sources)==15
 assert len(used)==8311
 print('Cartesian membership and disjoint exhaustion PASS',dict(count))
 print('Direct exceptions to family membership',len(hits),'on',len(affected),'progressions on',len(sources),'rows')
 print('Boersma family IDs used',len(used),'out of',len(fam),'original progressions by group',len(hist))
def confirm():
 rows=mapping();check(rows)
 a=rows[1].pop()
 try:check(rows)
 except (AssertionError,ValueError):pass
 else:raise AssertionError("missing tail accepted")
 rows[1].append((a[0],a[1],1 if a[2]!=1 else 2))
 try:check(rows)
 except (AssertionError,ValueError):pass
 else:raise AssertionError("wrong family accepted")
 print("PASS both negative controls")
if __name__=='__main__':confirm()
