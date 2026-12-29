"""Prove the first-read formula over each entire family by the turn-word method.
Uses only coordinates, steps, types, and lap labels from the family list.
No Boersma motion code is needed. Run from the Crosscheck directory."""
import sys
from confirm import *
sys.path.insert(0,str(root/'baseline'))
import joins as J

# A fixed word can contribute only when a residual vanishes. Require constant
# truth by sign along each generator separately (no divisibility shortcuts).
def strict_equal(x,s):
 if x==0:
  assert s==0
  return True
 assert x*s>=0
 return False
J.eq=strict_equal
J.visits.cache_clear()
def time(key):
 n,r,f,c,i=key
 a,b,k=J.E.PLAN[r]
 t=6076+256*n*n+2584*n+sum(32*(A+B*n)+K for A,B,K in J.E.PLAN[:r])
 return t+32*(a+b*n if f else c)+i

def proof(row):
 k,x,y,t,w,d,o=row
 assert w%4==0 and max(abs(x),abs(y))>J.edge
 # One coordinate keeps the whole quadrant outside all prefix visits.
 (a,b),(c,d)=basis(row)
 assert any(abs(z)>J.edge and s*z>=0 and u*z>=0 for z,s,u in ((x,a,c),(y,b,d)))
 left=J.visits((x,y),(a,b) if t&1 else (0,0))
 right=J.visits((x,y),(c,d) if t&2 else (0,0))
 assert left and len(left)==len(right)
 for (p,dp,h),(q,dq,g) in zip(left,right):assert p==q and h==g
 p,dp,h=left[0];q,dq,g=right[0]
 # Start of lap k is the first read of (10+4k,8+4k).
 assert (k-1,1,1,0,28)<=p<(k,1,1,0,28)
 for s,m in ((dp,1),(dq,2)):
  assert s[0]==(w//4 if t&m else 0)
  assert s[1]==s[2]==s[4]==0
 # The boundary events are fixed words whose copy index is always zero.
 assert not p[2] or p[3]==dp[3]==dq[3]==0
 return p,dp,dq,h,len(left)

def check():
 anchor,slope,h=J.visits((410,408),(4,4))[0]
 assert (anchor,slope,h)==((99,1,1,0,28),(1,0,0,0,0),(0,1))
 times={(x,y):c for x,y,c,*_ in plain('walks.txt')+table('large.csv')}
 cert=[proof(row) for row in fam]
 def verify(i,u,v,x,y):
  p,dp,dq,h,n=cert[i-1]
  key=tuple(a+b*u+c*v for a,b,c in zip(p,dp,dq))
  assert time(key)==times[x,y],(i,u,v,x,y)
 tests=0
 for i,row in enumerate(fam,1):
  if i in back:continue
  k,x,y,t,w,d,o=row
  (a,b),(c,d)=basis(row)
  for u in range(1+int(bool(t&1))):
   for v in range(1+int(bool(t&2))):
    verify(i,u,v,x+u*a+v*c,y+u*b+v*d);tests+=1
 assignments=mapping();starts=0
 for j,(_,_,x,y,*_) in enumerate(tails,1):
  i,=[i for k,s,i in assignments[j] if k==0]
  if not i:
   assert time(J.visits((x,y),(0,0))[0][0])==times[x,y]
   continue
  r=fam[i-1]
  u,v=coords(r,x-r[1],y-r[2])
  verify(i,u,v,x,y);starts+=1
 print("Uniform first-read lap, heading and visit ordering",len(cert),"families.")
 print("Exact first-read times matched",tests,"family tests and",starts,"mapped progression starts.")
 print("Other progression starts matched directly",len(tails)-starts)
 print("Baseline visit counts per family",sorted(Counter(r[-1] for r in cert).items()))
if __name__=='__main__':check()
