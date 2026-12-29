"""Elementary checks for the exact non-highway count, conditional on the classification."""
from confirm import *
from itertools import combinations
def check_counts():
 holes={(-3,3),(-2,9)}
 seed={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),(-6,-6),(4,1),(0,6)}
 points=holes|singles
 assert len(points)==9 and len(seed)==11 and not seed&points
 norm=lambda x,y:max(abs(x),abs(y))
 radii=[]
 for x,y,u,v in rays:
  r=norm(x,y)
  assert norm(u,v)==4 and norm(x+u,y+v)==r+4 and 0<r<=15
  radii.append(r)
  for a,b in points|seed:
   i=(a-x)//u if u else (b-y)//v
   assert i<0 or (x+i*u,y+i*v)!=(a,b)
 for (x,y,u,v),(a,b,c,d) in combinations(rays,2):
  det=u*d-v*c
  p=(a-x)*d-(b-y)*c
  q=(a-x)*v-(b-y)*u
  if det:assert p%det or q%det or p//det<0 or q//det<0
  else:assert q or ((a-x)%4 or (b-y)%4)
 assert max(norm(*p) for p in points|seed)<=15
 # Increasing the radius by four adds exactly one point from each ray.
 for R in range(15,19):
  assert 9+sum(1+(R-r)//4 for r in radii)==2*R-(10,9,8,8)[R%4]
 assert sum(exc(x,y) or (x,y) in holes for x in range(-128,129) for y in range(-128,129))==246
 print('Disjoint exceptional sets and count for all R >= 15 PASS')
if __name__=='__main__':check_counts()
