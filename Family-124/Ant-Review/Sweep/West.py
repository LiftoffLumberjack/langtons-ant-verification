"""Reconstruct the color and footprint table for the west-axis sweep."""
U='ENES'
A='ENENWNESWSESWN'
D='ENWNWNESWSWNESENWSWS'
F='ENWNWSENESWNWNESWSWSESESWNENESWNWSENENWSESESWNENESWNWSENENESWNWNESWSENWNWSWNWNWSEN'
if not __debug__:raise RuntimeError('Enable assertions')
def check(k):
 p,h=0,1j
 before,after={},{}
 def run(w,low,high):
  nonlocal p,h
  for c in w:
   assert low<=p.real<=high
   t=(1j,1,-1j,-1)['NESW'.index(c)]
   b=t==h*1j
   assert b or t==-h*1j
   before.setdefault(p,b)
   assert after.get(p,b)==b
   after[p]=not b
   p+=t;h=t
 for a in range(k):
  assert p==2*a
  run(U,2*a,2*a+2)
 z=2*k
 assert p==z and h==-1j
 run(A,z,z+2)
 for a in reversed(range(k)):
  assert p==2*a+3+1j
  run(D,2*a+1,2*a+4)
 assert p==1+1j and h==-1j
 run(F,-1,5)
 assert p==4j and h==1j
 table=[
  (0,3,[],[0,1,2,3]),
  (0,z+2,range(1,z+2),[4,z+1,z+2]),
  (-1,z+2,[-1,z+2],[5,z+1]),
  (-1,z+2,[-1,0,z+2],[0,1,2,3,5]),
  (-1,z+2,[-1,0],[4,z+2]),
  (-1,z+1,[-1],range(1,z+2))]
 for j,m in enumerate([before,after]):
  assert m=={x+(y-1)*1j:x in row[2+j]for y,row in enumerate(table)
             for x in range(row[0],row[1]+1)}
 assert len(U)==4 and len(A)==14 and len(D)==20 and len(F)==82
for k in (8,10,12,14,16):check(k)
print('West sweep word and table passed for k = 8, 10, 12, 14, 16.')
