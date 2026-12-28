from pathlib import Path
def tables(n):
 tiles = Path('tiles'+str(n)).read_text().splitlines()
 r={}
 for line in Path('keys'+str(n)).read_text().splitlines():
  row=list(map(int,line.split(',')))
  vv=tiles[row[-1]].split(':')
  assert len(vv)==17 and vv[-1]==''
  vs=[]
  for v in vv[:-1]:
   f=list(map(int,v.split(','))) if v else []
   assert len(f)%7==0 and all(x==0 for x in f[5::7])
   vs.append([tuple(f[k:k+5]+[f[k+6]]) for k in range(0,len(f),7)])
  r[tuple(row[:4])]=vs
 return r
def at(r,x,y):
 X,Y=x//4,y//4
 return [(a+b*X+c*Y+d*X*X+e*Y*Y,h) for a,b,c,d,e,h in r[tuple(max(-21,min(21,j)) for j in (X,Y,X+Y,X-Y))][4*(x%4)+y%4]]
ns=[-18,-17,-16,-15,-14,-13,-4]
if __name__=='__main__':
 for n in ns:
  t=tables(n)
  print(n,'min',min(len(v) for a in t.values() for v in a),'12 hits at',len(at(t,-1,-4)),'1 hit at',len(at(t,-2,2)))
  for dx,dy in [(0,1),(1,0),(0,-1),(-1,0)]:
   loc=[i for i in range(-120,121) if any(len(at(t,dx*k+dy*i,dy*k-dx*i))==9 for k in range(500,504))]
   print(loc,end=' ')
  print(at(t,0,500)[:2],at(t,500,0)[:2])
