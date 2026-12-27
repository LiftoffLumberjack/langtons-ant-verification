"""Check each infinite spiral point by point. See Poses.md. Run in this directory."""
from pathlib import Path
import re
D=[(0,1),(1,0),(0,-1),(-1,0)]
boards=[]
for line in Path('boards.txt').read_text().splitlines():
 n,*l=map(int,line.split());p=list(zip(l[::2],l[1::2]));assert len(set(p))==n
 boards.append(set(p))
V="RRRRLLLLRLRRRRLRLLLLRRRRLRLLLLRL"
def walk(S,length=105000):
 p=(0,0);h=0;b=set(S);P=[];bits=[]
 for t in range(length):
  P.append((*p,h))
  bits.append('RL'[p in b]);h=(h+1+2*(p in b))%4
  b^={p};p=p[0]+D[h][0],p[1]+D[h][1]
 return P,''.join(bits)
def guess(P,w):
 runs=[(a.start(),(a.end()-a.start())//32) for a in re.finditer('('+V+')+',w)]
 r=[(i,*P[i],a,w[i+32*a:j])for (i,a),(j,b)in zip(runs,runs[1:])]
 for i in range(0,len(r)):
  for m in range(4,25):
   if i+2*m+1>=len(r):break
   triples=[]
   for j in range(m+1):
    a,b=r[i+j],r[i+j+m]
    dx=b[1]-a[1];dy=b[2]-a[2];g=b[4]-a[4]
    if a[5]!=b[5]or a[3]!=b[3]or abs(dx)not in(0,4)or abs(dy)not in(0,4) or max(abs(dx),abs(dy))!=4 or g not in (0,1,2):break
    triples.append((a[4],g,a[5],dx,dy))
   else:
    if triples[0][3:]==triples[-1][3:]:return (r[i][0],triples[:-1])


from collections import defaultdict,Counter
if not __debug__:raise SystemExit('Enable assertions')
def entries(P,w,t,rows):
 x,y,h=P[t]
 initial=x,y,h
 X,Y=rows[0][3:]
 for j,(a,b,f,dx,dy) in enumerate(rows):
  assert (X,Y)==(dx,dy)
  H=h
  for k,word in enumerate([V,f]):
   x0,y0,h0=x,y,h
   for m,turn in enumerate(word):
    yield (x,y,dx,dy,h0,j,k,m,a,b,turn=='L')
    h=(h+1+2*(turn=='L'))%4
    x+=D[h][0];y+=D[h][1]
   if not k:
    vx,vy=D[H]
    assert (x-x0,y-y0,h)==(4*vx,4*vy,H)
    x+=4*vx*(a-1);y+=4*vy*(a-1)
    X+=4*vx*b;Y+=4*vy*b
    dx,dy=X,Y
 assert (x-X,y-Y,h)==initial and (X,Y)==rows[0][3:]
def table(P,w,t,rows):
 data=defaultdict(list)
 for x,y,dx,dy,h,r,k,m,a,b,bit in entries(P,w,t,rows):
  assert dx%4==dy%4==0
  if not k:sw=bool(D[h][0])
  else:sw=not dx
  p,q,F,J,G=(y//4,x//4,dy//4,dx//4,D[h][0]) if sw else (x//4,y//4,dx//4,dy//4,D[h][1])
  if k:G=0
  assert abs(F)==1 and abs(J)<=1 and max(abs(p),abs(q))<=12, (r,k,m,p,q,F,J,G,a,b)
  if not k:assert abs(G)==1 and abs(b+G*J)<=1 and 0<=a<=12 and b>=0
  data[x%4,y%4].append((sw,p,q,F,J,G,r,k,m,a,b,bit))
 return data


def verify(index,S):
 P,w=walk(S,45000)
 t,rows=guess(P,w)
 data=table(P,w,t,rows)
 prefix=defaultdict(list)
 for (x,y,h),turn in zip(P[:t],w):
  prefix[x,y].append(turn=='L')
 assert all(max(abs(x//4),abs(y//4))<=12 for x,y in set(prefix)|S)
 # All constant terms have magnitude at most max(2M,M+M+A).
 M=max([abs(c) for group in data.values() for e in group for c in e[1:3]]+[max(abs(x//4),abs(y//4))for x,y in set(prefix)|S])
 A=max(a for a,b,f,dx,dy in rows)
 C=2*M+A+1
 holes=[]
 hit=0;tested=0
 for X in range(-2*C,2*C+1):
  for Y in range(-2*C,2*C+1):
   small=min(abs(X),abs(Y));diff=abs(abs(X)-abs(Y))
   if small>C or diff>C:continue
   for rx in range(4):
    for ry in range(4):
     point=(4*X+rx,4*Y+ry)
     visits=[]
     for sw,p,q,F,J,G,r,k,m,a,b,bit in data[rx,ry]:
      normal,tangent=(Y,X) if sw else (X,Y)
      n=F*(normal-p)
      if n<0:continue
      d=tangent-q-J*n
      c=G*d
      if k:
       if d:continue
      elif not 0<=c<a+b*n:continue
      visits.append((n,r,k,c,m,bit))
     visits.sort()
     assert all(u[:-1]!=v[:-1] for u,v in zip(visits,visits[1:]))
     bits=prefix.get(point,[])+[v[-1] for v in visits]
     assert all(v==((point in S)^(i%2))for i,v in enumerate(bits)),(index,point,bits)
     tested+=1
     hit=max(hit,len(bits))
     if not bits:
      assert diff<C
      v=(4 if X>0 else -4,4 if Y>0 else -4) if small==C else (0,0)
      holes.append((*point,*v))
 singletons={(x,y) for x,y,dx,dy in holes if not dx}
 rays=[]
 for x,y,dx,dy in holes:
  if dx==0:continue
  while (x-dx,y-dy) in singletons:
   x-=dx;y-=dy
   singletons.remove((x,y))
  rays.append((x,y,dx,dy))
 holes=sorted([(x,y,0,0)for x,y in singletons]+rays)
 nr=len(rays)
 print(index,len(S),t,len(rows),C,tested,hit,len(holes)-nr,nr,flush=True)
 return holes
if __name__=='__main__':
 print("index marks prefix rows cap representatives maxVisits singletons rays")
 assert len(boards)==17
 for index,S in enumerate(boards):
  holes=verify(index,S)
  if index<15:assert any(dx for x,y,dx,dy in holes)
  if index==15:assert set(holes)=={(-3,3,0,0),(-2,9,0,0)}
  if index==16:assert not holes
  for x,y,dx,dy in holes:print("omit",index,x,y,dx,dy)
