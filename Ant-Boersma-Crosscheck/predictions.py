"""Audit all active outputs of the distant-family replay against exact walks."""
from confirm import *
import re
def collect(d,partial=False):
 out={};num=zig=two=0
 for p in sorted(d.iterdir()):
  if p.name.endswith('.tmp'):continue
  lines=p.read_text().splitlines();seen=0;pending=None
  for line in lines:
   if line.startswith('lap '):continue
   if line.startswith('part '):
    m=re.search(r'squares (\d+), families (\d+), back on S (\d+), open 0 \(families with a zigzag (\d+), in two stages (\d+)\)',line)
    assert m,(p,line)
    a,b,c,z,t=map(int,m.groups());assert a==b+c==seen
    num+=a;zig+=z;two+=t;continue
   key,*data=line.split();data=tuple(map(int,data))
   if key in ('F','B'):
    assert data not in out and not pending
    seen+=1
    if key=='B':out[data]=()
    else:pending=data
   else:
    assert key=='P' and pending
    x,y,w,t,ax,ay,ux,uy,bx,by,vx,vy=data
    assert (pending[1:5])==(x,y,t,w)
    b1,b2=basis(pending)
    assert not t&1 or (ax,ay)==b1
    assert not t&2 or (bx,by)==b2
    out[pending]=(ux if t&1 else 0,uy if t&1 else 0,vx if t&2 else 0,vy if t&2 else 0)
    pending=None
  assert not pending
 assert num==len(out) and set(out)<=set(fam)
 print('Replayed',num,'families, zigzags',zig,'two stages',two)
 if not partial:assert set(out)==set(fam)
 return out
def records(out):
 return ''.join(('F ' if out[r] else 'B ')+' '.join(map(str,r+out[r]))+'\n' for r in fam)
def verify(out,walks,partial=False):
 small={}
 for x,y,c,e,u,v,l,h in walks:
  assert abs(u)==abs(v)==2 and l<h and (x,y) not in small
  small[x,y]=(u,v,l,h)
 large={(x,y):(u,v) for x,y,c,e,u,v in table('large.csv')}
 labels=set();tests=Counter();anchors=set()
 for i,row in enumerate(fam,1):
  if row not in out:continue
  k,x,y,t,w,d,o=row
  assert (i in back)==(not out[row])
  if i in back:continue
  ax,ay,bx,by=out[row]
  u,v,l,h=small[x,y];anchors.add((x,y))
  (a,b),(c,d)=basis(row)
  for p,q in [(1,0),(0,1),(1,1)]:
   if (p and not t&1) or (q and not t&2):continue
   xx=x+a*p+c*q;yy=y+b*p+d*q
   z=((ax*p+bx*q)*v-(ay*p+by*q)*u)//2
   assert small[xx,yy]==(u,v,l+z,h+z),(i,row,(p,q),out[row],small[x,y],small[xx,yy],z)
   tests['mixed' if p*q else 'single']+=1
   if o>=10000:tests['two_stage']+=1
   labels.add((xx,yy))
 print('Anchor highways',len(anchors),'distinct new placements including any overlaps',len(labels),'predictions',dict(tests))
 if partial:return
 points=set(plain('small.txt'));wide=set(plain('large.txt'))
 assert len(points)==97406 and len(wide)==3116 and set(large)==wide
 assert {p for p in points if not exc(*p)}==set(small)
 assert all(abs(a)==abs(b)==2 for a,b in large.values())
 assert len(anchors)==22346 and tests['mixed']==8802
 direct={(x,y):r for x,y,*r in plain('residual-audit.txt')}
 assert len(direct)==73 and set(direct)==set(plain('residual.txt'))
 for x,y,*r in walks:
  if (x,y) in direct:assert direct[x,y]==r
 print('Residuals outside original targeted set',len(set(direct)-points-wide))
 for x,y,c,e,u,v in table('residual.csv'):
  assert direct[x,y][:4]==[c,e,u,v]
 orient=Counter();lanes=0;starts=Counter()
 mappings=mapping()
 for j,(_,_,x,y,dx,dy,_) in enumerate(tails,1):
  starts[tuple((small.get((x,y)) or large[x,y])[:2])]+=1
  i,=[i for k,s,i in mappings[j] if k==0]
  if not i:continue
  row=fam[i-1];p,q=coords(row,x-row[1],y-row[2]);ax,ay,bx,by=out[row]
  u,v,l,h=small[row[1:3]]
  z=((ax*p+bx*q)*v-(ay*p+by*q)*u)//2
  if (x,y) in small:
   assert small[x,y]==(u,v,l+z,h+z),(j,row,x,y,small[x,y],(u,v,l+z,h+z))
   lanes+=1
  else:assert large[x,y]==(u,v)
  orient[u,v]+=1
 print("All 46413 starting placements have permanent highways",dict(starts))
 print("Matches at term zero against a mapped family",sum(orient.values()),"including lane checks",lanes)
 print("All 73 residual walks independently matched in first read, certificate time and drift.")
def cached():
 out={}
 for line in (root/'families-replayed.txt').read_text().splitlines():
  kind,*data=line.split();r=tuple(map(int,data))
  assert (kind,len(r)) in {('F',11),('B',7)}
  out[r[:7]]=r[7:]
 assert set(out)==set(fam) and records(out)==(root/'families-replayed.txt').read_text()
 verify(out,plain('walks.txt'))
if __name__=='__main__':cached()
