import csv
pts=set()
for s in open('families.txt'):
 k,x,y,t,w,d,o=map(int,s.split())
 sx,sy=1 if x>=0 else -1,1 if y>=0 else -1
 pts.add((x,y))
 if t&1:pts.add((x+w*sx,y) if abs(x)>abs(y) else (x,y+w*sy))
 if t&2:pts.add((x+w*sx,y+w*sy))
 if t==3:pts.add((x+2*w*sx,y+w*sy) if abs(x)>abs(y) else (x+w*sx,y+2*w*sy))
for r in csv.DictReader(open('tails-after-97.csv')):
 pts.add((int(r['x']),int(r['y'])))
for s,high in [('small',False),('large',True)]:
 with open(s+'.txt','w') as f:
  for x,y in sorted(pts):
   if (max(abs(x),abs(y))>1450)==high:print(x,y,file=f)
