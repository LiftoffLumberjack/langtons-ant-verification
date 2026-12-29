from pathlib import Path
from collections import Counter
import csv
tails=[list(map(int,r)) for r in list(csv.reader(open("tails-after-97.csv")))[1:]]
res=[]
for a in list(csv.reader(open('mapping.csv')))[1:]:
 n,i,k,s,f=map(int,a)
 if f:continue
 j,b,x,y,u,v,_=tails[n-1]
 assert j==i and s==0
 res.append((n,i,k,x+k*u,y+k*v))
assert len(res)==len(set(r[3:] for r in res))==73
assert len({r[0] for r in res})==33
with open('residual.txt','w') as f:
 for row in res:print(*row[3:],file=f)
print(len(res),len({r[1] for r in res}),min(max(abs(x),abs(y)) for *_,x,y in res),max(max(abs(x),abs(y)) for *_,x,y in res))
