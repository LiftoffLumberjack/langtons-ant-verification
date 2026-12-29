"""Verify the receipt and print exact remaining residue classes."""
from RingData import *

lines=(here/'RingLog.txt').read_text().splitlines()
assert len(lines)==len(cases)+1 and lines[-1]==f'PASS {len(cases)}'
totals=Counter()
for row,line in zip(cases,lines):
    x,y,k,width,r,t=row
    a,b,j,pre,post,dx,dy,mask,n=map(int,line.split())
    assert (a,b,j)==(x,y,r)
    assert (t==post if r else n==-1)
    assert abs(dx)==abs(dy)==2
    totals[r]+=1
print('certificates by multiplier, 0 denotes finite',sorted(totals.items()))
print('width phases fully_classified partly_classified open highway joined excluded')
for d in range(17):
    selected={p for p in phases if abs(abs(p[0])-abs(p[1]))<=d}
    keys=[sum((p,j) in early for j in range(period))for p in selected-joins]
    N=len(selected)
    J=len(joins&selected)
    H=Fraction(sum(keys),period*N)
    print(d,N,J+keys.count(period),sum(0<k<period for k in keys),keys.count(0),
          H,Fraction(J,N),H+Fraction(J,N))
print('remaining classes x y modulus residue_count residues')
for p in phases:
    if p in joins:
        continue
    missing=[(p,j) not in early for j in range(period)]
    if any(missing):
        mod=next(m for m in range(1,period+1)
                 if period%m==0 and all(b==missing[j%m] for j,b in enumerate(missing)))
        print(*p,mod,sum(missing[:mod]),*(j for j in range(mod) if missing[j]))
