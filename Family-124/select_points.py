"""Regenerate finite test set from the archived review and progression table."""
import csv,collections
from pathlib import Path
p=Path(__file__).resolve().parent
R=704
def r(q):return max(map(abs,q))
def rows(f):
    with open(p/f) as s:
        it=csv.reader(s); next(it); yield from it
def samples():
    early=set()
    for a in rows('remaining.csv'):
        f,x,y,u,v,m=map(int,a)
        j=next(j for j in range(8) if m>>j&1)
        early.add((x+u*j,y+v*j))
    assert len(early)==8721
    finite=set(); tips=set(); ir=set(); fr=set()
    for a in rows('progressions.csv'):
        i,f,x,y,u,v=map(int,a[:6])
        if a[-1]=='inf':
            ir.add(i);tips.add((x,y))
        else:
            fr.add(i)
            for j in range(int(a[-1])):finite.add((x+u*j,y+v*j))
    assert (len(finite),len(tips),len(fr-ir),len(ir),len(fr|ir))==(17607,46614,55,8423,8478)
    joins=set()
    for x,y,u,v in [(-15,-9,-4,-4),(-9,6,-4,4),(0,-9,4,-4),(10,8,4,4),(-8,-15,0,-4),(10,-2,4,0),(-8,-14,0,-4),(9,-2,4,0)]:
        joins.update((x+j*u,y+j*v) for j in range(R//4+1) if 640<r((x+j*u,y+j*v))<=R)
    assert len(joins)==2*(R-640)
    band={(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if max(abs(x),abs(y))>640}
    assert len(band)==(2*R+1)**2-1281**2 and not joins&(finite|tips|early)
    assert not finite & tips
    return dict(first_open=early,finite=finite,first_infinite=tips,annulus=band-joins)
if __name__=='__main__':
    groups=samples(); allq=set().union(*groups.values())
    for g,q in groups.items():print(g,len(q),min(map(r,q)),max(map(r,q)))
    print('union',len(allq))
    with open(p/'points.txt','w') as s:
        for x,y in sorted(allq):print(x,y,file=s)
