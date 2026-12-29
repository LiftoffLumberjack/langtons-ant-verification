"""Check counts, small placements and coverage of the progressions."""
from AxisData import *
lines=(here/'AxisLog.txt').read_text().splitlines()
assert len(lines)==len(cases)+1 and lines[-1]=='PASS '+str(len(cases))
for row,line in zip(cases,lines):
    x,y,k,w,r,t,v=row
    a,b,c,first,beg,end,stop,dx,dy=map(int,line.split())
    assert (x,y,r)==(a,b,c) and first>0 and stop>=104
    assert abs(dx)==abs(dy)==2 and (not r or stop==t)
    if v==1:
        n=(-x-44)//4
        assert 0<=beg<end<stop-104 and end-beg==n*(24*n+264)
    else:assert beg==end==-1
print('Axis progressions',len(witnesses),'finite gaps',len(cases)-len(witnesses))
print('Common period',period,'proved residues',len(covered),'out of',4*period)
for a in axes:print('Ray',a,'covered',sum((a,j) in covered for j in range(period)),'of',period)
