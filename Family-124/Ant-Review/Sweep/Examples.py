"""Spot checks of indexing, branches, and arithmetic in the user-facing examples."""
from Query import classify
from Complete import families,index,limits,kept,network,visits,labels,offset,rules
from collections import Counter
def q(i,l,h):
    j,s,m=families[i]
    x,y,dx,dy,ex,ey,a,b,_=index[j,0,m]
    c=int(b==2 or s<0)*(l+h)+s*l
    p=x+dx*(l+h)+ex*c,y+dy*(l+h)+ey*c
    assert visits(p,(0,0))[0][0]==(l+h,j,0,c,m)
    return p
for i in range(1,129):
    l,h=limits[i]
    for a,b in [(l,h),(l+897,h+1000)]:
        p=q(i,a,b)
        assert 'Unresolved' not in classify(p)
for i,l,h,p,*_ in network:
    assert 'Network' in classify(q(i,l+p*199,h+p*207))
    visits.cache_clear()
# Check all 24,933 ray anchors against the predicted first-visit template.
for k,(i,x,y,u,v) in enumerate(kept):
    n,j,f,c,m=visits((x,y),(0,0))[0][0]
    if i:
        row,s,off=families[i]
        assert not f and (j,m)==(row,off)
        b=index[j,0,m][-2]
        l=s*(c-int(b==2 or s<0)*n)
        h=n-l
        assert min(l,h)>=32 and (l<limits[i][0] or h<limits[i][1])
        assert q(i,l,h)==(x,y)
        assert (x+u,y+v) in [q(i,l+1,h),q(i,l,h+1)]
    if k%64==0:visits.cache_clear()
print('Checked',len(network),'network indices and',len(kept),'ray anchors.')
for p in [(-3,3),(652,0),(1000000000,0),(-1000000004,0),(50000,50000),(3999,-8028),q(35,500,501),q(43,500,501),q(115,503,500),q(76,501,500),(-641,622),(-641,623)]:
    print(p,classify(p))
