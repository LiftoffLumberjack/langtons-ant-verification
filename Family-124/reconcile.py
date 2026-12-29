"""Compare certificates and produce the new necessary set. Python 3.9+."""
import csv,sys,hashlib
from collections import Counter
from pathlib import Path
from select_points import rows,samples,r,R
p=Path(__file__).resolve().parent
if not __debug__:raise ValueError("Enable assertions")
def read(name):
    data={}
    with open(name) as s:
        it=csv.reader(s)
        assert next(it)==['x','y','first_read','elapsed_end','dx','dy']
        for a in it:
            x,y,t,m,u,v=map(int,a)
            assert (x,y) not in data and abs(u)==abs(v)==2 and 0<t<95000000
            assert m%1024==0 and 1024<=m<=30000128 and r((x,y))>640
            data[x,y]=t,m,u,v
    return data
def save(name,values):
    with open(p/name,'w',newline='') as s:
        w=csv.writer(s,lineterminator='\n')
        w.writerows(values)
def digest(table):
    h=hashlib.sha256()
    for x,y in sorted(table):
        h.update(('%d,%d,%d,%d,%d,%d\n'%(x,y,*table[x,y])).encode())
    return h.hexdigest()
if len(sys.argv)>1:
    data={}
    for f in sys.argv[1:]:
        part=read(f)
        assert data.keys().isdisjoint(part)
        data.update(part)
    save('highways.csv',[['x','y','first_read','elapsed_end','dx','dy']]+[[x,y,*data[x,y]] for x,y in sorted(data)])
else:data=read(p/'highways.csv')
groups=samples()
assert data.keys()==set().union(*groups.values()) and len(data)==381014
print('Highways',len(data),'hash of sorted integer rows without header',digest(data))
for tag,qs in groups.items():
    assert qs<=data.keys()
    print(tag,len(qs),'all certified. Drift counts',sorted(Counter(data[z][2:] for z in qs).items()))
F=Counter(); C=Counter(); unc=[]; removed=0
for a in rows('progressions.csv'):
    i,f,x,y,u,v=map(int,a[:6])
    if a[-1]=='inf':
        C[i]+=1; k=0
        while (x+k*u,y+k*v) in data:k+=1
        assert k>=1
        # The first mask-eligible point cannot come after an infinite subray's first term.
        # Each such point lies at the beginning of its row, and the band is a prefix.
        z=x+k*u,y+k*v
        assert r(z)>R
        unc.append([i,f,*z,u,v,k])
        removed+=k
    else:
        F[i]+=int(a[-1])
        assert all((x+j*u,y+j*v) in data for j in range(int(a[-1])))
assert len(C)==8423 and len(F.keys()-C.keys())==55 and sum(F.values())==17607
assert sum(F[i] for i in F.keys()-C.keys())==3204
assert len(unc)==46614 and removed==sum(max(1,1+(R-r((int(z[2]),int(z[3]))))//max(abs(int(z[4])),abs(int(z[5])))) for z in rows('progressions.csv') if z[6]=='inf')
assert set(groups['finite']).isdisjoint(groups['first_infinite'])
print('Finite-only rows',len(F.keys()-C.keys()),'points',sum(F[i] for i in F.keys()-C.keys()))
print('Unbounded rows',len(C),'progressions',len(unc),'removed terms',removed,'including finite terms',removed+sum(F.values()))
print('Smallest remaining radius and first example',min((r(t[2:4]),t) for t in unc))
save('tails.csv',[['source_row','family','x','y','dx','dy','removed_prefix']]+unc)
save('status.csv',[['source_row','x','y','dx','dy','open_mask','finite_points','unbounded_subprogressions','status']]+
     [[i,*a[1:],F[i],C[i],'unbounded' if C[i] else 'finite_checked' if F[i] else 'previously_empty'] for i,a in enumerate(rows('remaining.csv'),1)])
assert len(groups['annulus'])==344192
print('B(704) totals including B(640) receipts',1639680+len(groups['annulus']),'highways,',1270+128,'exceptions,',1409**2-11,'eligible sites')
print('Largest delay to a certificate (not earliest onset)',max((m,q,t,u,v) for q,(t,m,u,v) in data.items()))
print('Total moves after contact',sum(m for _,m,_,_ in data.values()))
direct=read(p/'direct.csv')
ids=set(C)
dset=set(groups['first_open'])
for a in rows('progressions.csv'):
    i,f,x,y,u,v,n=a
    if int(i) not in ids:
        dset.update((int(x)+int(u)*j,int(y)+int(v)*j) for j in range(int(n)))
assert len(direct)==11870 and set(direct)==dset
assert all(data[q]==w for q,w in direct.items())
print('Second implementation agrees on all',len(direct),'placements, including first read, certificate time and drift')
