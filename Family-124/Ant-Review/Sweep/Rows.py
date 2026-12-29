"""Sweep geometry and exact read colors for Triangle.md."""
if not __debug__: raise SystemExit('Enable assertions.')
U='ENES'
A='ENENWNESWSESWN'
D='ENWNWNESWSWNESENWSWS'
F='ENWNWSENESWNWNESWSWSESESWNENESWNWSENENWSESESWNENESWNWSENENESWNWNESWSENWNWSWNWNWSEN'
directions={v:1j*(-1j)**k for k,v in enumerate('NESW')}
def row(k):
    before={};after={};p=0j;h=1j
    def read(part,lo,hi):
        nonlocal p,h
        for m in part:
            assert lo<=p.real<=hi and -1<=p.imag<=4
            t=directions[m]
            c=t==1j*h
            assert c or t==-1j*h
            before.setdefault(p,c)
            assert after.get(p,c)==c
            after[p]=not c
            p+=t;h=t
    for j in range(k):
        assert p==2*j and h==(1j if j==0 else -1j)
        read(U,2*j,2*j+2)
    assert p==2*k and h==-1j
    read(A,2*k,2*k+2)
    for j in reversed(range(k)):
        assert p==2*j+3+1j and h==(1j if j==k-1 else -1j)
        read(D,2*j+1,2*j+4)
    assert p==1+1j and h==-1j
    read(F,-1,5)
    assert p==4j and h==1j
    d=2*k
    rows=[
       (0,3,[],[0,1,2,3]),
       (0,d+2,range(1,d+2),[4,d+1,d+2]),
       (-1,d+2,[-1,d+2],[5,d+1]),
       (-1,d+2,[-1,0,d+2],[0,1,2,3,5]),
       (-1,d+2,[-1,0],[4,d+2]),
       (-1,d+1,[-1],range(1,d+2))]
    for phase,found in enumerate([before,after]):
        expected={x+y*1j:x in r[phase+2] for y,r in enumerate(rows,-1) for x in range(r[0],r[1]+1)}
        assert found==expected
    return before,after
for k in (6,8,10,12):
    b,a=row(k);c,_=row(k+2)
    c={p+4j:v for p,v in c.items()}
    assert a.keys()&c.keys()=={x+3j for x in range(4)}|{x+4j for x in range(2*k+2)}
    assert all(a[p]==c[p] for p in a.keys()&c.keys())
print('Growing sweep table and overlaps passed.')
