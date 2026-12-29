"""Filter the previous inventory by an identity for whole progressions."""
import csv
from collections import Counter
from pathlib import Path
from io import StringIO
if not __debug__: raise SystemExit('Run with assertions on')
root=Path(__file__).resolve().parent

def read(f):
    with (root/f).open(newline='') as stream:
        return list(csv.DictReader(stream))

def serialize(rows):
    stream=StringIO(newline='')
    writer=csv.DictWriter(stream,fieldnames=list(rows[0]))
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue().encode('utf8')

def nums(r,cols):
    return tuple(int(r[k]) for k in cols.split())

def row(a): return int(a['source_row'])

def calculate():
    seeds=read('remaining.csv')
    status=read('status-new.csv')
    before=read('tails-new.csv')
    assert len(seeds)==len(status)==8721
    assert len(before)==46510 and len(set(map(row,before)))==8408
    assert len({nums(r,'x y dx dy') for r in before})==46510
    after=[]
    resolved=[]
    for r in before:
        i=row(r)
        assert 1<=i<=len(seeds)
        f,x,y,dx,dy=nums(r,'family x y dx dy')
        ff,a,b,u,v=nums(seeds[i-1],'family x y dx dy')
        assert f==ff and (u or v)
        offset,stride=((x-a)//u,dx//u) if u else ((y-b)//v,dy//v)
        assert offset>=0 and stride>0
        assert (x,y,dx,dy)==(a+offset*u,b+offset*v,stride*u,stride*v)
        # Inverse of q = (4L-1, -4L-4H-24). Apply to anchor and step.
        if ((x+1)%16==8 and (-x-y-25)%8==4 and x>=135 and -x-y-25>=132
            and dx%16==0 and (dx+dy)%8==0 and dx>=0 and -dx-dy>=0):
            l,h,dl,dh=(x+1)//4,(-x-y-25)//4,dx//4,(-dx-dy)//4
            assert f==124 and (dl,dh) in {(0,4),(4,0)}
            assert (4*l-1,-4*(l+h)-24,4*dl,-4*(dl+dh))==(x,y,dx,dy)
            assert l>=34 and l%4==2 and h>=33 and h%2==1
            # For an H-ray, name the exact split between direct and strip cases.
            k=max(0,(127-h+3)//4) if dh else 0
            if dh:
                assert l<146 and h+4*k>=127
                if k: assert h+4*(k-1)<127
                assert all(33<=h+4*j<127 for j in range(k))
                assert h+4*k in (127,129) or k==0
            else: assert l==146 and h<127
            resolved.append(dict(r,L=l,H=h,dL=dl,dH=dh,finite_prefix=k,
                strip_L=l+k*dl,strip_H=h+k*dh,T0=3602*l+3774*h+149006,
                T_increment=3602*dl+3774*dh))
        else: after.append(r)
    # Independent enumeration from the closed form for the 97 targeted tails.
    got={(row(r),r['L'],r['H'],r['dL'],r['dH']) for r in resolved}
    expected={(6723+4*j,34+4*j,n-34-4*j,0,4) for j in range(25) for n in (171,173)}
    expected|={(6831+2*j,146,33+2*j,4,0) for j in range(47)}
    assert got==expected and len(resolved)==len(got)==97
    old=Counter(map(row,before))
    removed=Counter(map(row,resolved))
    final=Counter(map(row,after))
    closed=sorted(set(old)-set(final))
    assert closed==[6807,6811,6815,6819,6917,6919,6921,6923]
    assert old==removed+final and len(removed)==72
    for i,r in enumerate(status,1):
        assert row(r)==i and nums(r,'x y dx dy open_mask')==nums(seeds[i-1],'x y dx dy open_mask')
        assert int(r['unbounded_subprogressions'])==old[i]
        assert (r['status']=='unbounded')==bool(old[i])
        if i in removed:
            r['unbounded_subprogressions']=final[i]
            if final[i]==0:r['status']='closed_by_97'
    for r in resolved:r['row_closed']=int(row(r) in closed)
    for rows,expected in [(before,(621,180)),(after,(524,172))]:
        a=[row(r) for r in rows if r['family']=='124']
        assert (len(a),len(set(a)))==expected
    assert (len(after),len(final))==(46413,8400)
    print('PASS 97 progressions, 72 affected rows, 8 closed',closed)
    print('Finite terms before the certified strips',sum(r['finite_prefix'] for r in resolved))
    print('Remaining: 46413 tails on 8400 rows, including 524 on 172 family 124 rows')
    return {'resolved.csv':serialize(resolved),'tails-after-97.csv':serialize(after),
            'status-after-97.csv':serialize(status)}

def verify():
    for name,data in calculate().items():
        assert (root/name).read_bytes()==data,name

if __name__=='__main__': verify()
