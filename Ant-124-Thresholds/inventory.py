"""Apply only the new sufficient condition to the published residual progressions."""
import csv
import io
from pathlib import Path
from collections import Counter
if not __debug__: raise SystemExit("Enable Python assertions")
base=Path(__file__).resolve().parent/"inventory"

def read(name):
    with (base/name).open(newline="") as f: return list(csv.DictReader(f))

def encode(rows):
    s=io.StringIO(newline="")
    w=csv.DictWriter(s,fieldnames=list(rows[0]))
    w.writeheader()
    w.writerows(rows)
    return s.getvalue().encode("utf-8")

def row(r): return int(r["source_row"])
def nums(r,fields): return tuple(int(r[k]) for k in fields.split())
def apply():
    source=read("remaining.csv")
    before=read("tails-after-124.csv")
    status=read("status-after-124.csv")
    assert len(source)==len(status)==8721
    assert len(before)==46605
    old=Counter(map(row,before))
    assert len(old)==8414
    after,removed=[],[]
    for r in before:
        i=row(r)
        assert 1<=i<=len(source)
        family,x,y,dx,dy=nums(r,"family x y dx dy")
        f,X,Y,D,E=nums(source[i-1],"family x y dx dy")
        assert family==f
        assert (D or E) and (dx or dy)
        step,off=(dx//D,(x-X)//D) if D else (dy//E,(y-Y)//E)
        assert step>=1 and off>=0
        assert (x,y,dx,dy)==(X+off*D,Y+off*E,step*D,step*E)
        # q=(4L-1,-4(L+H)-24). Test both the origin and the direction.
        # A whole progression passes only if the step preserves both residues
        # and neither parameter can ever fall below its lower bound.
        if ((x+1)%16==0 and (-x-y-25)%8==4 and x>=175 and -x-y-25>=148
                and dx>=0 and -dx-dy>=0 and dx%16==0 and (-dx-dy)%8==0):
            L,H,dL,dH=(x+1)//4,(-x-y-25)//4,dx//4,(-dx-dy)//4
            assert family==124 and (dL,dH) in [(4,0),(0,4)]
            assert (4*L-1,-4*(L+H)-24,4*dL,-4*(dL+dH))==(x,y,dx,dy)
            removed.append(dict(r,L=L,H=H,dL=dL,dH=dH))
        else: after.append(r)
    new=Counter(map(row,after))
    affected=Counter(map(row,removed))
    assert old==new+affected
    assert (len(removed),len(affected),len(after),len(new))==(95,70,46510,8408)
    assert Counter((r['dL'],r['dH']) for r in removed)=={(4,0):45,(0,4):50}
    closed=sorted(set(old)-set(new))
    assert closed==[6809,6813,6817,6821,6825,6829]
    for i,r in enumerate(status,1):
        assert row(r)==i
        assert nums(r,"x y dx dy open_mask")==nums(source[i-1],"x y dx dy open_mask")
        assert int(r["unbounded_subprogressions"])==old[i]
        assert (r["status"]=="unbounded")==bool(old[i])
        if i in affected:
            r["unbounded_subprogressions"]=new[i]
            if not new[i]: r["status"]="closed_by_thresholds"
    for r in removed: r["row_closed"]=int(row(r) in closed)
    rem=[r for r in after if r["family"]=="124"]
    assert (len(rem),len(set(map(row,rem))))==(621,180)
    print("PASS 95 tails removed on 70 rows, 6 rows closed",*closed)
    print("PASS 46,510 tails on 8,408 rows remain, 621 on 180 rows in family 124")
    return {name+".csv":encode(data) for name,data in [
        ("removed",removed),("status-new",status),("tails-new",after)]}

if __name__=="__main__":
    for name,data in apply().items():assert (base/name).read_bytes()==data,name
