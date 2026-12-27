"""Cross-check the original JS partition and challenge the independent prover.
Run beside audit_chart.py with the supplied inputs/ directory. Standard library.
"""
from itertools import product
from pathlib import Path
import audit_chart as a

def cls(p,B):
    # Cartesian interpretation of the JS chart classes at threshold B.
    x,y = p
    m = min(abs(x),abs(y))
    g = abs(abs(x)-abs(y))
    sx,sy = 1 if x>=0 else -1,1 if y>=0 else -1
    dm = (4*sx,4*sy) if m>=B else a.Z
    dg = ((4*sx,0) if abs(x)>abs(y) else (0,4*sy)) if g>=B else a.Z
    u,v = max(0,(m-B)//4),max(0,(g-B)//4)
    return a.at(p,dm,dg,-u,-v),u,v,dm,dg

def original_partition():
    # Translate the JS enumeration literally, including the axis/tie filters.
    W = 1024
    origin = 512*(1+W)
    bases = set()
    for X,Y in product((1,-1),(W,-W)):
        for V,m,g in product((X,Y),range(44),range(44)):
            if not g and V==X:
                continue
            if not m and ((V==X and Y<0) or (V==Y and X<0) or (not g and Y<0)):
                continue
            z = origin+m*(X+Y)+g*V
            p = (z%W-512,z//W-512)
            assert p not in bases
            bases.add(p)
            b,u,v,dm,dg = cls(p,40)
            assert p==b and u==v==0
            assert dm[0]+W*dm[1]==(0 if m<40 else 4*(X+Y))
            assert dg[0]+W*dg[1]==(0 if g<40 else 4*V)
    # Every representative has radius <=86. The Cartesian enumeration
    # tests completeness independently of the JS sign and tie convention.
    assert bases=={p for p in product(range(-86,87),repeat=2) if cls(p,40)[0]==p}
    print("JS refined representatives",len(bases))
    max_index = max_radius = count = 0
    for p in bases:
        _,_,_,dm,dg = cls(p,40)
        for h in (a.Z,)+a.COMPASS:
            q = a.add(p,h)
            b,u,v,dm2,dg2 = cls(q,36)
            assert a.at(b,dm2,dg2,u,v)==q
            assert dm==a.Z or dm==dm2
            assert dg==a.Z or dg==dg2
            # Thus the map of any translated p+h into its 36-class is
            # affine. Also determine the finite arithmetic bounds at probes.
            for i,j in ((0,0),(0,1),(1,0),(2,0),(1,1),(0,2)):
                dest = a.at(q,dm,dg,i,j)
                k,l = u+i*int(dm!=a.Z),v+j*int(dg!=a.Z)
                assert cls(dest,36)==(b,k,l,dm2,dg2)
                max_index = max(max_index,k,l)
                max_radius = max(max_radius,a.radius(dest))
            count+=1
    assert max_index<=4 and max_radius<=95
    print("affine maps incl. identity",count,"largest sample index",max_index,
          "largest destination radius",max_radius)

def reject(label,func):
    try:
        func()
    except AssertionError:
        print("rejected",label)
        return
    raise AssertionError(("unexpectedly accepted",label))

def mutations():
    data = Path(__file__).parent / "inputs" / "9f.dat"
    dat = data.read_text().splitlines()
    s = list(map(int,dat[1].split()))
    seed = set(zip(s[::2],s[1::2]))
    reads = a.simulate(seed)
    chart = a.propose(seed,reads)
    a.certify(chart)
    a.compare_gaps(chart,dat)
    # A truncated finite proposal cannot establish an infinite read set.
    truncated = {p:[v for v in L if v[0]<10000] for p,L in reads.items()}
    reject("truncated sample at 10000",lambda:a.certify(a.propose(seed,truncated)))
    # Add 2*X*Y to the doubled time of the last event in a two-variable
    # class. It agrees at the base, on both axes, and at every fixed site.
    p = next(q for q,dm,dg in a.anchors() if dm!=a.Z and dg!=a.Z and chart[q])
    t,d,e = chart[p][-1]
    altered = t[:4]+(t[4]+2,t[5])
    fake = chart.copy()
    fake[p] = chart[p][:-1]+[(altered,d,e)]
    reject("mixed coefficient",lambda:a.certify(fake))
    fake[a.Z] = chart[a.Z][:-1]
    fake[p] = chart[p]
    reject("lost last read at origin",lambda:a.certify(fake))
    edited = dat.copy()
    edited[2] = "0 0"
    reject("substituted singleton",lambda:a.compare_gaps(chart,edited))
    x,y,dx,dy = map(int,dat[-1].split())
    edited = dat.copy()
    edited[-1] = f"{x+dx} {y+dy} {dx} {dy}"
    reject("ray starts one step late",lambda:a.compare_gaps(chart,edited))
    edited[-1] = f"{x} {y} {dx} {-dy}"
    reject("wrong ray direction",lambda:a.compare_gaps(chart,edited))

def witness_table():
    # A short independent finite check of the reduction to one special site.
    # The infinite proof certifies the absence of a later visit to that site.
    rows = ["x\ty\tfirst_read\tlast_before_92\tnext_9f\tnext_9g"]
    traces = []
    for name in ("9f","9g"):
        dat = (Path(__file__).parent / "inputs" / (name+".dat")).read_text().splitlines()
        s = list(map(int,dat[1].split()))
        B = set(zip(s[::2],s[1::2]))
        p,d = a.Z,a.NORTH
        trace = []
        for _ in range(2128):
            trace.append(p)
            d = a.turn(d,p in B)
            B.symmetric_difference_update([p])
            p = a.add(p,d)
        traces.append(trace)
    assert traces[0][:92]==traces[1][:92]
    prefix = traces[0][:92]
    assert len(set(prefix))==40
    for p in dict.fromkeys(prefix):
        times = [i for i,q in enumerate(prefix) if p==q]
        if p==(-2,-1):
            assert times==[27] and all(p not in tr[92:] for tr in traces)
            future = ["none","none"]
        else:
            future = [tr.index(p,92) for tr in traces]
        rows.append("\t".join(map(str,[*p,times[0],times[-1],*future])))
    return "\n".join(rows)+"\n"

if __name__=="__main__":
    original_partition()
    mutations()
    assert witness_table()==Path(__file__).with_name("witnesses.tsv").read_text()
    print("verified the 40-site index-92 witness table")
    print("PASS")
