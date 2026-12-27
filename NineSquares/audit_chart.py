#!/usr/bin/env python3
"""Independent symbolic certificate of the infinite read sets for seven Langton ants.
Python 3.9+, standard library only. No code imported from the package under test.
Run with an input directory containing NAME.dat and NAME.in for each selected name.
"""
import argparse
from collections import defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

NAMES = ("9","9b","9c","9d","9e","9f","9g")
M, G = 20, 28
Z, NORTH = (0,0), (0,1)
COMPASS = (NORTH, (1,0), (0,-1), (-1,0))

def add(p, q):
    return p[0]+q[0], p[1]+q[1]

def neg(p):
    return -p[0], -p[1]

def radius(p):
    return max(abs(p[0]), abs(p[1]))

def turn(d, black):
    return (-d[1],d[0]) if black else (d[1],-d[0])

def simulate(seed):
    # Only a source of proposed polynomial data. The symbolic checks below
    # do not require any assumption about the adequacy of this time horizon.
    reads = defaultdict(list)
    board = set(seed)
    p, d = Z, NORTH
    for t in range(200000):
        if radius(p) <= M+G+22:
            reads[p].append((t,d))
        d = turn(d, p in board)
        board.symmetric_difference_update([p])
        p = add(p,d)
    return reads

def decompose(p):
    # For all sites p = base + i*dm + j*dg. Assign the axes to the
    # negative sign and diagonal ties to horizontal dominance.
    x,y = p
    m = min(abs(x),abs(y))
    g = radius(p)-m
    sx,sy = (1 if x>0 else -1), (1 if y>0 else -1)
    dm = (4*sx,4*sy) if m >= M else Z
    dg = ((4*sx,0) if abs(x)>=abs(y) else (0,4*sy)) if g>=G else Z
    i,j = max(0,(m-M)//4), max(0,(g-G)//4)
    base = x-i*dm[0]-j*dg[0], y-i*dm[1]-j*dg[1]
    return base, i, j, dm, dg

def anchors():
    for p in product(range(-M-G-6,M+G+7),repeat=2):
        b,i,j,dm,dg = decompose(p)
        if p==b:
            yield p,dm,dg

def at(p,dm,dg,i,j):
    return (p[0]+dm[0]*i+dg[0]*j,p[1]+dm[1]*i+dg[1]*j)

def restrict(poly,i,j,u,v):
    # Substitute (i+u*X,j+v*Y), where u,v are zero or one.
    # Coefficients in the ordinary monomial basis of twice the time.
    c,x,y,xx,xy,yy = poly
    return (c+x*i+y*j+xx*i*i+xy*i*j+yy*j*j,
            u*(x+2*xx*i+xy*j),v*(y+xy*i+2*yy*j),
            u*xx,u*v*xy,v*yy)

def fit(grid):
    # Recover a proposal from a rectangular grid, with repeated values
    # when a coordinate is fixed. Check every coefficient exactly.
    t = grid[0,0][0]
    x1 = grid[1,0][0]-t
    y1 = grid[0,1][0]-t
    xx = grid[2,0][0]-t-2*x1
    yy = grid[0,2][0]-t-2*y1
    xy = 2*(grid[1,1][0]-t-x1-y1)
    poly = (2*t,2*x1-xx,2*y1-yy,xx,xy,yy)
    assert poly[0]%2 == (poly[1]+xx)%2 == (poly[2]+yy)%2 == xy%2 == 0
    for (i,j),(time,d) in grid.items():
        assert d == grid[0,0][1]
        assert restrict(poly,i,j,0,0)[0] == 2*time
    return poly

def propose(seed,reads):
    assert all(radius(p)<min(M,G) for p in seed)
    chart = {}
    starts = []
    for p,dm,dg in anchors():
        times = {}
        for i,j in product(range(3),repeat=2):
            q = at(p,dm,dg,i,j)
            assert decompose(q) == (p,i if dm!=Z else 0,j if dg!=Z else 0,dm,dg)
            times[i,j] = reads.get(q,())
        assert len(set(map(len,times.values()))) == 1
        events = []
        last = (0,0,0,0,0,0)
        for k,(_,heading) in enumerate(times[0,0]):
            poly = fit({index: L[k] for index,L in times.items()})
            if poly[0]==0:
                assert dm==dg==Z and k==0
                starts.append((p,heading))
            else:
                assert poly[0] >= last[0]+2
            assert all(a>=b for a,b in zip(poly[1:],last[1:])), (p,k,last,poly)
            # The first color is forced from the seed, then alternates.
            black = (p in seed) ^ bool(k%2)
            events.append((poly,heading,turn(heading,black)))
            last = poly
        chart[p] = events
    assert starts == [(Z,NORTH)]
    assert all(chart[p] for p in seed)
    return chart

def link(chart,q,step,u,v,dm,dg,source_time,source_heading,forward):
    # Destination arithmetic is a coefficient identity in Cartesian space.
    # Positive free indices use the same increment vector in both classes.
    r,i,j,dm2,dg2 = decompose(add(q,step))
    assert at(r,dm2,dg2,i,j) == add(q,step)
    assert not u or dm2 == dm
    assert not v or dg2 == dg
    target = source_time[0]+(2 if forward else -2)
    for poly,incoming,outgoing in chart[r]:
        if (incoming if forward else outgoing) == source_heading:
            dest = restrict(poly,i,j,u,v)
            if dest[0] == target and dest[1:]==source_time[1:]:
                return
    raise AssertionError(("no directed edge",q,step,u,v,r,source_time,forward))

def certify(chart):
    links = 0
    for p,dm,dg in anchors():
        # Each variable is partitioned into zero and 1+N. In the latter
        # subcase its adjacent point has room for the same translation.
        for u in range(1+int(dm!=Z)):
            for v in range(1+int(dg!=Z)):
                q = at(p,dm,dg,u,v)
                for poly,d,e in chart[p]:
                    time = restrict(poly,u,v,u,v)
                    link(chart,q,e,u,v,dm,dg,time,e,True)
                    links += 1
                    if time[0]:
                        link(chart,q,neg(d),u,v,dm,dg,time,d,False)
                        links += 1
    return links

def compare_gaps(chart,dat):
    singles,rays = set(),set()
    for p,dm,dg in anchors():
        if chart[p]:
            continue
        assert dg == Z
        if dm==Z:
            singles.add(p)
        else:
            # Rewrite our earlier rays in the output convention m >= 40.
            while min(map(abs,p)) < 40:
                assert p not in singles
                singles.add(p)
                p = add(p,dm)
            assert p+dm not in rays
            rays.add(p+dm)
    _,n,r = dat[0].split()
    n,r = int(n),int(r)
    assert len(dat)==2+n+r
    assert n==len(singles) and r==len(rays)
    assert singles==set(tuple(map(int,line.split())) for line in dat[2:2+n])
    assert rays==set(tuple(map(int,line.split())) for line in dat[2+n:])
    width = max(abs(abs(x)-abs(y)) for x,y in singles | {a[:2] for a in rays})
    return n,r,width

def line_corrections():
    # Relative to a given axis, test the correction law for all local moves.
    corr = ((-1,0,1,2),(0,-1,2,1))
    def correction(axis,line,z,d):
        if line==z:
            return corr[axis][COMPASS.index(d)]
        return 2 if line<z else 0
    for d,b,axis,line in product(COMPASS,(True,False),(0,1),range(-2,3)):
        e = turn(d,b)
        sign = 1 if d[1] else -1
        delta = sign*(1-2*int(b)) if line==0 else 0
        assert (delta+correction(axis,line,e[axis],e)-correction(axis,line,0,d))%4==0

def timing(name,seed,chart,infile):
    # Separately execute the prefix with a compass index. Compare the
    # actual states and visits with the already certified infinite chart.
    pos = Z
    h = 0
    B = set(seed)
    prefix = []
    pops = []
    boards = {}
    occur = defaultdict(int)
    for t in range(9001):
        if t in (28,92,400):
            boards[t] = (pos,h,set(B))
        pops.append(len(B))
        prefix.append(pos)
        if t<9000:
            assert (pos[0]+pos[1]+h)%2 == 0
            if radius(pos)<=14:
                time,inc,out = chart[pos][occur[pos]]
                assert time[0]==2*t and inc==COMPASS[h]
                occur[pos]+=1
            h = (h+(-1 if pos in B else 1))%4
            B.symmetric_difference_update([pos])
            pos = add(pos,COMPASS[h])
    last_near = max(L[-1][0][0]//2 for p,L in chart.items() if L and radius(p)<=14)
    assert last_near<=8993 and min(pops)>=9
    assert all(radius(p)<min(M,G) for p in prefix[:807])
    def last(p):
        return chart[p][-1][0][0]//2
    def finished(j):
        return {p for p in prefix[:j] if last(p)<j}
    def return_witness(j):
        # Latest first return of a site in the prefix still needed at j.
        times = {p:min(t[0]//2 for t,_,_ in chart[p] if t[0]>=2*j)
                 for p in set(prefix[:j])-finished(j)}
        assert all(t<9000 and prefix[t]==p for p,t in times.items())
        return max(times.values())
    first = sorted((last(p),p) for p in set(prefix[:807]) if last(p)<807)
    A = name in NAMES[:3]
    assert first[0][0]==(144 if A else 27)
    assert all(radius(p)<=9 for p in finished(806 if A else 732))
    small = 7 if A else 6 if name in ("9d","9f") else 8
    assert all(radius(p)<=small for p in finished(400 if A else 499))
    assert max(map(radius,prefix[:401]))<14
    assert len(finished(400))==13
    if not A:
        assert first[:4]==[(27,(-2,-1)),(92,(-2,0)),(138,(3,-1)),(148,(2,0))]
        assert first[13][0]==499 and finished(499)==finished(400)
        assert min(pops[28:149])>=18 and min(pops[400:500])>8+13
        s = (-2,-1)
        assert all(finished(j)==(set() if j<=27 else {s}) for j in range(93))
        assert finished(93)=={s,(-2,0)}
        assert boards[28][0:2] == ((-2,-2),2) and s in boards[28][2]
        assert max(map(radius,boards[28][2]))<=14
        # Undo all 64 moves from state 92 with the single optional deletion.
        p,h,B = boards[92]
        B = B-{s}
        for t in range(91,27,-1):
            assert len(B)>8
            p = add(p,neg(COMPASS[h]))
            assert p == prefix[t] and p!=s
            B.symmetric_difference_update([p])
            h = (h+(1 if p in B else -1))%4
        assert (p,h,B) == (boards[28][0],boards[28][1],boards[28][2]-{s})
        assert len(B)==18
        print("   state 28",p,"heading",COMPASS[h],"marks before/after deletion",pops[28],len(B),
              "minimum unmodified population 28..92",min(pops[28:93]))
    # Reconstruct the optional-prefix record and forced marks at time 400.
    pos,h,B = boards[400]
    reverse = add(pos,neg(COMPASS[h]))
    candidates = finished(400)
    known = B-candidates
    numbers = [tuple(map(int,line.split())) for line in infile.read_text().splitlines()]
    assert numbers[0]==reverse+((h+2)%4,len(known),len(candidates),0,0,400)
    assert len(numbers)==1+len(known)+len(candidates)
    assert set(numbers[1:1+len(known)])==known
    assert set(numbers[1+len(known):])==candidates
    print("   first final reads",first[:4],"last inside radius 14",last_near)
    indices = (144,400,806) if A else (27,92,148,400,499,732)
    print("   latest required first returns",[(j,return_witness(j)) for j in indices])
    print("   at 400",len(known),"forced black,",len(candidates),"optional,",len(B),"reference black")

def one(folder,name):
    dat = (folder/(name+".dat")).read_text().splitlines()
    assert dat[0].split()[0]==name
    a = list(map(int,dat[1].split()))
    seed = set(zip(a[::2],a[1::2]))
    assert len(a)==18 and len(seed)==9
    if name in ("9f","9g"):
        assert seed=={(-11,-3),(-8,-2),(-2,-4 if name=="9f" else -6),(-2,-2),
                      (-1,1),(-1,3),(5,-8),(6,0),(9,2)}
    chart = propose(seed,simulate(seed))
    links = certify(chart)
    n,r,w = compare_gaps(chart,dat)
    assert w<=(19 if name in NAMES[:3] else 13)
    print(name,"classes",len(chart),"event polynomials",sum(map(len,chart.values())),
          "directed links",links,"singleton gaps",n,"rays",r,"max width",w)
    timing(name,seed,chart,folder/(name+".in"))

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("names",nargs="*")
    args = parser.parse_args()
    line_corrections()
    print("m threshold",M,"g threshold",G,"stride 4")
    for name in args.names or NAMES:
        assert name in NAMES
        one(args.folder,name)
    print("PASS")
