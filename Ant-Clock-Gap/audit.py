"""Reconstruct the arithmetic inputs from the published classification CSVs.

Default mode checks all derived files. Use --generate to write Tables.lean
and bounds.csv in a working copy. No third-party Python packages.
"""
from collections import defaultdict
from csv import reader
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are enabled.")
here = Path(__file__).resolve().parent
source = here / "Ant-Classification"
assert sys.argv[1:] in ([], ["--generate"])


def derived(name, contents):
    path = here / name
    if sys.argv[1:]:
        path.write_text(contents, encoding="utf8")
    assert path.read_text(encoding="utf8") == contents, name


def rows(name):
    with (source / name).open(encoding="utf8") as f:
        table = reader(f)
        next(table)
        yield from table


def contact(l, h):
    n = l + h
    return 256*n*n + 3064*n + 32*l + 8729


def normalize(l, h, delay, x, y, u, v, word):
    # Incoming heading at offset j is the displacement from j-1 to j.
    assert len(word) == 104 and abs(u) == abs(v) == 2
    rotations = [word[j:] + word[:j] for j in range(104)]
    assert len(set(rotations)) == 104
    first = min(rotations)
    assert words.setdefault((u, v), first) == first
    i = rotations.index(first)
    moves = word[1:i+1]
    x += moves.count("E") - moves.count("W")
    y += moves.count("N") - moves.count("S")
    p = x % 2
    q = (x-p)//u
    return (l, h, u, v, p, y-v*q, contact(l, h) + delay + i-104*q)


def lean_point(p):
    return "⟨" + ",".join(map(str, p)) + "⟩"


def rectangle(l, h):
    return l <= 146 and h <= 161


def prog(r):
    p, dl, dh, db, a, t, x, s = r
    return "⟨" + lean_point(p) + "," + ",".join(map(str, r[1:])) + "⟩"


def at(r, k):
    (l, h, u, v, p, b, g), dl, dh, db, a, t, x, s = r
    return (l+k*dl, h+k*dh, u, v, p, b+db*k, g+t*k+a*k*k)


def compatible(r, w):
    if r[0][2:5] != w[0][2:5]:
        return False
    delta = r[0][5] - w[0][5]
    a, b = r[3], w[3]
    m = gcd(a, b)
    if (delta % m if m else delta):
        return False
    return not (a >= 0 >= b and delta > 0 or b >= 0 >= a and delta < 0)


def c(r):
    return 36864*r[0][-1] - r[6]**2


words, witness = {}, {}
for l, h, t, x, y, u, v, word in rows("witnesses.csv"):
    witness[int(l), int(h)] = (*map(int, (t, x, y, u, v)), word)
assert len(witness) == 989
box = [normalize(l, h, *witness[l, h]) for l in range(2,147,4)
       for h in range(1,162,2) if l < 30 or h < 29]
assert len(box) == 987
rays = []
for row in rows("progressions.csv"):
    l, h, dl, dh, dt, dx, dy = map(int, row)
    delay, x, y, u, v, word = witness[l,h]
    step = 4//gcd(4,dl)
    j = 0
    while rectangle(l+j*dl, h+j*dh) or (l+j*dl)%4 != 2:
        j += 1
    assert dx*step % 2 == 0

    def lifted(k):
        i = j + step*k
        return normalize(l+dl*i, h+dh*i, delay+dt*i, x+dx*i, y+dy*i, u, v, word)

    z = lifted(0)
    # The word is fixed. The parity is fixed by even dx*step.
    # Hence the anchor and the term G-contact are affine in k.
    db = (dy - v*(dx//u))*step
    assert dx % u == 0
    d = step*(dl+dh)
    a = 256*d*d
    t = (512*(z[0]+z[1])+3064)*d + step*(32*dl+dt-104*(dx//u))
    S = 192*16*d
    X, rem = divmod(36864*t, 2*S)
    assert rem == 0 and S > 0 and X > 0
    ray = z, dl*step, dh*step, db, a, t, X, S
    assert all(at(ray,k) == lifted(k) for k in range(17))
    rays.append(ray)
assert len(rays) == 32 and len(words) == 4

# Compare the independent CSV reconstruction with the original classifier.
html = (source / "calculator.html").read_text(encoding="utf8")
data = json.loads(html.split("const f=makeClassifier(")[1].split("\n// END")[0][:-1])


def original(a, k=0):
    l,h,t,u,v,p,b,f,dl,dh,dt,db,df = (a+[0]*5)[:13]
    l += dl*k
    h += dh*k
    return l,h,u,v,p,b+db*k,contact(l,h)+t+f+(dt+df)*k


assert sorted(map(original, data["P"])) == sorted(box)
assert len(data["R"]) == 32
for r, rec in zip(rays, data["R"]):
    # Three evaluations suffice for polynomials of degree at most two.
    assert all(at(r,k) == original(rec,k) for k in (0,1,2))

# Test a finite set of 1,499 records. The remainder is covered analytically.
assert max(p[-1] for p in box) == 10826561
assert min(at(r,16)[-1] for r in rays) == 10830021
assert min(r[4]+r[5] for r in rays) == 178780
pts = box + [at(r,k) for r in rays for k in range(16)]
assert len(pts) == len({z[:2] for z in pts}) == 1499
groups = defaultdict(list)
for z in pts:
    groups[z[2:6]].append(z)
gaps = sorted((abs(p[-1]-q[-1]), p[:2], q[:2]) for group in groups.values()
              for p,q in combinations(group,2))
assert len(gaps) == 34684
assert gaps[0] == (284, (82,15), (82,17)) and gaps[1][0] == 684
print("PASS  1,499 records and 34,684 equal-key pairs. Smallest two gaps", gaps[:2])
print("PASS  Every tail from index 16 exceeds every box clock by at least 3,460.")

lines = ["i,j,L1,H1,L2,H2,m,residue,lower_i_minus_j,lower_j_minus_i"]
low = []
for (i,r),(j,w) in combinations(enumerate(rays,1),2):
    if not compatible(r,w):
        continue
    m = gcd(r[7],w[7])
    d = (r[6]-w[6]) % m
    assert 0 < d < m
    total = r[6]+w[6]
    left = Fraction(d*total+c(r)-c(w), 36864)
    right = Fraction((m-d)*total+c(w)-c(r), 36864)
    low.append(min(left,right))
    lines.append(",".join(map(str, (i,j,*r[0][:2],*w[0][:2],m,d,left,right))))
assert len(low) == 15 and min(low) == Fraction(65923,3)
print("PASS  15 candidate tail pairs. Global directional lower bound", min(low))
derived("bounds.csv", "\n".join(lines)+"\n")

head = """-- Generated by audit.py from the two published CSV files.
-- Point fields: L, H, u, v, p, b, G. Ray fields: first point, dL, dH, db, a, t, x, s.
import Exterior
namespace Gap
"""
chunks = []
for j in range(0, len(box), 32):
    label = "chunk" + str(j//32)
    chunks.append(label)
    head += "\ndef " + label + " : List Point := [\n  " + ",\n  ".join(
        lean_point(p) for p in box[j:j+32]) + "]\n"
head += "\ndef box : List Point := [" + ", ".join(chunks) + "].flatten\n"
head += "\ndef tails : List Ray := [\n  " + ",\n  ".join(map(prog, rays)) + "]\n"
derived("Tables.lean", head+"\nend Gap\n")
print("PASS  Reconstructed the Lean tables and checked the classifier coefficients.")

# Link to the exterior certificate increments at the earlier commit.
def archived(name):
    with (here/name).open(encoding="utf8") as f:
        table = reader(f)
        next(table)
        return [tuple(map(int, row)) for row in table]


old = archived("Exterior.csv")
assert len(old) == 32
for raw, z in zip(rows("progressions.csv"), old):
    l,h,dl,dh,t,dt,u,v,x,y,d,sx,sy,*_ = z
    assert (l,h,dl,dh,dt,sx,sy) == tuple(map(int, raw))
    assert witness[l,h][:5] == (t,x,y,u,v)
    assert witness[l,h][5][0] == "NESW"[d]

# Cross-check the mixed-pair reduction against the reconstructed keys.
def interior_clock(l,n):
    return contact(l,n-l) + 3602*l + 3774*(n-l) + 149006 - 650


def mixed_row(q):
    b = q[5]
    if q[2:5] == (-2,-2,0) and b <= -267 and (b+267)%8 == 0:
        return (-31-b)//4
    return None


def expected(z):
    l,h = z[:2]
    if h == 27 and l >= 34:
        return l+h, 534*l-140*30-26096
    if h == 21 and l >= 58:
        return l+h, 6*l-140*30-194968
    return extra.get((l,h))


extra = {}
for l,h,n,c0,T,i,j,x,y,d in archived("Other.csv"):
    assert c0 == contact(l,h)
    extra[l,h] = (n, interior_clock(30,n)+650+i-(c0+T+j))
assert extra == {(22,37):(85,679000),(38,21):(59,-232236),(38,23):(61,-35260),
                 (50,21):(71,-223632),(54,21):(75,-197948)}


def check_mixed(z):
    n = mixed_row(z)
    if n is None:
        assert expected(z) is None
    else:
        # All other interior L on row n subtract 560 per index.
        assert expected(z) == (n, interior_clock(30,n)-z[-1])


for z in box:
    check_mixed(z)
matches = []
for r in rays:
    z = r[0]
    if z[2:5] != (-2,-2,0):
        assert expected(z) is None
        continue
    assert r[3] % 8 == 0
    if mixed_row(z) is None:
        assert expected(z) is None
        assert (z[5]+267)%8 != 0 or (z[5] > -267 and r[3] >= 0)
        continue
    matches.append(z[:2])
    assert r[1:4] == (4,0,-16)
    for k in range(3):
        check_mixed(at(r,k))   # keys affine, anchor clocks quadratic
assert sorted(matches) == [(150,21),(150,27)]
print("PASS  32 archived progressions, two mixed lines and five exceptional boards.")
for l,b,delta in [(30,33194,-4),(38,33382,4)]:
    n = b+21
    a = interior_clock(l,n)+650-667
    c = contact(b,21)+3736*b+423228-667
    assert a-c == delta
    print("Gap",delta,"at",(l,n-l),(b,21),"clocks",a,c,"pose",(-13,-4*n-31,"S"))
