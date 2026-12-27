"""Exact finite tests for the two-arm reduction. Run with ray_check.py in this folder."""
from ray_check import (Counter, OFFSETS, LIMIT, add, ensure, main as check_one,
                       permanent, read_blocks, standard)

def u(p): return -p[0]-p[1]
def z(p): return -p[0]+p[1]
def radius(p): return max(abs(p[0]),abs(p[1]))
def turn(p): return (p[1], -p[0])
def shift(points, v, k=1): return [add(p,v,k) for p in points]
def gap(p, q): return min(abs(u(p)-u(q)), abs(z(p)-z(q)))

def ordinary(h, v):
    odd = {q for q,c in Counter(h).items() if c%2}
    b0 = set()
    for k in range(1,20):
        b0 ^= {p for p in shift(odd,v,-k) if u(p) >= LIMIT}
    for j, t in OFFSETS.items():
        defect = h[j]
        b = b0 | {defect}
        read, p, d = read_blocks(b,(0,0),3,t)
        tail, w = permanent(b,p,d)
        ensure(max(gap(p,defect) for p in read[j:]) <= 60)
        s = u if u(w) == 0 else z
        ensure(s(w) == 0 and max(abs(s(p)-s(defect)) for p in tail) <= 60)
    print("All ordinary scattering reads after contact have gap at most 60.")

def earlier(h,a,v,k,s,history):
    ensure(s(v) == 4)
    ensure(max(map(s,history)) - s(a) - 4*k < LIMIT and k >= 19)
    ensure(all(radius(add(add(a,p),v,i)) <= 87 for p in h for i in range(k)))

def arm(word, a, h, v, center, tail, tail_drift, s, cut, k, ell, defect):
    # F starts at the low end, R traverses from the high end back to the low.
    F = word[:104]
    ensure(F == shift(h,a))
    ensure(word[:104*k] == [p for i in range(k) for p in shift(F,v,i)])
    end = 51168 + 104*k
    E = word[104*k:end]
    R = word[end+(ell-1)*104:end+ell*104]
    Z = word[end+ell*104:]
    ensure(len(R) == 104 and len(Z) > 0)
    ensure(word[end:end+ell*104] ==
           [p for i in reversed(range(ell)) for p in shift(R,v,i)])
    # The last move in each repeated block matches the next block start.
    ensure(k >= 2 and ell >= 2)
    ensure(E[0] == add(F[0],v,k) and Z[0] == add(R[0],v,-1))
    entry = (-1,0) if s == u else (0,1)
    ensure(add(F[-1], entry) == add(F[0],v))
    ensure(E[-1] == add(R[-1],v,ell))
    ensure(E[72] == defect and defect not in E[:72])
    ensure(s(v) == 4 and s(tail_drift) <= 0)
    low = max(map(s,center + tail + Z + F + R))
    high = min(map(s,E + shift(F,v,k) + shift(R,v,ell) + [defect]))
    ensure(low < cut and cut + 4 <= high)
    # Each possible copy of a corridor block is diagonally close to its mark.
    lateral = z if s == u else u
    ensure(lateral(v) == 0)
    ensure(max(abs(lateral(p)-lateral(defect)) for p in F+R) <= 71)
    ensure(max(gap(p,defect) for p in E) <= 71)
    ensure(max(map(radius,Z)) <= 87)
    print("Arm", s.__name__, "low", low, "cut", cut, "high", high,
          "lateral",max(abs(lateral(p)-lateral(defect)) for p in F+R))

def main():
    check_one()
    h,v = standard()
    g = [turn(p) for p in h]
    w = turn(v)
    ordinary(h,v)
    A,B,C = (-15,10), (-21,35), (46,-58)
    m,n = 35,24
    p1 = add(add(A,h[72]),v,m)
    p2 = add(add(B,g[72]),w,n)
    ensure(p1 == (-17-2*m,2-2*m) and p2 == (-29-2*n,37+2*n))
    b = {p1}
    start,pos,d = read_blocks(b,(0,0),0,9977)
    ensure(pos == A and d == 3 and max(map(radius,start)) <= 87)
    earlier(h,A,v,m,u,start)
    first,pos,d = read_blocks(b,pos,d,59409+208*m)
    ensure(pos == B and d == 0)
    tail1,v1 = permanent(b,pos,d)
    ensure(v1 == w and tail1 == shift(g,B))
    ensure(u(w) == 0 and z(v) == 0)
    arm(first,A,h,v,start,tail1,v1,u,94,m,m-2,p1)
    earlier(g,B,w,n,z,start+first+[p1])
    ensure(p2 not in b and p2 not in start and p2 not in first)
    b.add(p2)
    second,pos,d = read_blocks(b,pos,d,74890+208*n)
    ensure(pos == C and d == 2)
    tail,v2 = permanent(b,pos,d)
    ensure(v2 == (2,-2) and tail == shift([turn(turn(turn(p))) for p in h],C))
    ensure(u(v2) == 0 and max(abs(u(p)-u(p2)) for p in tail) <= 71)
    arm(first,A,h,v,start+second+[p2],tail,v2,u,94,m,m-2,p1)
    arm(second,B,g,w,start+first+[p1],tail,v2,z,83,n,n+3,p2)
    print("PASS. R=87 and diagonal gap=71.")

if __name__ == "__main__":
    main()
