"""Finite checker for the last-mark reduction. Requires only Python 3.9+."""
from collections import Counter

def ensure(b):
    if not b:
        raise ArithmeticError("A finite certificate test failed")

def add(p, v, k=1):
    return (p[0]+k*v[0], p[1]+k*v[1])

def read_blocks(black, pos, direction, n):
    reads = []
    for _ in range(n):
        reads.append(pos)
        direction = (direction + (-1 if pos in black else 1)) % 4
        black.symmetric_difference_update([pos])
        pos = add(pos, ((0,1), (1,0), (0,-1), (-1,0))[direction])
    return reads, pos, direction

def score(p):
    return -p[0]-p[1]

def ray_hits(q, p, v):
    """q is p+k*v for some integer k >= 0. v[0] is nonzero."""
    k, r = divmod(q[0]-p[0], v[0])
    return r == 0 and k >= 0 and add(p, v, k) == q

def permanent(black, pos, direction):
    after = black.copy()
    h, end, d1 = read_blocks(after, pos, direction, 104)
    v = add(end, pos, -1)
    ensure(d1 == direction and abs(v[0]) == abs(v[1]) == 2)
    differences = black ^ {add(q, v, -1) for q in after}
    ensure(not any(ray_hits(q,p,v) for q in differences for p in set(h)))
    return h, v

def standard():
    b = set()
    _, pos, direction = read_blocks(b, (0,0), 0, 9977)
    ensure(pos == (-15,10) and direction == 3)
    h, v = permanent(b, pos, direction)
    ensure(v == (-2,-2))
    h = [add(q, pos, -1) for q in h]
    ensure(min(map(score,h)) == 0 and max(map(score,h)) == 10)
    return h, v

# These integers are witness offsets. No assumption that the transient
# length is minimal, and no recognition of empirical periodicity.
OFFSETS = {13:208, 14:416, 15:3848, 27:520, 28:6448, 29:12688, 32:8424,
           38:5928, 45:2080, 46:728, 47:832, 55:6552, 56:7592, 57:728,
           60:2496, 61:32656, 62:7488, 70:8528, 71:15808, 75:3744, 89:312}
LIMIT = -68
def main():
    h, v = standard()
    front = {j for j,p in enumerate(h) if p not in h[:j]
             and not any(ray_hits(q, add(p,v), v) for q in h)}
    ensure(front == set(OFFSETS) | {72})
    ensure(h[72] == (-2,-8))
    wake = {q for q,c in Counter(h).items() if c%2}
    ensure(max(map(score,wake)) - 20*score(v) < LIMIT)
    start = set()
    for k in range(1,20):
        start ^= {add(q,v,-k) for q in wake if score(add(q,v,-k)) >= LIMIT}
    print("phase,offset,dx,dy,minimum_score")
    for j,n in OFFSETS.items():
        ensure(h[j] not in start)
        b = start | {h[j]}
        prefix, p, d = read_blocks(b, (0,0), 3, n)
        tail, drift = permanent(b, p, d)
        low = min(map(score, prefix + tail))
        ensure(prefix[:j+1] == h[:j+1])
        ensure(low >= LIMIT and score(drift) >= 0)
        print(j,n,*drift,low,sep=",")
    print("PASS. The only remaining phase is 72, offset", h[72])

if __name__ == "__main__":
    main()
