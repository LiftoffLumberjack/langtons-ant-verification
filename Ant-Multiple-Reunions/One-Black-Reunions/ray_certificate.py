"""Blank ant and all 22 first-contact rays. Python 3.9+, standard library only.

Run as a script for one checked row per ray. Index k starts at zero.
The last three columns give increments to onset time and onset square.
The 1,816 prefix cells are listed by the return value of verify().
"""
from collections import Counter

if not __debug__:
    raise SystemExit("Leave assertions enabled.")

T, N = 12057, 104
D = (-2, -2)
DIR = ((0,1), (1,0), (0,-1), (-1,0))
# Witnesses for the first term on each ray, keyed by first-contact offset.
ONSET = {13:12107,14:12274,15:15717,27:12395,28:18393,29:24570,32:20307,
         38:17783,45:14002,46:12675,47:12719,55:18479,56:19516,57:12679,
         60:14414,61:44515,62:19380,70:20476,71:27706,72:73229,75:15688,89:12182}


def walk(seed, stop):
    """Yield poses before turning at each time from 0 through stop."""
    black = set() if seed is None else {seed}
    x = y = h = 0
    trace = []
    for _ in range(stop+1):
        trace.append((x,y,h))
        z = (x,y)
        h = (h+1-2*(z in black)) % 4
        black.symmetric_difference_update([z])
        u,v = DIR[h]
        x,y = x+u,y+v
    return trace


def cells(trace):
    return {(x,y) for x,y,_ in trace}


def odd(trace):
    return {z for z,n in Counter((x,y) for x,y,_ in trace).items() if n%2}


def shifted(S, j=1):
    return {(x+j*D[0],y+j*D[1]) for x,y in S}


def highway(path, a, seed=None):
    """Check infinite translation by matching colors on all forward read rays."""
    reads = path[a:a+N]
    x,y,h = path[a]
    u,v = path[a+N][0]-x,path[a+N][1]-y
    assert path[a+N][2] == h and abs(u) == abs(v) == 2
    initial = set() if seed is None else {seed}
    before = initial ^ odd(path[:a])
    after = before ^ odd(reads)
    bound = max([abs(px) for px,py in before|after]+[0])
    for px,py in cells(reads):
        # As soon as x is outside the support and moving farther from 0,
        # this test and every subsequent test on the ray are white-white.
        while abs(px) <= bound or px*u <= 0:
            assert ((px,py) in before) == ((px+u,py+v) in after)
            px,py = px+u,py+v
    if a:
        px,py,ph = path[a-1]
        assert path[a+N-1] != (px+u,py+v,ph)
    return u,v


def key(z):
    # Quotient modulo integer multiples of D.
    x,y = z
    return x%2,x-y


def frontier(path):
    prefix = cells(path[:T])
    assert len(prefix) == 1816 and len(cells(path[:9977])) == 1376
    reads = path[T:T+N]
    first = {}
    for t,(x,y,_) in enumerate(reads):
        if (x,y) not in prefix:
            first.setdefault((x,y),t)
    assert len(first) == 22 and set(first.values()) == set(ONSET)
    heads = {key(z):z for z in first}
    assert len(heads) == 22
    for z in prefix:
        if key(z) in heads:
            assert z[0] > heads[key(z)][0]
    gaps = Counter()
    for x,y,_ in reads:
        z = heads[key((x,y))]
        gap = (x-z[0])//2
        assert gap >= 0 and (x,y) == (z[0]+gap*2,z[1]+gap*2)
        for j in range(1,gap+1):
            assert (z[0]+2*j,z[1]+2*j) in prefix
        gaps[gap] += 1
    assert gaps == {0:47,1:48,2:9}
    return prefix,first


def reverse(path, seed, delta, onset, drift):
    """Time 63,175 starts the marked 104-move block in the reverse direction."""
    s = 63175
    assert path[s] == (-18,-67,1) and path[s+N] == (-16,-65,1)
    assert max(x+y for x,y,h in path[T+72:s+N]) == -41
    q = {seed} ^ odd(path[:s])
    r = odd(path[s:s+N])
    mismatch = delta ^ shifted(q ^ r) ^ q
    assert len(mismatch) == 2438 and max(x+y for x,y in mismatch) == -41
    transient = cells(path[s:onset])
    assert min(x+y for x,y in transient) == -85
    # For j>=12 the maximum x+y of the translated discrepancy is <= -89.
    for j in range(12):
        assert shifted(mismatch,j).isdisjoint(transient)
    assert drift == (-2,2)
    assert min(x+y for x,y,_ in path[onset:onset+N]) == 7


def verify():
    blank = walk(None,T+N)
    assert highway(blank,9977) == D
    assert all(blank[t+N] == (x-2,y-2,h) for t,(x,y,h) in
               enumerate(blank[9977:T+1],9977))
    prefix,first = frontier(blank)
    delta = odd(blank[:T+N]) ^ shifted(odd(blank[:T]))
    assert (len(delta),min(x+y for x,y in delta),min(x for x,y in delta)) == (796,-25,-21)
    rows = []
    for seed,t in first.items():
        a = ONSET[t]
        path = walk(seed,a+N)
        assert path[:T+t+1] == blank[:T+t+1]
        u,v = highway(path,a,seed)
        if t == 72:
            reverse(path,seed,delta,a,(u,v))
            shift = (208,0,0)
        else:
            assert u+v <= 0
            assert all(x+y <= -22 or (t==29 and x<=-20) for x,y,_ in path[T+t:a])
            assert all(x+y <= -22 for x,y,_ in path[a:a+N])
            shift = (104,-2,-2)
        x,y,h = path[a]
        word = ''.join('NESW'[w] for _,_,w in path[a:a+N])
        rows.append((*seed,T+t,a,x,y,u,v,word,*shift))
    return prefix,rows


if __name__ == '__main__':
    _,records = verify()
    print('x0,y0,contact,onset,x,y,u,v,headings,dtime,dx,dy')
    for row in records:
        print(','.join(map(str,row)))
