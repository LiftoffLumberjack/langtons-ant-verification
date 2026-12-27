"""Sharp finite stress test of 9f and 9g. Python 3.9+. No other files.

For every reference index j from 0 through 92 and every opening of at most
200 moves, a board with at most eight marks matches at most limit - j turns.
Deleting one mark and running j moves realizes that value.

A longer match from j could be advanced to reference index 92 in at most
200 + (92 - j) moves. The corresponding interval of reads 92..limit would
force the color at each first encounter. For the upper bound, check *all*
opening lengths through 292 and leave every other site unconstrained.
The exact inverse of a forward turn needs the pre-flip color of the square
one step back. On encountering an unknown square, try both possible values.
Each undo can remove at most one forced black mark, which justifies pruning.
All complex numbers here are integer pairs of magnitude below 5,001.
"""
if not __debug__:
    raise RuntimeError("Run without optimization")
J,OPEN = 92,200
def word(seed):
    # Coordinates in the complex plane, east = 1 and north = i.
    board = set(seed)
    p,d = 0,1j
    for t in range(5000):
        black = p in board
        yield (p,d,black)
        board.symmetric_difference_update([p])
        d *= 1j if black else -1j
        p += d

def exclude(p,d,forced,remaining):
    # Stack frames only at decisions. A dictionary records forced colors.
    global states,forks
    marks=sum(forced.values())
    while True:
        states+=1
        if states>500000:raise RuntimeError('Inconclusive, guard reached')
        assert marks>8, 'unresolved opening'
        if marks-remaining>8:
            return
        p -= d
        remaining-=1
        if p not in forced:
            forks+=1
            for old in (False,True):
                other=forced.copy()
                other[p]=old
                exclude(p,d*(-1j if old else 1j),other,remaining)
            return
        old=not forced[p]
        forced[p]=old
        marks+=1 if old else -1
        d*=-1j if old else 1j

for name,lower,limit in [('9f',-4,4014),('9g',-6,4006)]:
    orange=-11-3j
    seed={orange,-8-2j,-2+lower*1j,-2-2j,-1+1j,-1+3j,5-8j,6,9+2j}
    reference=list(word(seed))
    eight=list(word(seed-{orange}))
    assert len(seed)==9 and reference[:limit]==eight[:limit]
    assert reference[limit][0]==eight[limit][0]==orange
    assert reference[limit][2]!=eight[limit][2]
    first={}
    for q,_,b in reference[J:limit+1]:
        first.setdefault(q,b)
    p,d,_=reference[J]
    states=forks=0
    exclude(p,d,first,J+OPEN)
    print(name,'closed',states,'states. Decisions',forks,'Forced cells',len(first),'Last matching index',limit-1)
print('PASS for every j in 0..92 and warm-ups of 0..200 moves')
