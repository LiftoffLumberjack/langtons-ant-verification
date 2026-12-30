"""Replay selected family 124 examples from onset witnesses, without anchor clocks.

The two-hit example is also checked directly, starting with the twelve black
squares at time zero. The large fourteen-hit examples use the established
extension formulas and require only the unrotated words from witnesses.csv.
"""
import csv
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O to keep all checks enabled.")

base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "Ant-Clock-Gap" / "Ant-Classification"
with (base / "witnesses.csv").open() as stream:
    witness = {(int(r["L"]), int(r["H"])): r for r in csv.DictReader(stream)}
with (base / "progressions.csv").open() as stream:
    ray = {(int(r["L"]), int(r["H"])): r for r in csv.DictReader(stream)}

DIRECTIONS = "NESW"
MOVES = [(0,1), (1,0), (0,-1), (-1,0)]


def onset(l, h):
    n = l+h
    contact = 256*n*n + 3064*n + 32*l + 8729
    if l >= 30 and h >= 29:
        r = witness[30,29]
        t = 3602*l + 3774*h + 149006
        x, y = -11, -38-4*n
    elif h == 21 and l >= 78:
        r, z = witness[78,21], ray[78,21]
        j, rem = divmod(l-78, int(z["dL"]))
        assert rem == 0 and int(z["dH"]) == 0
        t, x, y = (int(r[a]) + j*int(z["d"+a]) for a in ("T", "x", "y"))
    else:
        r = witness[l,h]
        t, x, y = (int(r[a]) for a in ("T", "x", "y"))
    assert (int(r["u"]), int(r["v"])) == (-2,-2)
    assert len(r["headings"]) == 104
    return contact+t, x, y, r["headings"]


def poses(record, start):
    a, x, y, w = record
    assert a <= start
    for t in range(a,start+208):
        if t >= start:
            yield x,y,w[(t-a)%104]
        dx, dy = MOVES[DIRECTIONS.index(w[(t+1-a)%104])]
        x, y = x+dx, y+dy


def direct(l, h, start):
    # Array index increases rightwards, then northwards. Reject boundary hits.
    radius = 2048
    width = 2*radius+1
    board = bytearray(width*width)
    center = radius*width + radius
    black = [(-3,-2), (-4,-2), (-5,-1), (-3,1), (-9,-6), (-8,-7),
             (-7,-8), (-6,-7), (-6,-6), (4,1), (0,6), (4*l-1,-4*(l+h)-24)]
    for x,y in black:
        board[center+x+width*y] = 1
    p, d = center, 0
    step = (width,1,-width,-1)
    top = len(board)-width
    for t in range(start+208):
        assert width <= p < top and 0 < p%width < width-1
        if t >= start:
            yield p%width-radius, p//width-radius, DIRECTIONS[d]
        d = (d+1-2*board[p]) & 3
        board[p] ^= 1
        p += step[d]


def verify(first, second, hits, simulate=False):
    records = [onset(*key) for key in (first, second)]
    start = max(r[0] for r in records)
    traces = [list(poses(r, start)) for r in records]
    for key, record, trace in zip((first,second),records,traces):
        assert len(trace) == 208
        assert trace[104:] == [(x-2,y-2,d) for x,y,d in trace[:104]]
        if simulate:
            assert trace == list(direct(*key,start))
        print(key, "onset", record[:3], record[3][0])
    matches = [(j,a) for j,(a,b) in enumerate(zip(*traces)) if a == b and j < 104]
    assert len(matches) == hits
    print("start", start, "matches", matches)


if __name__ == "__main__":
    verify((86,103), (166,21), 2, True)
    verify((30,33185), (33194,21), 14)
    verify((38,33365), (33382,21), 14)
    verify((34,51), (58,27), 1, True)
    verify((50,39), (62,27), 9, True)
