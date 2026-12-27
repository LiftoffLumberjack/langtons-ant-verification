#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the 13-square covering walk using only the Python 3.9+ standard library.

Adapted from langtons-ant-verification/Fourteen/check14.py. This calculation
uses the initial board and five finite turn words, without using a Lean chart.
See TurnWords.md for the argument reducing infinitely many checks to a box.
"""
from collections import Counter, defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

SEED = {(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7),
        (-7, -8), (-6, -7), (-6, -6), (4, 1), (-4, 8), (2, 9), (-2, 8)}
LENGTH = 5972
# Each row denotes V repeated a+b*n times, followed by F_k in double lap n.
PLAN = [(2, 1, 108), (1, 1, 181), (0, 1, 108), (0, 0, 44),
        (3, 1, 69), (6, 2, 181), (2, 1, 44), (3, 1, 181),
        (3, 1, 44), (3, 1, 69), (1, 1, 44), (0, 0, 108),
        (2, 1, 181), (8, 2, 69), (2, 1, 108), (4, 1, 69)]
# Start indices in this board's walk, indexed from zero.
SLICES = {32: 5972, 108: 6036, 181: 6176, 44: 6465, 69: 6605}


def turn(x, y, u, v, bit):
    u, v = (-v, u) if bit else (v, -u)
    return x + u, y + v, u, v


def simulate(length):
    blacks = SEED.copy()
    pose = (0, 0, 0, 1)
    for _ in range(length):
        point = pose[:2]
        bit = int(point in blacks)
        yield (*pose, bit)
        blacks ^= {point}
        pose = turn(*pose, bit)


def draw(pose, word):
    path = []
    for bit in word:
        path.append((*pose, bit))
        pose = turn(*pose, bit)
    return path, pose


def templates(words):
    # In lap n the actual pose equals pose shifted by (dx*n, dy*n).
    pose = (14, -14, 0, 1)
    dx, dy = 4, -4
    for block, (a, b, k) in enumerate(PLAN):
        assert 0 <= a <= 8 and b >= 0 and k != 32
        assert dx % 4 == dy % 4 == 0
        if a or b:
            path, end = draw(pose, words[32])
            ex, ey = end[0] - pose[0], end[1] - pose[1]
            assert pose[2:] == end[2:] and (ex, ey) == (4*pose[2], 4*pose[3])
            for i, (x, y, _, _, bit) in enumerate(path):
                yield x, y, dx, dy, ex, ey, a, b, block, 0, i, bit
            pose = (pose[0] + a*ex, pose[1] + a*ey, *pose[2:])
            dx, dy = dx + b*ex, dy + b*ey
        path, pose = draw(pose, words[k])
        for i, (x, y, _, _, bit) in enumerate(path):
            yield x, y, dx, dy, 0, 0, 1, 0, block, 1, i, bit
    assert pose == (18, -18, 0, 1) and (dx, dy) == (4, -4)


def table(words):
    data = defaultdict(list)
    for x, y, dx, dy, ex, ey, a, b, block, fixed, i, bit in templates(words):
        # Use the axis along which repetitions have zero displacement.
        swap = bool(ex or (fixed and not dx))
        p, q, f, j, w = (y, x, dy, dx, ex) if swap else (x, y, dx, dy, ey)
        assert all(v % 4 == 0 for v in (f, j, w))
        p, q, f, j, w = p//4, q//4, f//4, j//4, w//4
        assert abs(f) == 1 and abs(j) <= 1 and max(abs(p), abs(q)) <= 7
        if not fixed:
            assert abs(w) == 1 and abs(b + j*w) <= 1
        data[x % 4, y % 4].append((swap, p, q, f, j, w, a, b, block, fixed, i, bit))
    return data


def verify():
    assert len(SEED) == 13
    trace = list(simulate(max(t + k for k, t in SLICES.items())))
    assert trace[LENGTH][:4] == (14, -14, 0, 1)
    prefix = defaultdict(list)
    for x, y, _, _, bit in trace[:LENGTH]:
        prefix[x, y].append(bit)
    assert all(max(abs(x//4), abs(y//4)) <= 7 for x, y in set(prefix) | SEED)
    # These slices merely propose words. The checks below certify the whole tail.
    words = {k: [row[-1] for row in trace[t:t+k]] for k, t in SLICES.items()}
    assert all(len(word) == k for k, word in words.items())
    data = table(words)
    hist = Counter()
    # A clipped pair has both magnitudes at most 46. Check the entire box.
    for X, Y in product(range(-46, 47), repeat=2):
        for rx, ry in product(range(4), repeat=2):
            visits = []
            for swap, p, q, f, j, w, a, b, block, fixed, i, bit in data[rx, ry]:
                normal, tangent = (Y, X) if swap else (X, Y)
                n = f * (normal - p)
                if n < 0:
                    continue
                d = tangent - q - j*n
                c = w*d
                if fixed:
                    if d != 0:
                        continue
                elif not 0 <= c < a + b*n:
                    continue
                visits.append((n, block, fixed, c, i, bit))
            visits.sort()
            assert all(u[:-1] != v[:-1] for u, v in zip(visits, visits[1:]))
            point = (4*X + rx, 4*Y + ry)
            bits = prefix.get(point, []) + [v[-1] for v in visits]
            assert bits and all(bit == ((point in SEED) ^ (k % 2))
                                for k, bit in enumerate(bits)), (point, bits)
            hist[len(bits)] += 1
    assert sum(hist.values()) == 138384 and min(hist) == 1 and max(hist) == 12
    print("Verified 13 black squares, 5972 prefix steps, 138384 representatives.")
    print("Every point is read between 1 and 12 times, inclusive.")


if __name__ == "__main__":
    verify()
