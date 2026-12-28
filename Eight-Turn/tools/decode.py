# SPDX-License-Identifier: MIT
"""Observe RLRLRRLL starts and report candidate members of the interlaced family.

Only sufficiently late readings have the proved guarantee. The Lean proof
concerns the mathematical rule. This Python implementation is for inspection.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import subprocess
import sys

WORD = b"RLRLRRLL"
HERE = Path(__file__).resolve().parent


def index_of(delta):
    if delta >= 88 and (delta - 88) % 32 == 0:
        return 2 * ((delta - 88) // 32)
    if delta >= 196 and (delta - 196) % 32 == 0:
        return 2 * ((delta - 196) // 32) + 1
    return None


def starts(turns):
    p = turns.find(WORD)
    while p >= 0:
        yield p
        p = turns.find(WORD, p + 1)


def readings(matches):
    # Coordinates are relative to the first turn in the recording.
    # Disallow a trigger whose required look-back is outside the recording.
    ordered = list(matches)
    seen = set(ordered)
    for t in ordered:
        if t < 44 or t - 44 in seen or t + 44 not in seen:
            continue
        k = bisect_right(ordered, t + 44)
        if k == len(ordered):
            break
        end = ordered[k]
        yield t, t + 44, end, end - t, index_of(end - t)


def simulate(n, begin, stop):
    # No table, schedule, or fitted coefficients enter this simulation.
    black = {tuple(map(int, line.split())) for line in
             (HERE / "seed").read_text().splitlines() if line.strip()}
    black.update(((12+2*n, 66+2*n), (13+2*n, 68+2*n), (17+2*n, 71+2*n)))
    if len(black) != 16:
        raise ValueError("Unexpected starting board")
    dx, dy = (0, 1, 0, -1), (1, 0, -1, 0)
    x = y = heading = 0
    turns = bytearray()
    for t in range(stop):
        site = (x, y)
        if site in black:
            black.remove(site)
            heading = (heading - 1) % 4
            turn = 76  # L
        else:
            black.add(site)
            heading = (heading + 1) % 4
            turn = 82  # R
        if t >= begin:
            turns.append(turn)
        x += dx[heading]
        y += dy[heading]
    return turns


def demo():
    early = list(readings(starts(simulate(0, 0, 101000))))
    if not early or early[0] != (89862, 89906, 94942, 5080, 312):
        raise ValueError("Early counterexample did not reproduce")
    print("Early counterexample. Board 0 starts at 89,862, 89,906 and 94,942 give the incorrect candidate 312.")
    print("Direct Python simulation. Turns 3,000,000 through 3,199,999.")
    for n in (9, 10):
        turns = simulate(n, 3000000, 3200000)
        found = list(readings(starts(turns)))
        if not found or any(row[-1] != n for row in found):
            raise ValueError("Example did not reproduce")
        t, middle, last, delta, guess = found[0]
        print(f"Board {n} gave {len(found)} readings. First three selected starts "
              f"{t+3000000:,}, {middle+3000000:,}, {last+3000000:,}. "
              f"Span {delta} gives board {guess}.")


def check():
    child = subprocess.run(["sh", str(HERE / "word-sample.sh"), "--starts"],
                           stdout=subprocess.PIPE, check=True, text=True)
    data = [[] for _ in range(100)]
    for line in child.stdout.splitlines():
        i, t = map(int, line.split())
        data[i].append(t - 3000000)
    count = 0
    for i, row in enumerate(data):
        result = list(readings(row))
        if not result or any(r[-1] != i for r in result):
            raise ValueError(f"Failed to identify board {i}")
        count += len(result)
    print(f"All {count:,} complete readings identified the correct board across 100 boards.")
    print(f"Recorded {sum(map(len, data)):,} word starts in the observation windows.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--demo", action="store_true", help="simulate boards 9 and 10")
    options.add_argument("--check", action="store_true", help="run the 100-board C++17 check")
    options.add_argument("--turns", metavar="FILE", help="record of R and L, or - for stdin")
    args = parser.parse_args()
    if args.check:
        return check()
    if args.demo:
        return demo()
    if not args.turns:
        return parser.print_help()
    raw = sys.stdin.buffer.read() if args.turns == "-" else Path(args.turns).read_bytes()
    turns = b"".join(raw.split()).upper()
    if not turns or set(turns) - set(b"RL"):
        parser.error("Provide only R, L and whitespace.")
    print("Candidate readings. The transient may yield incorrect indices.", file=sys.stderr)
    summary = Counter()
    print("start,middle,last,span,candidate_index")
    for t, middle, last, delta, idx in readings(starts(turns)):
        summary[idx] += 1
        print(t, middle, last, delta, idx if idx is not None else "invalid", sep=",")
    if not summary:
        print("No complete reading in this recording.", file=sys.stderr)


if __name__ == "__main__":
    main()
