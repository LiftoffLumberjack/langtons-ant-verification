"""Independent placement census. No highway proof is attempted here.
Python 3.9+, no external dependencies. The positions are encoded by
bit indices x+160 + 256*(y+160). For each patch, translating the set
of all prefix reads by minus one of its marks yields exactly the allowed
offsets for which that mark will be read, unless a different one is first.
The union over marks counts offsets hitting the prefix at least once.
"""
from itertools import combinations


def bits(n):
    return n.bit_count() if hasattr(n, "bit_count") else bin(n).count("1")


F, P = 9977, 104
cases = [(3, 0, 28), (4, 4, 60), (5, 4, 20)]
times = {F} | {F + (m + j) * P for _, _, m in cases for j in [0, 1]}
B, footprints = set(), {}
point, heading = 0j, 1j
mask = 0
for t in range(max(times) + 1):
    if t in times:
        footprints[t] = mask
    x, y = int(point.real), int(point.imag)
    if not (-156 <= x < 96 and -156 <= y < 96):
        raise ArithmeticError("unsafe encoder")
    mask |= 1 << (160 + x + 256 * (160 + y))
    heading *= 1j if point in B else -1j
    B ^= {point}
    point += heading
print("Distinct initial reads", bits(footprints[F]))


def count(mask, patch):
    union = 0
    for x, y in patch:
        union |= mask >> (x + 256 * y)
    return bits(union)


for side, n, m in cases:
    starts = [F, F + m * P, F + (m + 1) * P]
    cells = [(x, y) for x in range(side) for y in range(side)]
    numbers = [0, 0, 0]
    big = 0
    shapes = 0
    for size in ([n] if n else range(1, side**2 + 1)):
        for patch in combinations(cells, size):
            if min(x for x, _ in patch) or min(y for _, y in patch):
                continue
            shapes += 1
            hits = [count(footprints[t], patch) for t in starts]
            for j in range(3):
                numbers[j] += hits[j]
            if max(max(p) for p in patch) == 4:
                big += hits[0]
    a, b, c = numbers
    print("side", side, "shapes", shapes, "before-F", a, "before-M", b,
          "F-to-M", b-a, "families", c-b, "wide-before-F", big)
