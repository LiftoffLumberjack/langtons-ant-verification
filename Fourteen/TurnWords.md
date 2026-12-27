# Checking three 14-square starts by turn words

Run `python3 check14.py` with Python 3.9 or later. The program uses the standard library and checks an infinite walk for each start. It does not import the Lean data. This is a computer-assisted argument written by OpenAI Codex for Payden Miller’s project. It reuses the method of the [earlier 15-square certificate](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/main/Reproduction/computational/check.py).

The order in this check is B, C, A. Board A is called THIRD in the script.

## Proposed trajectory

The program gives three sets of black squares in `STARTS` and `THIRD`. Each starts with the ant facing north at the origin. East and north are positive. The ant reads its current color, turns right on white (0) or left on black (1), flips the square, then advances one unit.

Simulate each start for its prescribed prefix of 6,156, 6,224 or 6,136 moves, respectively. All three end at (14, −14) facing north. Use the first walk to define five finite binary words by slicing its sequence of reads, indexed from zero.

| Word | Start index | Length |
| --- | ---: | ---: |
| V | 6156 | 32 |
| F108 | 6220 | 108 |
| F181 | 6360 | 181 |
| F44 | 6649 | 44 |
| F69 | 6789 | 69 |

For each integer n starting at zero, append the rows of `PLAN` in order for the first two walks, or `OTHER_PLAN` for the third walk. A row (a,b,k) gives a + bn consecutive copies of V followed by Fk. This specifies one expanding double lap. A copy of V displaces the ant four units along its heading and preserves that heading. Drawing the motifs with the prescribed turns verifies that double lap n starts at (14 + 4n, −14 − 4n) facing north and ends at the stated start for n + 1. All row lengths are nonnegative, with each Fk nonempty. Concatenation therefore defines exactly one turn at every time.

## Finding the reads of any square

It remains to verify the prescribed colors and coverage. Write each point as (4X + r, 4Y + s) with residues 0 through 3. For each position within a word, the drawing procedure records its residues and affine coefficients. A V read depends on the double-lap index n and copy index c. An Fk read depends only on n. In units of four and after swapping axes if needed, its coordinates satisfy

    normal  = p + f n
    tangent = q + j n + w c

The checker verifies |p|, |q| ≤ 7, |f| = 1 and |j| ≤ 1. For V it verifies |w| = 1, |b + jw| ≤ 1 and 0 ≤ a ≤ 7. For Fk, w and c are zero.

Given a point with the matching residues, solve for n = f(normal − p). Reject negative n. Set d = tangent − q − jn. For Fk require d = 0. For V, take c = wd and require 0 ≤ c < a + bn. Thus every occurrence template contributes at most one visit to any given point. Sorting by n, row number, part (V before Fk), c and index in the word gives the chronological read list. Prepend the simulated prefix reads.

## Why a finite region is enough

For each fixed residue, all decisions depend on signs of affine forms. In the tests n ≥ 0, d = 0, c ≥ 0, a + bn − c > 0 and in comparisons of two lap indices, the variable part is one of

    0, ±X, ±Y, ±2X, ±2Y, ±X ± Y.

In particular a + bn − c = a + wq − w tangent + (b + jw)n for V. The absolute constant is at most 7 + 7 + 7 = 21. All other tests have constants of magnitude at most 14. If two visits tie on n, row and part, the difference of their copy indices is constant because the same V block uses the same axes, j and w. The remaining ordering decisions compare fixed indices. Membership in the finite seed and occurrence in the finite prefix use exact coordinate tests within |X|, |Y| ≤ 7, as checked by the program.

Preserve signs and the order of |X| and |Y|. Clip both the smaller magnitude and the gap between magnitudes separately at 22, then reconstruct the larger magnitude by addition. Each listed linear form retains its sign. Its absolute value is unchanged or stays at least 22, since it is zero or a nonnegative integer combination in magnitude of the smaller magnitude and the gap. Thus adding any constant of magnitude at most 21 preserves the sign test. The resulting coordinates satisfy |X|, |Y| ≤ 44.

The program checks every residue and every pair in this range, 126,736 representatives per start. Each list is nonempty and alternates from the specified initial color. Every lattice point has the same ordered color list as its representative. Induction on time now proves the proposed walk is the actual walk. Indeed, every earlier read at the current point flips its color, and alternation guarantees the prescribed turn. Every point has a nonempty list, proving complete coverage.
