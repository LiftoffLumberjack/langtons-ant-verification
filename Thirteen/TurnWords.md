# A second check of the 13-square covering walk

Payden Miller initiated the project. OpenAI Codex produced this argument and the code, adapting [the earlier turn-word method](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Fourteen). This is a separate computer-assisted argument from the same project. It uses no Lean data and does not constitute independent peer review.

Run the following command with Python 3.9 or later and assertions enabled.

    python3 check13.py

The checker evaluates 138,384 representative points. The reduction below explains how this certifies the whole infinite grid.

## Proposed walk

Start at (0, 0) facing north. East and north are positive. At each step read the current square, turn right on white (0) or left on black (1), flip the color and move one step. Time zero denotes the initial read. Only the following cells start black.

    (-3,-2) (-4,-2) (-5,-1) (-3, 1)
    (-9,-6) (-8,-7) (-7,-8) (-6,-7) (-6,-6)
    ( 4, 1) (-4, 8) ( 2, 9) (-2, 8)

After 5,972 steps the ant reaches (14, −14) facing north. Keep the preceding reads as a finite prefix. To propose an infinite continuation, sample the following words from the same walk, indexing reads from zero.

| Word | First read | Length |
| --- | ---: | ---: |
| V | 5972 | 32 |
| F108 | 6036 | 108 |
| F181 | 6176 | 181 |
| F44 | 6465 | 44 |
| F69 | 6605 | 69 |

For each n = 0, 1, 2, … take the 16 rows of `PLAN` in order. A row (a, b, k) gives a + bn consecutive copies of V followed by one copy of Fk. Call these 16 rows a double lap. A copy of V preserves the heading and moves the ant four squares along it. The checker draws each word to verify that fact and tracks the position as an affine function of n. The double lap begins at (14 + 4n, −14 − 4n) facing north and ends at the prescribed start of lap n + 1. All repetition counts are nonnegative and each fixed word is nonempty. The concatenation therefore assigns a unique read to every time. The remaining task is to verify these proposed reads.

## Visits to a point

Write a point as (4X + r, 4Y + s) with 0 ≤ r,s ≤ 3. At a fixed index within a word, the residues are fixed because both lap and copy displacements are multiples of four. Divide the remaining coordinates by four. When necessary, swap the axes so the first coordinate does not depend on the copy number c. Each read template has the form

    normal  = p + f n
    tangent = q + j n + w c.

The checker verifies |p|, |q| ≤ 7, |f| = 1 and |j| ≤ 1. For a V template it also verifies |w| = 1, |b + jw| ≤ 1 and 0 ≤ a ≤ 8. For a fixed word, w and c are zero.

For a matching residue pair, set n = f(normal − p). Reject negative n. Set d = tangent − q − jn. For a fixed word require d = 0. For V set c = wd and require 0 ≤ c < a + bn. Thus each template contributes at most one visit. Sort the visits by n, row, part (V before Fk), copy number and index within the word. Prepend any prefix visits.

## Finite reduction

The tests of n, d, c and a + bn − c and comparisons of lap indices use signs of affine forms whose variable parts lie in

    0, ±X, ±Y, ±2X, ±2Y, ±X ± Y.

In particular, a + bn − c equals a + wq − w tangent + (b + jw)n. Its constant has magnitude at most 8 + 7 + 7 = 22. All other constants have magnitude at most 14. In a tie on lap, row and part, the difference of the copy numbers is constant because the V templates in a single row use the same axes, j and w. The remaining order is fixed. Exact seed and prefix membership involve only coordinate tests within |X|, |Y| ≤ 7, which the code verifies.

Preserve the signs and ordering of the magnitudes of X and Y. Clip the smaller magnitude and the difference of magnitudes separately at 23 and reconstruct the larger magnitude by addition. Each listed variable part retains its sign. Its magnitude is a nonnegative integer combination of the smaller magnitude and the difference, so it either stays unchanged or remains at least 23. Adding any of the constants above preserves the sign test. The resulting pair satisfies |X|, |Y| ≤ 46.

The checker tests all 93 × 93 pairs in this box and all 16 residue pairs. Every ordered list has between one and twelve reads and alternates from the initial color. Both extremes occur. By the clipping argument this holds everywhere. Induct on time. All earlier visits have flipped their squares as prescribed, so the next proposed read is the actual color. This proves the proposed trajectory is the actual walk. Every square is visited and none is visited more than twelve times.
