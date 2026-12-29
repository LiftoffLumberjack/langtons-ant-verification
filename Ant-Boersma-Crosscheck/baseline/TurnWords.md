# Why exactly two points are omitted

This adapts the [turn-word argument](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen) of Payden Miller's project. Run `python3 exceptions.py` with assertions enabled. The input receipt is from an earlier enumeration. Its UNRESOLVED labels mean those boards did not yield to that enumeration's highway test. Only the eight seeds in those lines are data for the proof here.

## Proposed walk

Use the convention and the eleven-square board in [Single.md](Single.md). The other seven starts in the receipt add one square apiece to this board. For each of the eight starts the program locates the finite prefix by replay. At the next read the ant stands at (14, −14) facing north, and the next 32 reads form the word V printed in the source. For the eleven-square board this time is 6,076. The other prefix lengths appear in exceptions.txt.

For each n = 0, 1, 2, … use the 12 rows of PLAN in the program in order. A row (a,b,k) gives a+bn copies of V, followed by one fixed word of length k. Call these 12 rows a double lap. Sample the words from the actual reads at the following offsets relative to the end of the prefix. Offsets count from zero.

| Word | Offset | Length |
|---|---:|---:|
| V | 0 | 32 |
| F108 | 64 | 108 |
| F181 | 204 | 181 |
| F69 | 609 | 69 |
| F44 | 1115 | 44 |

For the extra mark (−5,−8) only, replace rows 4,5,10 (zero-based) by (2,1,108), (2,1,181), (3,1,44), respectively. Sample F44 at offset 1564 for this start.

The checker draws the words with the prescribed turns. Each V preserves the heading and advances four lattice units along it. The double lap starts at (14+4n, −14−4n) facing north and ends in exactly the prescribed pose for n+1, as an identity in n. Each row has nonnegative counts and a nonempty fixed part, so every time has one assigned read.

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

The checker tests all 93 × 93 pairs and all 16 residue pairs, or 138,384 representatives per board. A list is empty exactly at (−3,3) and (−2,9). These have unique preimages under clipping since their scaled coordinates have both magnitudes below 23. The nonempty lists alternate from the initial color. By the sign argument both facts hold on the whole lattice. Induct on time. Each earlier visit has flipped the indicated cell, so its next proposed color gives the actual turn. This proves the infinite trajectories, including exactly the two stated omissions.
