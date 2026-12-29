# Why seven moves suffice

Use the [starting convention](README.md). Consider a reference ant with exactly the 13 fixed squares. It has a verified schedule of all visits at each point. We compare it with one 16-square start at a time.

## 1. Find an untouched placement

Work in coordinates relative to

    O = (24+4i+2e, 52+4i+4j+2e).

The first addition has local coordinates (r,0). Its companions are (r,1) and (r+1,1). Write s for the number of moves at which the reference ant stands at local (1,0) heading west for the following event.

| e | s |
| --- | --- |
| 0 | 51,517 + 7,304i + 7,336j + 256(i+j)² |
| 1 | 55,201 + 7,560i + 7,592j + 256(i+j)² |

At time s the following counts hold on the reference walk. The last column includes all future visits.

| Local site | Visits before s | Total visits |
| --- | ---: | ---: |
| (0,1) | 0 | 6 |
| (1,1) | 0 | 6 |
| (2,1) | 0 | 2 |
| (0,0) | 0 | 4 |
| (1,0) | 0 | 4 |
| (2,0) | 2 | 4 |
| (3,0) | 4 | 4 |
| (1,−1) | 1 | 2 |
| (2,−1) | 5 | 6 |
| (3,−1) | 6 | 6 |

All ten sites started white on the reference board. All potential additions have zero previous visits. In particular changing them at time zero cannot have affected anything before s.

**Infinite verification.** In [Region.lean](Region.lean) each coordinate is affine in i and j. The base chart divides by four, keeps residues and clips four coarse coordinates to the range −6 through 6. The residue and all clipped keys stay fixed within each phase. The kernel checks those conditions for all ten sites, then compares every listed visit time with s in the basis 1, i, j, i², ij, j². For each visit it proves either time+1 ≤ s or s ≤ time by coefficientwise comparison. All variables are nonnegative. It also checks a visit at time s with the required heading. The chart soundness theorem transfers these identities to the ant. This step verifies the whole two-parameter region without extrapolating from samples.

## 2. Replace eight turns

All local positions read from s through s+7 are in the table above. The following words follow by eight applications of the turn-and-flip rule. The symbol at the left is read at s.

| Start | Eight turns | First different turn | Last different turn | Start of agreement |
| --- | --- | ---: | ---: | ---: |
| Reference | RRRRLLLL | — | — | — |
| r = 0 | RLLLLRRR | s+1 | s+7 | s+8 |
| r = 1 | LLLRRRRL | s | s+6 | s+7 |

The seven moves span first through last difference, inclusive. Six of the seven turn letters change. After eight moves all three are back at (1,0) facing west. For r = 1 the return to the reference path already holds at s+7. [Window.lean](Window.lean) verifies the local step sequences and proves by induction that they describe the global walks in this window. [Timing.lean](Timing.lean) establishes the exact split and rejoin times.

## 3. No further divergence

At s+8 the cells on which a modified board differs in color from the reference are exactly

    (1+r,−1), (2+r,−1), (2+r,0).

The count at every one of these cells already equals its final count on the reference walk. For example, with r = 0 the reference has now visited the three cells 2, 6 and 4 times respectively. It therefore never sees them again. Every subsequent step must read a matching color, turn in the same direction, flip the same cell, and preserve the same set of differences. This is [Model.lean](Model.lean), theorem `lockstep`. The exact residual set is proved in [Residue.lean](Residue.lean). For r = 1 the common flip at s+7 preserves it as well.

Coverage needs a separate check. For each of the ten sites take its original lifetime count, subtract its reference count before s+8 and add its modified count before s+8. The kernel verifies that each answer is in [1,12]. At every other site the counts are unchanged. [Forever.lean](Forever.lean) proves these calculations apply for all time. The unchanged cells (−3,3) and (−1,−4) in global coordinates attain one and twelve visits.

## 4. Count and sharpness

Take all i+j ≤ n. From the lowest added point one can recover r from its horizontal parity, e from the height modulo four, then i and j from the coordinate equations. This gives 4 choices for each of (n+1)(n+2)/2 index pairs, with no two boards equal.

Both clocks increase with i+j, and within a fixed sum the larger clock occurs for e = 1 and i = 0. Hence every rejoin occurs by 55,209 + 7,592n + 256n². At i = 0, j = n, e = 1 the two choices of r turn differently one step before that bound. This establishes the earliest common cutoff, even for turn-only observations. See [Count.lean](Count.lean) and [Result.lean](Result.lean).

As a direct consequence the ratio of the number of synchronized boards to the cutoff tends to 1/128 along these levels. This is a lower-bound construction. The limiting arithmetic is a consequence of the two polynomial formulas, outside the formal statements.

## 5. Why the cutoff must grow

Take any collection of distinct covering boards, all with the same initial ant pose, whose turns agree at every time from T onward. If two of those starts had identical first T turns, their entire turn records would coincide. Those records determine every visited position. Because the walk covers the plane, the first read of each site determines its initial color. Hence the boards would have been equal. There are at most 2^T binary prefixes. This argument is formalized in [Information.lean](Information.lean) for every finite collection and does not use the 13-square schedule.
