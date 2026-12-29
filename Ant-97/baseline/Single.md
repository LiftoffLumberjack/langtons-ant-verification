# Can one extra mark repair the eleven-square walk?

Start at (0,0) facing north. East and north are positive. At each integer time starting at 0, read the current square, turn right on white or left on black, flip it, and move one step. Take these initial black squares S.

    (-3,-2) (-4,-2) (-5,-1) (-3, 1)
    (-9,-6) (-8,-7) (-7,-8) (-6,-7) (-6,-6)
    ( 4, 1) ( 0, 6)

[TurnWords.md](TurnWords.md) proves that the walk misses exactly H = {(−3,3), (−2,9)}.

**Theorem.** For every q in [−128,128]² outside S the walk on S ∪ {q} fails to cover the plane.

| Outcome | Number of choices |
|---|---:|
| Permanent translating highway | 65,792 |
| Exactly the original two omissions | 246 |
| Total | 66,038 |

Among the highway cases, 41,329 read both members of H by the time the certificate is found. Thus an experiment that stops upon reaching the two targets will count many false successes. The theorem has a spatial limit on q only. No time limit is imposed on coverage. For an unbounded two-dimensional subset of highway placements see [Density.md](Density.md).

## Exhaustion and highway certificates

The first time the baseline walk reaches q is the first time it can tell the difference. The two points in H are never read and cause no change. For every other q in the box, scan.cpp reaches its first read within the first 420,000 baseline reads. It inserts the mark immediately before the read and explores up to 1,600,000 further steps, then undoes all changes. The output and summary.py check every coordinate outside S and H in the box exactly once. The columns in additions.txt are x, y, time of first read, highway flag, steps from contact to stop, target mask, smallest distance from the origin after contact in the maximum norm, and the two coordinates at stopping. A bit of weight 1 indicates (−3,3) has been read since contact and 2 indicates (−2,9). Neither was read before contact. A zero highway flag requires a separate proof.

For a successful certificate write A and B for the boards before and after the last 104 steps. The pose has the same direction and shifts by v with both components of magnitude two. Let R be the union of the rays p+jv, j ≥ 0, over all 104 read positions p of the block. The checker verifies A(z) = B(z+v) for every z in R. It recovers A by toggling the block positions in a spare bit, accounting for repeated visits. The radius bound includes the seed and all reads through the block. Each ray starts inside the bounding square, and once it exits, both colors remain white along it. The code stops with failure on unsafe array bounds.

Consequently the next 104 steps perform exactly the translated reads and flips. Because R+v is contained in R the same equality holds for the next pair of boards on the translated rays. Induction gives indefinite repetition. One of x+y or x−y has only finitely many values on this entire trajectory. Infinitely many squares remain unvisited.

## The 244 zero flags

The point (−5,−8) is handled by exceptions.py. All other zero flags belong to eight isolated placements and the portions of the following eight rays inside the box. **Every point of each ray, however far away, leaves exactly the two holes H.** Use q = anchor + k·stride for any integer k ≥ 0. The two lengths count reads starting with the first read of q.

| Anchor | Stride | Original steps | Changed steps |
|---|---|---:|---:|
| (−15,−9) | (−4,−4) | 143 | 159 |
| (4,−13) | (4,−4) | 143 | 159 |
| (−13,10) | (−4,4) | 143 | 159 |
| (10,8) | (4,4) | 143 | 159 |
| (−8,−15) | (0,−4) | 31 | 43 |
| (−8,−14) | (0,−4) | 49 | 21 |
| (10,−2) | (4,0) | 31 | 43 |
| (9,−2) | (4,0) | 49 | 21 |

The checker joins.py uses the baseline visit formulas proved in TurnWords.md. For each site touched by either short segment it computes every baseline read, ordered by double lap, row, fixed-word flag, copy and offset. Prefix events are ordered before all laps. The incoming heading is independent of the lap and copy, since V preserves heading.

For the isolated placements listed in singles and for k < 20 this computation is numerical. For each remaining ray write k = 20 + ℓ. A site in either segment is translated by ℓ times the stride. Its residues modulo four are fixed. At least one coordinate is outside the seed and prefix bound and moves farther out, so neither initial black membership nor prefix membership can change. This also excludes the two fixed holes, which are inside that bound.

Every lap index and copy index is affine in ℓ. The functions ge and eq certify each comparison for all integer ℓ ≥ 0, using the sign of the slope or ruling out an integral nonnegative root. For the lexicographic comparisons, compare checks equal slopes on tied entries and a nondecreasing separation on the first unequal entry. Thus visit counts, the order relative to first contact, and the incoming heading at contact stay fixed. Induction on steps within each segment now gives exactly the translated short paths for every ℓ.

At the ends of the two segments the position and heading agree. At each touched site z let A and B now denote its numbers of reads in the original and changed segments. For any z that will be read again in the original continuation, the checker requires A−B+1[z=q] even. The remaining colors that the original path ever consults agree. Induction gives the same continuation, allowing the two clocks to differ. The checker also verifies positive total visits at each touched site by summing the unchanged prefix count, B and the remaining count. Neither segment touches H. This proves exactly the same omissions.

## Reproduction

Use a C++17 compiler and Python 3.9 or newer, with assertions enabled. Run in this folder.

    python3 -B exceptions.py | cmp - exceptions.txt
    python3 -B joins.py | cmp - joins.txt
    c++ -std=c++17 -O3 scan.cpp -o scan
    ./scan > repeat.txt
    cmp additions.txt repeat.txt
    python3 -B summary.py repeat.txt | cmp - summary.txt

The scan's progress line goes to standard error. Verify all commands exit successfully. The full stored table permits checking the partition immediately with python3 -B summary.py. To regenerate the infinite escape families also follow Density.md.
