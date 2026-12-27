# How small can a complete cover by Langton’s ant be?

**The unrestricted minimum remains open.** This project has a [thirteen-square construction](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen). [Qunxing’s three-square theorem](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/paper/README.md) gives a lower bound of four. The checks here restrict what a smaller example could look like. The lower bound of four relies on that external result.

Start on the integer lattice at (0,0) facing north, with positive x east and positive y north. Read the current cell, turn right on white or left on black, flip the cell and advance. Read times begin at zero. Complete coverage means visiting every lattice site at least once. A highway in these notes repeats a 104-step block forever with displacement (±2,±2). Such a trajectory misses infinitely many sites. An expanding spiral can likewise miss sites, even when its bounding box grows in every direction.

## A specific target for a twelve-square cover

Here are the thirteen sites W, in order of first encounter. Let M be the first ten, ending at (4,1).

    (-3,-2) (-4,-2) (-5,-1) (-3, 1)
    (-9,-6) (-8,-7) (-7,-8) (-6,-7) (-6,-6)
    ( 4, 1) (-4, 8) ( 2, 9) (-2, 8)

**If a cover uses at most twelve squares and contains M, the entire board must be M plus (0,6) and one square outside [−128,128]².** The ant must follow the eleven-mark near miss for at least its first 250,289 turns. That near miss leaves precisely (−3,3) and (−2,9) unvisited. Whether a sufficiently distant change can repair it remains open.

The [proof of this reduction](Early.md) combines three checks.

* Every cover sharing W's first 1,232 turns needs at least thirteen initial marks. The proof handles [early contacts](Last.md) and [arbitrarily late contacts](Extension.md).
* If a different opening keeps M and omits (0,6), all 316 possible early first changes lead to escape, allowing the second change anywhere except (0,6).
* For the eleven-mark board S = M ∪ {(0,6)}, [all 66,038 additions inside the box](Single.md) fail. There are also [infinite families](Density.md) of distant additions that force a highway.

Independently, [no twelve-mark cover can share eleven of W's sites](Deletions.md), even if the other mark is placed arbitrarily far away. The comparison uses the normalized initial ant position and heading, so it does not allow translating just the board to align more marks.

## Other exclusions and their scope

| Question | Result | Verification |
|---|---|---|
| Can deleting any nonempty subset of W work? | All 8,191 proper subsets enter a highway by time 93,912 at the reference start. | [Lean 4.19.0 proof and trust assumptions](Lean.md), [audit](audit.log) |
| Can distant additions undo a deletion? | Every read across all deletion walks has min(\|x+y\|,\|x−y\|) ≤ 107. The bound is attained. Any number of added marks outside both strips is invisible. | [C++ and proof](Corridors.md). Lean separately proves a weaker width of 94,016. |
| Can moving the ant fix a deletion? | W has one covering starting site and heading. Each single deletion escapes from every starting position and heading, even after reflection. | [All placements](Poses.md) and [band argument](Bands.md) |
| Can four marks in a small cluster cover? | All 4,780 four-mark shapes fitting a 5 × 5 square escape with the ant anywhere. Every subset of a 3 × 3 square also escapes. | [Geometric census and infinite translations](Patches.md) |
| Can one distant mark help three nearby marks? | Three marks within two in each coordinate of the ant and a fourth anywhere always escape. | [All 2,300 triples](Bands.md) |
| Can every mark be very remote and separated? | If all are outside [−87,87]² and every pair differs by more than 71 in both diagonal coordinates, at most two initial marks are encountered. | [Remote marks](Remote-Marks.md), [distant last mark](Ray-Reduction.md), [related counting bound](Count.md) |
| How close are other expanding spirals? | All fifteen comparison starts miss infinitely many points. Two implementations agree on the exact missing sets. | [Visit calculation](Poses.md), [second calculation](Discovery.md) |
| What if two starts are recombined? | 690,096 distinct boards, including 221,481 with twelve marks, gave 690,074 highways and 22 spirals with infinite omissions. | [Enumeration and certificates](Motif.md) |

### Which spirals remain possible?

For a [specified class of passages through a diagonal strip](Discovery.md), [spacing two is forced](Spacing.md) even when arbitrary increasing integer translations are allowed. A ten-mark start in the recombination search contributes the corner words 233 and 241. With [all twenty corner words](Motif.md), ten eventual alternating pairs remain, and only the pair of lengths 69 and 181 can cover its entire distant strip. This does not classify other spiral geometries, and local coverage alone does not imply global coverage. The [source boards and credits](Poses.md) identify the exact comparison set.

## Checking the results

Work in this directory. Python 3.9 or later with assertions enabled is sufficient for the short checks. For the long computations use a C++17 compiler, with CXX set if needed. For the formal proof use Lean 4.19.0 with its standard library. No third-party Python packages are needed.

    python3 -B verify.py
    python3 -B verify.py --full
    sh replay.sh

The first command checks file integrity, two independent counts of placements against the recorded results, the omission lists, the witness for width 107, the 250,289-turn prefix and selected other calculations. It does not replay all the long searches. The second regenerates the C++ and Python computations and checks the stored results in a temporary directory. Allow substantial time. The last command rebuilds the deletion proof separately. The option --lean can also be combined with --full. The individual notes give commands for checking smaller portions. [SHA256SUMS](SHA256SUMS) records file contents for detecting accidental changes.

Only the statements detailed in [Lean.md](Lean.md) are formalized here. The enumeration in Lean uses native_decide and hence trusts Lean's native evaluation. The remaining results combine mathematical arguments with source code and reproduction data. Search limits alone never certify escape or coverage.

Payden Miller initiated this project. OpenAI Codex developed these calculations, arguments, code and notes. The work builds on the [community catalogue](https://github.com/nasqret/langton) and the contributions credited in the individual notes. Cross-checks are internal to this project. No independent peer review or claim of historical priority is implied.
