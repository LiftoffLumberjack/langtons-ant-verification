# Sharp lower bounds for the family 124 highway formula

Payden Miller · Independent researcher · 29 December 2026

Payden Miller initiated this investigation. OpenAI Codex developed the extension and ran the checks. The threshold conjecture came from the [independent experiments reported by Bartosz Naskręcki’s agent](https://github.com/nasqret/langton/issues/1#issuecomment-8193141129). This is a computer-assisted proof using exact finite calculations and a mathematical induction. External review of this extension is pending. There is no Lean formalization of this extension in this package.

## Result

Start Langton’s ant at the origin facing north, with east and north positive. Turn right on white or left on black, flip the square and walk one step. Time counts completed moves. The initial black squares are

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
    (-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)

and one additional square q. For **every multiple of four L ≥ 44 and every odd H ≥ 37**, put

$$
n=L+H,\qquad q=(4L-1,-4n-24).
$$

The first read of q occurs at time C, and the earliest permanent 104-step translation by (−2,−2) begins at time C+T, where

$$
C=256n^2+3064n+32L+8729,\qquad T=4622L+5586H+436587.
$$

At C+T the ant stands at (−4n−39,123) facing north. For every time from then on, the pose 104 moves later is the same heading two squares west and two south. The finite prefix and the 104 forward rays of subsequent reads miss infinitely many squares.

At the new corner L=44, H=37, the ant first reads (175,−348) at move 1,937,937. It travels another 846,637 steps and starts its highway at (−363,123) on move **2,784,574**.

### Why the bounds are sharp

Changing either lower bound to the next smaller allowed value includes a counterexample. Both examples enter a permanent highway heading southeast, with drift **(+2,−2)** instead of (−2,−2).

| L | H | Predicted C+T | Predicted position | Actual position at C+T | Actual southeast onset |
|---:|---:|---:|---|---|---:|
| 40 | 37 | 2,591,910 | (−347,123) | (493,−517) | 2,583,332 |
| 44 | 35 | 2,685,354 | (−355,123) | (4247,−4525) | 2,468,412 |

This establishes optimality of the rectangular lower bounds in the specified residue classes. Individual pairs outside that rectangle are not classified by this theorem.

### Effect on the open rows

Starting with the [published inventory after the nine-ray result](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/0e9b19f183463631fa918e6558894a25510a0cf6/Family-124), this extension removes **95 infinite progressions** on 70 rows. Six rows lose their last outstanding progression. Their source numbers are **6809, 6813, 6817, 6821, 6825, 6829**. Each is a downward ray with L fixed at one of 120, 124, 128, 132, 136 or 140. The other 64 affected rows still have outstanding progressions.

| Open items | Before | After |
|---|---:|---:|
| All rows | 8,414 | 8,408 |
| All progressions | 46,605 | 46,510 |
| Family 124 rows | 186 | 180 |
| Family 124 progressions | 716 | 621 |

These are changes to that particular inventory. The tally assumes its previous exclusions and finite checks. The threshold theorem itself does not depend on the ray tally.

## Reproduce the result

Use Python 3.9 or newer and a C++17 compiler. Leave assertions enabled. The files are self-contained. From this directory, run

    python3 -B replay.py

This checks file digests, replays the original spiral and first-read proof, compiles both C++ programs into temporary storage, executes them, checks both failures independently in Python, and reconstructs the inventory update. The direct walks from the initial board are the slowest part. The optional command below checks digests, coverage of the recorded cases, formulas and the inventory without redoing the walks or the proof calculations.

    python3 -B replay.py --records

* [Proof](Proof.md) explains the induction and the finite obligations.
* [Strips.cpp](Strips.cpp) and [Strips.txt](Strips.txt) give the 97 infinite certificates. A zero in addedL or addedH marks a fixed parameter.
* [Corner.cpp](Corner.cpp) and [Corner.csv](Corner.csv) give 1,125 required finite cases, 16 cross-checks in the infinite regions and the two misses.
* [boundary.py](boundary.py) and [boundary.txt](boundary.txt) check the actual southeast highways for the two misses.
* [inventory.py](inventory.py) rebuilds the [95 removed tails](inventory/removed.csv), [remaining tails](inventory/tails-new.csv) and [row status](inventory/status-new.csv). Row numbers are one-based data lines of [remaining.csv](inventory/remaining.csv). The open_mask and finite_points columns are historical. Use status and unbounded_subprogressions for current counts.
* The [baseline](baseline/) and three input tables in [inventory](inventory/) come from the pinned revision linked above. The baseline notes include historical references to the larger study. All dependencies of the replay command are included.

Code is available under the [MIT license](LICENSE).
