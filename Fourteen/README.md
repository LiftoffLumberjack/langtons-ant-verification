# Fourteen black squares suffice for Langton’s ant to visit every lattice point

**Research note · 26 December 2026**

Payden Miller, project initiator · OpenAI Codex, research, proof, code and writing

[Board A](FourteenA.lean) | [Board B](FourteenB.lean) | [Board C](FourteenC.lean) | [13-square near miss](Thirteen.lean) | [Second check](TurnWords.md)

## The result

Start at (0,0) facing north, with east and north positive. Read the current cell. Turn right on white and left on black. Flip its color and advance one unit. Time zero is the initial read. Only the listed cells start black.

**Board A** has exactly 14 black cells. Every point of the infinite integer lattice receives at least one and at most 12 reads. The origin receives exactly eight. The upper bound is attained at (−1,−4).

    (-3,-2)  (-4,-2)  (-5,-1)  (-3, 1)  (-8,-6)
    ( 4, 1)  (-13,-6) (-4, 8)  ( 2, 9)  (-2, 8)
    (-6,-9)  (-8,-11) (-4,-15) (-12,-1)

The first ten marks are common to all three examples. To obtain B or C, replace the last four using the table below. All other lattice points are white.

| Board | Last four marks | Reads at the origin | Maximum per point | Point attaining it |
| --- | --- | ---: | ---: | --- |
| A | (−6,−9), (−8,−11), (−4,−15), (−12,−1) | 8 | 12 | (−1,−4) |
| B | (−10,−7), (−9,−11), (−10,−18), (−12,−1) | 8 | 14 | (−12,−10) |
| C | (−6,−7), (−9,−11), (−10,−18), (−13,−7) | 8 | 14 | (−12,−10) |

**A one-square near miss.** Remove (−12,−1) from A. From this 13-mark start, the ant visits p if and only if p differs from (−10,−2). Adding the mark back restores full coverage. The point missed and the mark restored are distinct. On A the first visit to (−10,−2) occurs at time 2,304.

These results prove an upper bound of 14 on the minimum possible starting count for complete coverage. They leave open the existence of a covering start with fewer marks. The property of avoiding a highway alone is weaker than complete coverage. The 13-mark example demonstrates the difference.

## Reproduce the formal proof

Run the commands below from the `Fourteen` directory. Use [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0). The four files are standalone, import only Std and can be checked separately. The quickest formal test of the main result requires just one file.

    lean FourteenA.lean

Read Ant.turn, Ant.step, Ant.run, Ant.marks and Ant.seed first. Ant.fourteen checks distinctness and length. Ant.every_square proves coverage for the listed start. Ant.fourteen_cover states existence with exactly 14 distinct marks. Ant.exact_visits gives both bounds and eventual stabilization of the counters. Ant.sharp_attained checks a witness for the maximum.

    lean FourteenB.lean
    lean FourteenC.lean
    lean Thirteen.lean

The fourth file proves Ant.thirteen and Ant.exactly_one_hole. Run each file on its own because their namespaces overlap. A successful Lean run exits with status zero and prints its axiom dependencies. The saved logs are included for comparison.

All four Lean files use native_decide for the concrete certificate tests. As a result the trust boundary includes the compiler and native evaluator. The coverage and omission proofs report propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The cardinality proofs report no axioms. No independent human peer review or priority claim is implied.

## How finite work proves an infinite statement

At each point the proof supplies a finite list of proposed visits, with time, incoming direction and color. It checks the following conditions.

1. The start is present. Times are nonnegative and strictly increasing at each site. Colors alternate from its given initial color.
2. Every event has the correct successor, and every positive-time event has a predecessor leading to it. Every zero-time event is the designated start.
3. Every list is nonempty and has the stated size bounds. The 13-mark proof instead permits one specified empty list and separately verifies it is empty.

Induction over time proves that every recorded visit occurs and that every real visit is recorded. The forward links ensure a next event. The backward links and uniqueness of the preceding event exclude fictitious events. The number of earlier visits fixes the color. A nonempty list therefore proves the ant actually reaches that square.

For coordinates (4X+r,4Y+s) with residues 0 through 3, cap each of X, Y, X+Y and X−Y to the interval [−7,7]. These four keys select one of 449 rows. A residue pair selects a list of events in that row. Times have the form a+bX+cY+dX²+eY². A separate partition by signs, magnitude order, smaller magnitude and gap handles all integer coordinates. Each magnitude parameter is either 0 through 7 or 8 plus an arbitrary natural number. This yields 10,368 symbolic cases, with overlaps at boundaries. Lean proves the partition exhaustive, checks stability of the keys at the required points, compares polynomial coefficients and proves the required inequalities. The sampled walk used by atlas.py only proposes formulas.

## Other ways to check

Open Fourteen-Squares.html in a browser to replay up to 72,000 moves or query any integer coordinate up to 80 input characters per axis. Click a square or type its coordinates. The lookup evaluates the embedded formulas with BigInt. Its JavaScript implementation is outside the Lean proof. The viewer needs no server.

For a second mathematical argument read TurnWords.md and run the following with Python 3.9 or later.

    python3 check14.py

This verifies the three covering walks in order B, C, A using a decomposition into expanding double laps. It uses no Lean chart. Its finite reduction checks 126,736 coordinate representatives per board. The code and the formal proof were produced within the same AI project.

The combined test checks file digests, compares the coordinates and tables, regenerates the four charts, runs Lean and checks the three turn-word arguments. Allow several minutes. A Python-only mode skips Lean. The optional all suite also runs the separate C++17 exclusion study.

    python3 verify.py
    python3 verify.py --suite python
    python3 verify.py --suite all

For a compiler outside PATH use the option --lean /absolute/path/to/lean. The script compares dependency logs with Lean 4.19.0. A different release can change those logs. SHA256SUMS records local file integrity, without providing a third-party timestamp.

## How the boards were found

The search began with the previously verified [15-mark covering start](https://github.com/LiftoffLumberjack/langtons-ant-verification) by “Not a chance” and a friend. A separate computer-assisted argument in exclusions/PairProof.md rules out every 14-mark board retaining at least 13 of those marks, with no restriction on how far away the other mark is. This exclusion uses two C++ checks and is outside Lean.

The successful construction modifies [offroad-ant’s 11-square examples](https://github.com/gtjmpaamgdgtpdj/langton-ant-97#eleven-black-squares). Board A builds on Langton11_15, B on Langton11_12 and C on Langton11_13. In each case remove (0,6), add (−4,8), (2,9), (−2,8), then add (−12,−1) for A and B or (−13,−7) for C.

The three original starts left the same three observed gaps in a finite simulation. A western addition fixed one gap. For the other two, the search varied the northern marks and retained paths crossing a chosen boundary at the expected positions and headings. One candidate filled the gaps even though some colors beyond that boundary differed from the old trajectory. Following the changed spiral instead of requiring it to rejoin the old one led to the new examples. The Lean proof checks the resulting boards from the initial state and needs no assumptions about this search or the source boards.

The chart proof and turn-word method adapt the earlier [preprint](https://projectdiderot.com/papers/81a84fab-8908-4a5d-8168-65761587f607) and its MIT-licensed verification code. The question about fewer than 15 marks arose in the [Langton’s ant discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8108958422). The accompanying code carries the MIT license in LICENSE.
