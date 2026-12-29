# Equal futures for distinct 16-square covers of Langton’s ant

28 December 2026 · Lean 4.37.1 and Std · [Two results about late observations](../README.md)

Payden Miller initiated this project. OpenAI Codex developed the proof, code and exposition. Independent review remains open.

**For every positive integer m there are m different initial boards, each with exactly sixteen black squares, whose ants cover the entire plane and eventually agree at every absolute move number.** Each ant visits each site at least once and at most twelve times. Both bounds occur on every board. From the common cutoff onward the observer can know the time, position, incoming heading, color read and turn at every step and still cannot identify the starting board.

Open [Ant-Same-Time.html](Ant-Same-Time.html) offline to step through two examples. The viewer simulates from the start. The main Lean declarations are [Result.lean](Result.lean), especially `Sync.arbitrary`, `Sync.many` and `Sync.exact_turn_cutoff`. See [Proof.md](Proof.md) for the mathematical argument and [Verification.md](Verification.md) to check the proof.

## An explicit collection

Time t means that t moves are complete, just before the next read. Start at (0,0) facing north, with east and north positive. At each step turn right on white or left on black, flip the square and move one unit. Begin with these thirteen black squares.

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7) (-7,-8)
    (-6,-7) (-6,-6) (4,1) (-4,8) (2,9) (-2,8)

Choose nonnegative integers i,j and two bits e,r. Set

    x = 24 + 4i + 2e + r
    y = 52 + 4i + 4j + 2e

Add (x,y), (x,y+1) and (x+1,y+1) at time zero. Everything else is white.

The triangular collection at level n takes all i+j ≤ n and both choices of each bit. It has exactly 2(n+1)(n+2) distinct boards. Their additions lie within the centered square of radius 55+4n. Their first common cutoff, even if one records only turns, is

    T(n) = 55,209 + 7,592n + 256n².

The equality means that all turn records agree from T(n) on and at least two disagree at T(n)−1. The formula describes this particular collection. It does not optimize over all possible sets of starts.

| Level n | Distinct boards | Radius bound | First common cutoff |
| ---: | ---: | ---: | ---: |
| 0 | 4 | 55 | 55,209 |
| 1 | 12 | 59 | 63,057 |
| 5 | 84 | 75 | 99,569 |
| 8 | 180 | 87 | 132,329 |
| 21 | 1,012 | 139 | 327,537 |
| 70 | 10,224 | 335 | 1,841,049 |
| 100 | 20,604 | 455 | 3,374,409 |

For instance i = 2, j = 6 and e = 0 give anchors (32,84) and (33,84). The latter rejoins at 126,532 and the former at 126,533. After 126,533 moves both are at (33,84) facing west. All later moves agree with each other and the unmodified thirteen-square walk.

## What the observer loses

* **Movement.** Every pair in the infinite family eventually has identical movements, with no shift of the clock or the grid. The first different turn for each modified walk occurs exactly seven moves before its rejoin time. Its last different turn is one move before rejoining.
* **Colors.** Each modified board keeps exactly three color differences from the reference forever after its rejoin time. They lie on cells the ants never revisit. Two distinct starts that have rejoined still differ somewhere in color. A snapshot of the full board and ant determines the past by reversibility.
* **Starting time.** The common cutoff depends on the size of the collection. There is no fixed finite T at which infinitely many different covering boards can begin the very same turn sequence. In fact at most 2^T can do so, even allowing different starting counts of black squares and keeping the initial ant pose fixed.
* **Entire record.** If recording begins at move zero, the turns of any covering walk determine its initial board. The first visit to a square reveals its original color.

This complements the [five-occurrence proof](../Five-Starts/README.md) that decodes a member of a *different* family from five sufficiently late occurrences of an eight-turn word. Its extra squares have relative offsets (0,0), (1,2), (5,5). The result here uses (0,0), (0,1), (1,1). A decoder guaranteed only for the first family has no obligation to distinguish the second.

## Origin of the construction

The original 13-mark start was derived from offroad-ant’s Langton11_15. The local L-shaped choices came from the project's survey of all three-square additions in a 10 × 10 region. The infinite argument here uses the [existing 13-square kernel certificate](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/47e00a2fb5e28f385fc1a156ed9de21a2cede631/Thirteen-Kernel). All required Lean sources are included. The proof does not rely on the survey, viewer, precomputed trajectories, or generator correctness.

Related research on persistent and temporary changes in spirals includes [Maren Ellwood’s wall memory](https://github.com/hggy6frdch-hue/langton-wall-memory) and [Aether-254’s wall constructions](https://github.com/Aether-254/langtonsant/tree/main/research/spiral-joints). We make no priority claim. The statement here specifically combines sixteen initial marks, full coverage, a shared absolute clock, a sharp cutoff for the displayed collections, and an exact description of the residual differences.

The code and notes in this package are distributed under [the MIT license](LICENSE).
