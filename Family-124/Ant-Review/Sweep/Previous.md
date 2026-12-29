> This is the previous report. See [README.md](README.md) for the combined result.
# How far away could the twelfth square be?

Research notes and executable checks for Payden Miller’s Langton’s ant project, developed with OpenAI Codex. The absolute minimum remains open.

## Result

Start at (0,0) facing north. Turn right on white and left on black, flip, then move one unit. East and north are positive. Complete coverage means that every site of the infinite integer lattice is visited at least once. Only the initial marks are constrained. The ant can walk anywhere for unlimited time.

Keep the following ten reference marks, called M.

    (-3,-2) (-4,-2) (-5,-1) (-3, 1) (-9,-6)
    (-8,-7) (-7,-8) (-6,-7) (-6,-6) ( 4, 1)

**The minimum is exactly thirteen if M is required and every other initial mark lies inside the square [−640,640]² or anywhere on the lines y = x and y = −x.** This includes any mixture of those locations.

The upper bound is the [existing covering construction](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen) W, namely M plus (−4,8), (2,9) and (−2,8). For the lower bound, the [previous reduction](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/b7f3c659da31f49d35dc6d8c4f6fb1b0a6729f94/Bounds/Early.md) forces any cover containing M with at most twelve marks to be S plus one point q, where S is M plus (0,6). These two earlier results are inputs to this corollary. The present package studies S plus q. It proves the square and diagonal exclusions separately.

Without the location restriction, any such q must be off both diagonals and outside that square. The ant must make at least 6,495,665 turns agreeing with S. The first read outside is at (−641,632), facing west, at time 6,495,665 with the first read numbered zero. See [Departure.py](Departure.py) and [its output](departure.txt). That particular addition also fails by the diagonal strip test. The time is a lower bound, with no claim of sharpness.

## What was checked

| Set of additional sites q outside S | Conclusion | Proof |
|---|---|---|
| Entire square [−640,640]² | 1,639,680 permanent highways and 1,270 walks missing exactly the same two sites as S. These exhaust 1,640,950 choices. | [Inner box](Single.md), [outer annuli](Annulus.md), [counts](through640.txt) |
| Both infinite main diagonals | Every addition fails. Only (−3,3) avoids a highway. | [Diagonal proof](RingProof.md) |
| Within 16 of the diagonals, measured by the difference of absolute coordinates | At least 597/704 of these placements fail in the limit in centered squares. | [Strip counts](RingCounts.txt) |
| Whole lattice | The lower asymptotic density of proven permanent highways is at least 1,769/2,048, about 86.38%. | [First reads](FirstReads.md), [growth proof](Growth.md), [triangular scan](Jump.md) |
| Square of radius one million | At least 3,450,317,133,204 of 4,000,003,999,990 additions are excluded by a disjoint count. | [Counting argument](Counting.md), [table](census.txt) |

S misses precisely (−3,3) and (−2,9), as shown in [TurnWords.md](TurnWords.md). In the finite square at least 866,676 of the highway walks visit both of those sites before the check ends. Fixing the two original omissions can still leave infinitely many new ones. A highway certificate proves that a block of 104 steps keeps repeating with a two-cell displacement along each axis, so after a finite prefix the ant stays in a strip forever. No conclusion here rests on the absence of coverage by a deadline.

The density statements concern the positions of a single added mark on S. They cannot be applied to arbitrary twelve-mark sets. The older [11/128 estimate](Density.md) is a proved lower bound for the same S experiment and is superseded by [Growth.md](Growth.md). A different experiment, such as adding to a different initial board, has its own denominator. Do not add percentages across these tests.

## Reproduction

Use Python 3.9 or later and a C++17 compiler such as Clang or GCC. Leave assertions enabled. Run these commands in the directory containing this file. No network access or third-party Python packages are needed.

    python3 -B previous.py
    python3 -B previous.py --full

The first command checks file integrity, replays the infinite-family certificates, verifies the first-read partition, checks the finite counts and exceptions, and independently simulates three individual placements. It uses the stored receipts for the large highway search. The second command also recompiles and repeats that entire search and checks the earlier 11/128 argument. Allow several minutes for the first command and substantially longer for a full run. The outer annuli alone entail 221,331,847,168 simulated post-contact moves. An alternative compiler can be chosen with the CXX environment variable. The mathematical extensions from finite checks to infinite walks are explained in the proofs. These are computer-assisted arguments without a proof-assistant formalization or peer review of the new claims.

## Test a location

    python3 -B Assess.py 3999 -8024
    python3 -B Assess.py 3999 -8028
    python3 -B Assess.py 50000 50000
    python3 -B Census.py 1000000
    python3 -B Assess.py

The first example is proved by the triangular scan. The second lies in a class left open by that argument. A separate direct replay rules out this particular point. The third uses a diagonal. The fourth counts provable exclusions at the requested radius. The last prints the [remaining classes](remaining.txt) of the main two-parameter proof. The location checker uses the verified tables. An unresolved answer makes no prediction.

To test one point independently, compile and run the direct simulator. An optional third argument sets the move limit, defaulting to three billion.

    c++ -O3 -std=c++17 Probe.cpp -o probe
    ./probe 3999 -8028

[Probe.cpp](Probe.cpp) builds the twelve-square board at time zero. Its checks use the same forward-ray identity proved in [Single.md](Single.md). It reconstructs the earlier color by counting occurrences in the last 104 reads. A site farther than 104 in the horizontal coordinate from one of those reads cannot be in the block. Every 512 moves it checks a margin exceeding the largest possible coordinate change of 256, keeping the outermost layers white. The program reports success only on a permanent highway. A time or space limit leaves the point undecided. [Three example receipts](probe.txt) record the first read and a verified block, which need not be the earliest possible one.

## Remaining work

For L and H at least 144 the main proofs cover all residue pairs for 98 of 128 families and some for another 23. Seven families have no such uniform proof yet. Their labels are 20, 35, 43, 57, 76, 81 and 89. In total 279 of 2,048 classes remain outside the count. These are infinite sets of choices. Smaller parameters and the 8,720 one-parameter rays in the first-read partition also need separate treatment where other tests do not apply. A lower-density result alone cannot settle the minimum, even if it reaches 100%.

One concrete next target is family 124, where q = (4L−1, −4(L+H)−24). For L,H at least 144 the unclassified pairs here have L divisible by four and H odd. The case (1000,1001) is the second test above. A proof for this entire progression would close the large-parameter part of family 124.
