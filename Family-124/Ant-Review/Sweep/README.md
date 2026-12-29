# A density-one escape theorem for one more black square

Research notes and executable checks for Payden Miller’s Langton’s ant project, developed with OpenAI Codex.

**Result.** Start with the eleven black squares below. Adding a twelfth at a uniformly chosen open position in a centered square produces a permanent highway with probability tending to one as the square grows. Every possible complete cover is confined to the [24,933 listed rays](rays.txt). No candidate lies on either coordinate axis or either main diagonal. The absolute minimum number of marks required for complete coverage remains open.

## The experiment

The ant starts at (0,0) facing north, with positive x east and positive y north. On each turn it reads the current site, turns right on white or left on black, flips the color, and moves forward. The first read is at time zero. Complete coverage means visiting every lattice site at least once. Let S be the following eleven initially black sites.

    (-3,-2) (-4,-2) (-5,-1) (-3, 1) (-9,-6)
    (-8,-7) (-7,-8) (-6,-7) (-6,-6) ( 4, 1)
    ( 0, 6)

The original walk visits every site except (−3,3) and (−2,9). The question is whether some single mark q outside S repairs both omissions while retaining complete coverage everywhere else. A permanent highway repeats a translated 104-step block and therefore misses infinitely many sites.

## What the proof establishes

[Proof.md](Proof.md) gives the argument, the counts and the scope of the conclusion. The proof settles all 128 main families when both parameters reach their stated thresholds. That raises the lower bound on the limiting highway fraction from 1,769/2,048 to exactly one. There are still infinitely many additions giving a different outcome. For example, [eight arithmetic progressions](Single.md) leave exactly the same two holes.

At radius R the number of non-highway placements grows on the order of R, while the number of placements grows on the order of R². At radius one million the finite formulas already exclude at least **3,993,963,526,522 of 4,000,003,999,990** choices, about 99.849%. This follows by counting disjoint proved sets. It does not require simulating trillions of walks.

[Network.md](Network.md) explains 388 two-parameter checks and the eastward cases. The expanding sweeps are treated in [Triangle.md](Triangle.md), [Return.md](Return.md), [Split.md](Split.md) and [Axes.md](Axes.md). [Half.md](Half.md) closes the last large-parameter branch of family 124. [Previous.md](Previous.md) describes the earlier results used here.

## Consequence for the minimum

Let M be the first ten marks in the displayed list. By the [previous reduction](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/b7f3c659da31f49d35dc6d8c4f6fb1b0a6729f94/Bounds/Early.md), any cover that retains M and uses at most twelve marks must be exactly S plus one additional site q. Every such q must be outside [−640,640]², off the four lines above, and on a ray in the list. In particular it must satisfy at least one of the following.

* One coordinate has absolute value at most 772.
* The absolute values of the two coordinates differ by at most 1,385.

Thus the minimum is **exactly thirteen** in the class retaining M and allowing extra marks only off the listed rays. The [existing thirteen-mark cover](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen) qualifies. Its last three sites are (−4,8), (2,9) and (−2,8). No claim of a general thirteen-mark lower bound follows.

## An independent billion-turn check

For q = (3999,−8028), L = 1000 and H = 1001. The ant first reads q at time 1,031,196,049. The formula in [Half.md](Half.md) predicts that the first pose with permanent 104-step southwest translation is exactly 10,650,173 turns later. [Timing.cpp](Timing.cpp) constructs the initial twelve-mark board and simulates from time zero. It verifies the pose (−8043,123), facing north, at time **1,041,846,222**. It checks that the preceding pose fails, the next two blocks translate correctly, and the forward-ray colors force all later blocks. See [timing.txt](timing.txt).

## Using the archive

From this directory run the following commands with Python 3.9 or later and assertions enabled. The location query is self-contained and uses the proved tables.

    python3 -B Query.py 3999 -8028
    python3 -B Query.py 652 0
    python3 -B Query.py -641 623
    python3 -B Complete.py --check

An unresolved response means these tests give no verdict. It is not a successful cover. [limits.txt](limits.txt) lists sufficient L and H thresholds by family. [complete.txt](complete.txt) gives the finite counts. [rays.txt](rays.txt) lists family, x, y, dx, dy. A row represents (x+k dx,y+k dy) for all integers k ≥ 0. Some of those individual members are already excluded. The previous Assess.py and remaining.txt represent the earlier stage only.

| Command | Checks |
|---|---|
| `python3 -B verify.py --quick` | Hashes, saved totals, family coverage, all ray anchors, sweep tables and examples. No C++ is run. |
| `python3 -B verify.py --new` | Also compiles and replays all new certificates and the timing test, taking the inherited results as inputs. |
| `python3 -B verify.py` | Also checks the earlier unbounded results and finite receipts. |
| `python3 -B verify.py --full` | Also repeats the large finite highway search and the earlier 11/128 check. |

The replay modes require a C++17 compiler. The default is c++, selectable through CXX. Allow several minutes for the proof programs, and considerably longer for the optional radius-640 exhaustive replay. No third-party Python packages or network calls are required. Run the code with its accompanying notes. The inductive extensions to arbitrary integers are mathematical arguments, and the checks operate on finite data.

These are computer-assisted results without a new proof-assistant formalization or external peer review. The archive has not been submitted for publication. The remaining research problem is to classify the surviving one-parameter rays, or find a repair on one of them.
