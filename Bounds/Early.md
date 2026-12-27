# A forced eleventh square and 250,289 forced turns

Let M be the first ten black sites of the thirteen-square start W, listed in [Last.md](Last.md). Start at the origin facing north. **Require only the presence of those ten marks.** Other sites may have any initial colors subject to a total of at most twelve black squares. There is no assumption about when or whether any of the ten are encountered.

**Necessary condition for complete coverage.** The board would have to be exactly

$$
M\cup\{(0,6),q\},\qquad \max(|q_x|,|q_y|)>128.
$$

Consequently its first 250,289 turns must agree with the eleven-mark walk S = M ∪ {(0,6)}. This reduction leaves the unrestricted distant location q open. S itself misses exactly (−3,3) and (−2,9). These missing sites must both be visited after the change, together with every other site still missing. There is no assertion that a suitable q exists.

## Splitting the cases

1. If the first 1,232 turns agree with W, the [fixed-opening proof](Extension.md) already excludes the board. This covers arbitrarily distant contacts and contacts that never happen.
2. Otherwise follow M alone up to the first read of an additional mark. The first change must be on a previously unread, initially white square of M at time 0 through 1,231. The walk on M agrees with W on this interval. If neither extra mark is (0,6), this gives exactly 316 candidate sites for the first change. We eliminate all of these below.
3. The remaining branch contains (0,6). The exact visit check for [S](Poses.md) excludes S alone. The [single-addition proof](Single.md) excludes every one of the 66,038 choices of the other mark inside [−128,128]² outside S. Some infinite families beyond the box are excluded as well, as in [Density.md](Density.md).

On S, the read of (0,6) is at time 804 and the first read of (4,1) is at 1,215. Its first read outside the square is (−129,120) at time 250,289, as directly verified in [compare.py](compare.py). A mark outside cannot change an earlier read. The forced turns are those at times zero through 250,288 inclusive. This is a different opening from W.

## Eliminating case 2

    c++ -O3 -std=c++17 Early.cpp -o Early
    ./Early > early.out
    cmp Early.txt early.out
    python3 -B compare.py

The outer walk keeps a set of previously read sites and a changing set of black sites. On a first read the current color is the original one. Discard the ten original black sites, old sites and the special site (0,6), which is checked at time 804. Test the remaining 316 branches.

For each first change A, the checker proves a highway for M ∪ {A} with repeating first reads by comparing both half-planes as in [Bands.md](Bands.md). This handles no second change. Otherwise, insert the other mark B just before its first read on that branch. It must be a fresh, originally white site after A. Exclude (0,6) as above. In contrast to [Last.md](Last.md), some of M may still be unread. The ray check explicitly includes every initial mark in its support bounds.

Extend the certified block by 80 periods and take a reference period beyond that. All its sites are checked to be ahead of the original support, the certified prefix and block, and (0,6). For each of the 22 fresh phases, the code checks an initially empty band of width four with matching crossings. Its insertion moves B only, leaving all other marks and the starting pose fixed. The exterior tail check and the [band proof](Bands.md) cover every positive shift. This proves the claim even with unbounded delay between A and B.

[Early.txt](Early.txt) records 796,830 second-contact tests, including 6,952 unbounded families. This part of the result uses C++ and mathematical arguments. The Lean proof for deletions covers a separate statement.
