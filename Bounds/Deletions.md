# No twelve-square cover can share eleven squares with this witness

Assume the starting pose is fixed at the origin facing north. Denote the thirteen initially black squares of the known solution by W, in the order in the last line of [boards.txt](boards.txt). Use the classical rules in the main note.

**Theorem.** Every proper subset of W yields a permanent highway. More strongly, for every 11-element subset S of W and every lattice point q outside S, the board S ∪ {q} yields a permanent highway. The position of q is unrestricted, and the trajectory may differ from the reference walk from its first move onward.

Thus a twelve-square solution must omit at least three of the original thirteen squares and include at least two squares outside W. In particular, moving just one of the survivors of a single deletion cannot work. The same obstruction applies if such a configuration occurs at a later time, with the ant's current position and direction normalized to the origin and north. A finite prefix cannot fill the infinitely many omissions of a highway.

## Verification

    c++ -std=c++17 -O3 Deletions.cpp -o Deletions
    ./Deletions 50 > repeat.txt
    cmp Deletions.txt repeat.txt

A successful run certifies 8,100 subsets of sizes zero through ten directly. There are 78 possible eleven-element subsets. For them the checker verifies the 78 baselines and 144,148 single-addition tests, including 1,716 unbounded families. The counts refer to tests. A board obtained in multiple ways need not be distinct each time.

## Proof

The mask runs over the subsets of W, with the least significant bit corresponding to the first mark. For each baseline with up to eleven marks the checker uses the color and visit-set half-plane certificate of [Bands.md](Bands.md). The baseline eventually repeats a 104-step block translated by v = (2s,2t), where s,t are signs. To check this the verifier uses the coordinate u = sx+ty. It compares the colors and the sets of previously read points in the half-planes beginning at the minimum u of the block before the repetition and four levels higher afterward. The heading repeats. By translation induction the locations of future first visits repeat with the same drift. This argument allows any original mark to remain unread.

For each of the 78 eleven-element subsets run through 50 more complete periods and one reference period. At each fresh square q that is initially white, insert the new black mark just before its first read. No earlier turn changes. The special case of q never reached leaves the baseline highway unchanged. For each inserted mark the code checks equality of the two colorings on all translated future read rays as in [Single.md](Single.md). All twelve initial positions enter the bounds even when some earlier marks have yet to be encountered. No unsuccessful test may be counted. The finite resource bounds cause termination with an error if exhausted.

The final reference period lies beyond every seed point, as checked by the start score and the bound of one unit of change per step. It has exactly 22 first visits. These represent all later possibilities q+jv, j ≥ 0. For each of these trials pump checks matching ordered crossing lists at levels k and k+4 of u. The origin and eleven initial marks lie below k, while q has score at least k+4. The final highway block lies entirely on an exterior side of both cuts, with drift pointing outwards or parallel. Thus no future crossing is omitted. The band insertion argument in [Bands.md](Bands.md) applies repeatedly. The only initial mark shifted is q, proving escape for the whole family.

Every twelve-element subset is included by restoring one of the two removed marks. Together with the direct tests this proves the result for all 8,191 proper subsets and the stronger replacement statement.
