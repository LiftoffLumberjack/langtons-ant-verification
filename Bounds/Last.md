# Conditional minimum for replacements of the last three marks

Use the standard ant at the origin facing north, taking east and north positive. At each read, starting at time zero, turn right on white and left on black, flip the square and step forward.

Consider starts agreeing with the covering 13-mark board in their first 1,232 turns (times 0 through 1,231). This forces exactly the following initially black squares among the squares read during those turns.

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6)
    (-8,-7) (-7,-8) (-6,-7) (-6,-6) (4,1)

Suppose that if any extra marks are present, the ant reads at least one of them by time 6,500. There is no requirement on the time of any subsequent contact, nor any box restriction.

**Within this class, the minimum for complete coverage is 13.** The known covering start qualifies. Its three other initial marks are first read at 1,296, 1,975 and 2,924. The upper bound is proved separately. Here we certify every board with this opening and at most two further marks under the first-contact condition.

## Reproduction

    c++ -O3 -std=c++17 Last.cpp -o Last
    ./Last

This C++ computation is independent of Lean. Its output is in Last.txt. A successful run checks all 729 possible first contacts, followed by 1,246,649 second-contact tests. Of these, 16,038 represent infinite families. Every case produces a permanent highway with translation by two units in each coordinate every 104 steps. The finite prefix and repeated translates of a finite block miss infinitely many points.

## Exhaustive proof

Identical turns determine the visited positions, and each first read determines the initial color. The ten marks listed above have first reads at 21, 24, 26, 102, 165, 171, 197, 199, 200 and 1,231. Follow this ten-mark board without further additions. Any extra marks are invisible until first read. A first contact must be on a fresh site of the ten-mark walk at a time from 1,232 through 6,500 inclusive. Test each such site as the eleventh initial mark.

The checker certifies permanent highways for the original ten-mark board and for all 729 eleven-mark alternatives. The latter certificates compare both the color pattern and the set of visited cells in the forward half-plane, so all future fresh positions repeat by translation too.

For each eleven-mark board, enumerate all fresh cells after its eleventh contact through 36 extra highway blocks and one reference block. An additional mark that is never read leaves this escaping walk unchanged. A mark first encountered in this finite portion is tested directly by inserting it just before its first read. In the reference block, the 22 fresh positions in addition represent all still later possibilities by translation. The checker duplicates a four-level band in the perturbed trajectory to cover every such translated placement.

The justification is the highway and band argument in [Bands.md](Bands.md). Replace its baseline of three points by all eleven, and its fourth point by the twelfth. No reduction to the three-mark theorem is used here. The lower cut is beyond the origin and every one of the eleven baseline marks. The upper cut is at or below the twelfth. Matching ordered crossings guarantee that duplicating this initially white band shifts just the twelfth mark and preserves the certified escape. Post-contact directions can differ from the baseline direction.

The ray check for a twelve-mark walk adds one shortcut. All twelve marks have been read by the test time. Every possibly black cell therefore belongs to the finite trace. The flattened array index is strictly monotone along each tested ray. Once past the extreme indices of the trace in the direction of travel, both compared cells are white. Boundary checks prevent wrapping. A failed certificate or resource limit causes the computation to stop with a nonzero exit.
