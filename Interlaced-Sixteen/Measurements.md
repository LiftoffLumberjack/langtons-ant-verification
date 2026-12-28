# Comparing turns 32 steps apart

**Finite experiment only.** The proof uses the spatial distribution of sites with nine visits. A second suggestion in [the discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8159671176) was to identify the starts by counting successive matches with the turn 32 steps later.

For each n from 0 through 99, the program simulates 7,000,000 turns. Write a match at t if the read at t agrees with the read at t−32. A run is a maximal string of matches. Retain only runs whose two bracketing mismatches both lie in the interval 3,000,000 ≤ t < 7,000,000. Report lengths above 11 that occur at least 15 times. The thresholds are exploratory choices to isolate the repeated lengths from short common motifs and the increasing lengths of the walls.

Let w = 38 + 2n. These formulas match every retained length for n = 2 through 99. Each of those 98 starts has precisely two qualifying lengths in the window.

| Condition | Shorter length | Longer length |
| --- | --- | --- |
| w divisible by 4 | 8w − 313 | 8w − 309 |
| w congruent to 2 modulo 4 | 8w − 316 | 8w − 306 |

The first published member gives 135 and 139. Its suggested twin gives 148 and 158. Increasing w by four adds 32 to each value in the same row. For n = 0 and n = 1 no lengths pass the reporting thresholds. This method has yet to distinguish those two cases. Under the stated filter, the results for the other 98 are pairwise distinct.

This is an observation in a finite window. Establishing recurrence, ruling out other recurring lengths and handling the two short initial configurations would require more work. The theorem about the agreement of **adjacent** turns in Relative.lean is independent of this experiment.

Run `sh tools/lag32.sh` from the package directory to reproduce [runs.csv](runs.csv). Each row gives w, n and the lengths and frequencies. Blank entries mean the filter found no qualifying run length.

## Neighboring starts

For each published index i from 0 through 40, translate the added triple by each of the 16 pairs (a,b) with coordinates from 0 through 3. Also try the three deletions of one added square in the original placement. This gives 779 tests.

| Test | Number | Verified outcome |
| --- | ---: | --- |
| (0,0) and (2,2) | 82 | First added square is reached at the predicted time, facing north. The Lean theorem separately proves coverage. |
| Remaining 14 translations | 574 | Permanent period-104 highway |
| Delete one of the original three | 123 | Permanent period-104 highway |

The highway results are computer-assisted, outside Lean. They apply to the listed finite set of starting boards. For each, the future statement is exact. At a time t the checker finds a 104-step block whose final pose has the same heading and a diagonal displacement D of two units on each axis. Call the board before the block B and the board after it C. For every square p read during the block and integer k ≥ 0 it checks

    B(p + kD) = C(p + (k+1)D).

The checker recovers B by undoing the block's toggles. Both boards are white beyond the recorded bounding square. Each ray starts inside that square and cannot reenter once it leaves, so the entire test is finite. The equality at k = 0 lets the ant repeat the translated block, including any repeated reads. The other equalities persist under the same translated toggles, giving the claim by induction. Such a walk stays in a strip and cannot cover the plane.

From the package root, reproduce [controls.csv](controls.csv) with the following commands.

```sh
c++ -O3 -std=c++17 tools/controls.cpp -o controls
./controls | diff - controls.csv
```

Time is zero-based. In a highway row it is a sufficient start time, possibly later than necessary. The last two entries are the displacement per block. For a deletion, 1, 2 and 3 index the extra squares in increasing x order. No prediction for all other placements is assumed.
