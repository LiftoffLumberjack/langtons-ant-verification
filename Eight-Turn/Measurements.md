# Comparing turns 32 steps apart

**Finite experiment only.** The proof of coverage and distinction in [Proof.md](Proof.md) uses visit counts. The separate [eight-turn theorem](Word.md) identifies every member, including the first two members missed by the filter here. A second suggestion in [the discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8159671176) was to identify the starts by counting successive matches with the turn 32 steps later.

For each n from 0 through 99, the program simulates 7,000,000 turns. Write a match at t if the read at t agrees with the read at t−32. A run is a maximal string of matches. Retain only runs whose two bracketing mismatches both lie in the interval 3,000,000 ≤ t < 7,000,000. Report lengths above 11 that occur at least 15 times. The thresholds are exploratory choices to isolate the repeated lengths from short common motifs and the increasing lengths of the walls.

Let w = 38 + 2n. These formulas match every retained length for n = 2 through 99. Each of those 98 starts has precisely two qualifying lengths in the window.

| Condition | Shorter length | Longer length |
| --- | --- | --- |
| w divisible by 4 | 8w − 313 | 8w − 309 |
| w congruent to 2 modulo 4 | 8w − 316 | 8w − 306 |

The first published member gives 135 and 139. Its suggested twin gives 148 and 158. Increasing w by four adds 32 to each value in the same row. For n = 0 and n = 1 no lengths pass the reporting thresholds. This method has yet to distinguish those two cases. Under the stated filter, the results for the other 98 are pairwise distinct.

This is an observation in a finite window. Establishing recurrence, ruling out other recurring lengths and handling the two short initial configurations would require more work. The theorem about the agreement of **adjacent** turns in Relative.lean is independent of this experiment.

Run `sh tools/lag32.sh` from the package directory to reproduce [runs.csv](runs.csv). Each row gives w, n and the lengths and frequencies. Blank entries mean the filter found no qualifying run length.
