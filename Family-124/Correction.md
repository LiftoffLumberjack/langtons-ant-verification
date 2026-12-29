# Earlier eleven-square study, correction and additional checks

These materials audit a separate, earlier study. The inventory comparison and new finite runs do not use this scan. Some inherited infinite exclusions do. For reproducibility, `Ant-Review.zip` is an unmodified copy of the earlier package, including the wording corrected here. Its SHA-256 digest is `65a02355e09bcd51942626cdba4baed1b4e26260b6ac1c177a4decf5416b6a95`.

## Correction to Sweep/Jump.md

In the section “The full scan”, the instruction to keep the first occurrence is correct. The subsequent description of the initial black mask P incorrectly keeps some upper black entries from later sweeps. At M = 16, for example, column 12 at heights 5,6,7,8 starts white. The sweep at X = 16 turns these sites black before the sweep at X = 12 reads them.

For the full scan set m = 8. For the truncated variant ending in column 16 set m = 16. The corrected P is the union of the following sets.

* For each X = M, M−4, …, m+4, include (X−4,0) and (X−1,0).
* For every such X, also include (X,X) plus each offset (−3,−7), (−3,−5), (−3,−4), (−2,−3), (−1,−3).
* Include (M,y) for 2 ≤ y ≤ M−4.

Indeed the preceding sweep at X+4 reads column X at heights 1 through X−4. In the four sites at heights X−7 through X−4 its first reads require white and its final output is black. The next sweep’s black entries at those sites are internal to the scan. Only the initial column keeps the four upper entries. The same overlap argument applies up to the last retained sweep. The description of Q uses last occurrences and needs no corresponding change.

This correction preserves the insertion argument. The two bottom sites form horizontal stride-four rows. The five offset classes form stride-four diagonals in the tied region. Removing the four spurious diagonal classes leaves only the outer column contribution at x = M, with its upper endpoint moving with M. The lower endpoint stays at height two. The existing representative checks use actual reads. When reading the included earlier argument, apply this corrected mask throughout.

