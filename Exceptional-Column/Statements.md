# Three covering heights on the column x = −5

Start at the origin facing north. Turn right on white and left on black, flip the current site and move one unit. East and north increase the coordinates. Use these thirteen black sites and the three additions shown below. All other sites start white.

    (−3,−2) (−4,−2) (−5,−1) (−3,1) (−9,−6) (−8,−7) (−7,−8)
    (−6,−7) (−6,−6) (4,1) (−4,8) (2,9) (−2,8)

    (−5,y) (−4,y+2) (0,y+5)

For **every integer y**, a site listed twice is black once. This happens at y = −4, −1 and 6. All three of those walks escape.

## Classification

The ant visits every lattice site if and only if **y is 10, 22 or 38**. Each of these walks visits (−8,−5) exactly once and has no positive eventual turn period.

| y | Maximum visits to a site | A site attaining it | Time at the common observation |
|---:|---:|---|---:|
| 10 | 16 | (−2,13) | 48,695 |
| 22 | 23 | (5,7) | 50,243 |
| 38 | 23 | (−2,42) | 50,455 |

At these three times the ant reads black at (6,49) facing east. Add any common nonnegative number of moves to the three times. The positions, headings and read colors still agree. The clocks have different offsets. Equality of the entire boards is not asserted. The first pair, 10 and 22, already agrees from times 24,471 and 26,019.

For every other height the walk eventually translates by a fixed vector (±2,±2) every 104 moves, preserving heading and read color. Its positive eventual turn periods are exactly the positive multiples of 104.

## Where to check

All names are in the namespace `Earlier.Column` unless qualified.

- [Column.lean](Column.lean) contains `explicit_column`, `complete`, `highway_cases`, `exact_periods`, `visits` and `classify_correct`.
- [ColClassification.lean](ColClassification.lean) combines [finite_escape](FnResult.lean) and [all_tails](ColAll.lean) through `assemble`. The two obligations cover 1,536 individual escapes and 36 infinite progressions.
- [CvAligned.lean](CvAligned.lean) proves `common_future`, `common_pose` and the three earliest pairwise alignments. [CvCore.lean](CvCore.lean) defines the sharp bounds.
- [ColumnAudit.lean](ColumnAudit.lean) lists the declarations for the dependency audit. Run `sh replay.sh` from this directory with Lean 4.19.0, its standard library and headers, a C compiler, unzip and a POSIX shell. The finite checks use native_decide and trust Lean.ofReduceBool.

This result leaves the unrestricted placement problem open. It makes no claim about the earliest highway onset or temporary repetitions.
