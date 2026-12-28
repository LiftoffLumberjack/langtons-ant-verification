# When the two walks first split

Two walks can agree for as long as you like, even though they will disagree infinitely often after any cuts. The agreement length has an exact formula.

Number the extended family from n = 0. Set w = 38 + 2n. The number of turns shared by board n and **any** board with a larger index is

    T(w) = 16w² + 994w + 15028 + 16(w mod 4).

Time zero is the first read. At time T(w) the two ants are at (w−26,w+28), facing north. The earlier member reads its first added black square and turns west. The other reads a white square and turns east. The two histories up to this moment have the same positions, headings and counts of visits at every square. Their initial colors differ.

| Earlier board | w | Shared turns | Point of departure |
| --- | ---: | ---: | --- |
| First extended member | 38 | 75,936 | (12,66) |
| First published member | 56 | 120,868 | (30,84) |
| First twin | 58 | 126,536 | (32,86) |
| Second published member | 60 | 132,268 | (34,88) |

In the published indexing i ≥ 0, the original board and its twin agree for 256i² + 11144i + 120868 turns. The twin and the next original board agree for 256i² + 11400i + 126536 turns.

## Proof

1. Apply the two verified visit tables to the three marked positions. For each table use z = 10, 11, 12, 13 and z = 14 + u with arbitrary u ≥ 0. Check that the table key is constant in each case. Every predicted visit at any of the three positions is at or after T. At the first position one entry is exactly at T, with heading north and a black read. The unrestricted case checks polynomial coefficients, so this step has no sampling assumption.
2. The validity theorem for a table supplies a listed entry at every time and shows that each listed entry occurs. This proves the first-contact statement. Induction on time shows that until first contact the ant follows the unmodified 13-square walk. The unmodified walk reads white there since the site is outside its initial marks and has no earlier visit.
3. T increases strictly along the progression. An increase of at least two in w raises the linear term by at least 1,988 and the square term increases, while the remainder term can drop by at most 32. The larger board therefore still follows the unmodified walk at the instant the smaller one first turns away.

[Timing.lean](Timing.lean) proves the table tests, time ordering and agreement with the 13-square walk. [Divergence.lean](Divergence.lean) joins the cases in Ant.first_disagreement. The exact time is useful for comparing recordings that start together. For arbitrary start times, the proof in [Proof.md](Proof.md) uses the separation between the extreme columns of nine-visit sites.
