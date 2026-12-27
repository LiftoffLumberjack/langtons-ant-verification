# A lower bound on how much the covering start must change

Research note. Computer-assisted, outside Lean. Independent review is pending.

**Result.** Keep any 13 of the 15 black squares of the [covering start](https://github.com/LiftoffLumberjack/langtons-ant-verification). Add one black square at any other lattice point, including either deleted position. Every resulting walk eventually repeats a 104-step block translated by two units along each coordinate. In particular, **a covering start with 14 black squares would have to put at least two of them outside the original 15 positions**. The argument also works with no addition to the 13. It gives no general lower bound of 15.

The ant starts at (0,0) facing north, with x east and y north. On white it turns right, on black left, then it flips the cell and moves one step. The 15 points, indexed 0 to 14, are

    (1,3)    (1,1)   (2,0)   (3,-1)  (4,-1)
    (2,-2)   (4,-2)  (5,-2)  (-1,-3) (2,-3)
    (3,-3)   (1,-4)  (2,-4)  (1,-6)  (0,-8)

## Reproduction

From the directory containing the files, using a C++17 compiler, run

    c++ -O3 -std=c++17 pair.cpp -o pair
    ./pair > replay.csv
    cmp replay.csv pair.csv

A second implementation starts every changed walk from time zero with its extra mark already present. It compares the actual boards across a single block on the required half-plane, and compares the two return cases directly at the indicated cut. Both programs were written by the same AI.

    c++ -O3 -std=c++17 replay.cpp -o replay
    ./replay < pair.csv

The program checks all 105 pairs. It reports 84,238 individual first-hit cases, 2,205 forward families and 105 return families. Each family handles infinitely many added cells. These counts describe checks, with possible repetition of a board between deletion pairs. Points never reached require no separate check. The end times are sufficient for verification and may be later than the earliest onset of repetition. All arrays have bounds checks for simulated coordinates and space for the translations in the calculation. No wraparound is used.

## 1. Verifying indefinite translation

Call a 13-mark walk the base. The same test applies to a walk with an added mark. In either walk the program finds eight successive blocks of 104 moves. Their starting positions progress by a fixed vector d with components ±2, and they have the same initial heading and sequence of read colors. The eighth block ends with that heading and one further displacement d. Thus the read positions and flips are translates too.

Put H(q) = d · q / 2, so H(d) = 4. Let L be the largest H among all initial marks and reads up through the end of the first of those eight blocks. Every read in the eighth block must have H greater than L. These are the tests in the function test.

Compare the board just before the eighth block to the board just after it, shifting the latter back by d. In the first board only blocks two through seven can contribute on H > L. In the aligned second board only blocks three through eight can contribute there, since the shifted second block is a copy of the first. The contributions agree exactly. This argument applies both to colors and to the sets of cells previously read or initially marked. In the latter comparison one takes unions, while for colors one takes parity of flips.

By determinism the eighth block now repeats translated by d. All reads stay in the region of agreement, and every succeeding block lies four units farther forward in H. Agreement propagates by induction. The ant therefore misses infinitely many sites behind it. Moreover, from the certificate end onward the phases at which the ant first reads an initially unmarked cell repeat exactly every 104 moves. At any fixed phase, comparing the state to the state one block later shifted back gives agreement on H > L, since the two partial blocks make corresponding flips there.

## 2. Where a new black cell can matter

Until the first read of the added cell the base walk is unchanged. If the base never reads it, translation persists. The program checks each first read of an initially unmarked cell separately up to the base certificate end. It toggles that cell, runs the changed walk through a successful certificate, then undoes those changes.

After the certificate end there are exactly 22 fresh phases per period on each base. For each fresh phase, the sequence of possible additions is p, p+d, p+2d, and so on. The program checks individual terms until it can prove the rest of the sequence by one of two inductions. In the following arguments reset p to that first successful term. Number the additions from there by j = 0,1,2,... and measure changed-walk time from the first read of the added cell. At that time each pair of neighboring starts agrees after alignment on H > L, with both added marks in corresponding positions. Thus any initial segment of walk 0 whose reads stay above L repeats translated by jd in walk j.

## 3. Forward families

Here all reads of the changed walk through its certificate have H > L. Its own certified drift e satisfies H(e) ≥ 0. Every future read therefore also has H > L. The entire changed path translates, proving the claim for each j.

## 4. Return families

Here the changed drift is −d. The checker finds a positive cut time T such that the first T+104 reads of changed walk 0 have H > L. Thus those moves translate to every j, as explained in section 2. Let A_j be its state in case j at time T, and B_j the state at time T+104.

The ant position and heading of B_1 agree with those of A_0, checked by the current position and preceding move. The same holds for B_(j+1) and A_j. Write D for the symmetric difference of the two black sets of B_1 and A_0. The program computes D by parity from four contributions.

1. The base reads in the next 104 moves from the first hit of p, which convert the unmodified board at p to the unmodified board at p+d.
2. The two extra marks p and p+d.
3. The first T reads of changed walk 0.
4. The first T+104 reads of changed walk 0 shifted by d.

For B_(j+1) and A_j all four contributions translate by jd, giving exactly D+jd.

Let M be the largest H among reads from T through the last move of the certificate of walk 0. This includes the whole last block. All future reads of A_0 have H ≤ M since the certified drift is −d. The test requires every point in D to have H > M.

Inductively suppose the future from A_j eventually follows a translating highway and all its reads have H ≤ M+4j. From A_(j+1) the first 104 moves are the corresponding segment of walk 0 shifted by (j+1)d, so these reads have H ≤ M+4(j+1). They end at B_(j+1), whose board differs from A_j only on D+jd, strictly above M+4j. The ant is in the same position with the same heading and can never read a discrepancy. The remainder follows A_j exactly, completing the induction.

## Reading pair.csv

Each row names the two removed indices, the base certificate end, its direction and L, the zero-based first read and coordinates of the added mark, the changed certificate end measured from first read, its direction, the case type and T. Directions 0, 1, 2, 3 mean NE, SE, NW, SW. S denotes one case, F a forward family and B a return family. T is −1 when unused. A family row proves every additional translate by a nonnegative multiple of the base displacement. The last family starts in period index 15 after the base certificate, counting from zero.

## Context and credit

“Not a chance” and a friend reported the [original board](https://nasqret.github.io/langton/data/boards/15.json). The [offroad-ant repository](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) reports earlier finite searches including changes to this board for additions first reached within 3,500 steps. [barislabs](https://github.com/barislabs/langtons-ant-highway-certificates) reports all-plane one-addition results for other boards. The present calculation applies to the 15-square covering start. Payden Miller initiated the project. OpenAI Codex developed the calculation and wrote this note and code. No priority claim is made.
