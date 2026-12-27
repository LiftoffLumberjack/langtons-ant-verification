# How far would a 12-square start have to move?

**Computer-assisted supplement.** These exclusions are separate from the Lean theorem about 13 squares. The positive result does not depend on them.

Keep the starting position and heading fixed. Write S for the 13 black squares listed below. There are two results.

1. All 8,191 proper subsets of S eventually follow a repeating highway.
2. Every 12-square start sharing at least 11 squares with S eventually follows a repeating highway, even if the remaining square is arbitrarily far away. Thus a 12-square covering board must include **at least two squares outside S**. This leaves other 12-square starts open.

On each such highway a block of 104 steps repeats with displacement (±2, ±2). A finite prefix followed by such a walk misses infinitely many squares. To check the results run `python3 verify.py --suite all` from the parent folder or use the individual commands below.

The ant starts at (0,0) facing north, with x east and y north. On white it turns right, on black left, then it flips the cell and moves one step. In this note and in both CSV files the marks are numbered from 0 to 12 in this order, which differs from the order in the Lean file.

    ( 2, 9)  (-4, 8)  (-2, 8)  (-3, 1)  ( 4, 1)
    (-5,-1)  (-4,-2)  (-3,-2)  (-9,-6)  (-6,-6)
    (-8,-7)  (-6,-7)  (-7,-8)

## All proper subsets

    c++ -O3 -std=c++17 subsets.cpp -o subsets
    ./subsets > new.csv
    cmp new.csv subsets.csv

In `subsets.csv`, each row gives a bit mask, start time of a repeating block, and the x and y components of its translation. Bit i is one if mark i is retained. The masks run from 0 through 8190. There are 1,134 northeast, 3,790 southeast, 1,596 northwest and 1,671 southwest cases. The latest certified block ends at step 95,576. These times need not give the earliest repetition.

For each mask the code checks a 104-move block with displacement d and equal starting and ending headings. Let f be x or −x chosen so f(d) = 2, and let m be the smallest f among the block's reads. At block end, on f ≥ m + 2, the black cells must equal the starting black cells on f ≥ m translated by d. The checker reconstructs both full sets from the simulation and tests that equality. Every read of the translated block lies there, so the next block and its flips agree exactly after translation. Restrict to f ≥ m + 4 and repeat inductively.

## Keep eleven and add one

Choose two different indices to remove. Call the remaining 11-mark walk the base. We allow the extra black cell anywhere outside that base, including either removed point.

    c++ -O3 -std=c++17 pair.cpp -o pair
    ./pair > generated.csv
    cmp generated.csv pair.csv
    c++ -O3 -std=c++17 replay.cpp -o replay
    ./replay < pair.csv
    python3 turn.py

Run all checks. The C++ programs find and replay finite certificates. The last Python check is required for one exceptional infinite family. The replay implementation starts each modified walk at time zero with its new mark present. It compares the entire relevant part of the board under translation using all touched points of both states. The programs abort on an out-of-range simulated coordinate.

Across the 78 deletion pairs the file has 68,868 single cases and 1,716 infinite families. Counts are for proof cases and can count a board more than once. There are 1,638 forward families, 77 return families and one double turn. The last family begins 29 periods after its base certificate, with periods numbered from zero.

## 1. Verifying indefinite translation

The same test applies with and without the added mark. In either walk the program finds eight successive blocks of 104 moves. Their starting positions progress by a fixed vector d with components ±2, and they have the same initial heading and sequence of read colors. The eighth block ends with that heading and one further displacement d. Thus the read positions and flips are translates too.

Put H(q) = d · q / 2, so H(d) = 4. Let L be the largest H among all initial marks and reads up through the end of the first of those eight blocks. Every read in the eighth block must have H greater than L. These are the tests in the function test.

Compare the board just before the eighth block to the board just after it, shifting the latter back by d. In the first board only blocks two through seven can contribute on H > L. In the aligned second board only blocks three through eight can contribute there, since the shifted second block is a copy of the first. The contributions agree exactly. This argument applies both to colors and to the sets of cells previously read or initially marked. In the latter comparison one takes unions, while for colors one takes parity of flips.

By determinism the eighth block now repeats translated by d. All reads stay in the region of agreement, and every succeeding block lies four units farther forward in H. Agreement propagates by induction. The ant therefore misses infinitely many sites behind it. Moreover, from the certificate end onward the phases at which the ant first reads an initially unmarked cell repeat exactly every 104 moves. At any fixed phase, comparing the state to the state one block later shifted back gives agreement on H > L, since the two partial blocks make corresponding flips there.

## 2. Where a new black cell can matter

Until the first read of the added cell the base walk is unchanged. If the base never reads it, translation persists. The program checks each first read of an initially unmarked cell separately up to the base certificate end. It toggles that cell, runs the changed walk through a successful certificate, then undoes those changes.

After the certificate end there are exactly 22 fresh phases per period on each base. For each fresh phase, the sequence of possible additions is p, p+d, p+2d, and so on. The program checks individual terms until it can prove the rest of the sequence by one of the three inductions below. In the following arguments reset p to that first successful term. Number the additions from there by j = 0,1,2,... and measure changed-walk time from the first read of the added cell. At that time each pair of neighboring starts agrees after alignment on H > L, with both added marks in corresponding positions. Thus any initial segment of walk 0 whose reads stay above L repeats translated by jd in walk j.

## 3. Forward families

Here all reads of the changed walk through its certificate have H > L. Its own certified drift e satisfies H(e) ≥ 0. Every future read therefore also has H > L. The entire changed path translates, proving the claim for each j.

## 4. Return families

Here the changed drift e satisfies H(e) ≤ 0. The checker finds a positive cut time T such that the first T+104 reads of changed walk 0 have H > L. Thus those moves translate to every j, as explained in section 2. Let A_j be its state in case j at time T, and B_j the state at time T+104.

The ant position and heading of B_1 agree with those of A_0, checked by the current position and preceding move. The same holds for B_(j+1) and A_j. Write D for the symmetric difference of the two black sets of B_1 and A_0. The program computes D by parity from four contributions.

1. The base reads in the next 104 moves from the first hit of p, which convert the unmodified board at p to the unmodified board at p+d.
2. The two extra marks p and p+d.
3. The first T reads of changed walk 0.
4. The first T+104 reads of changed walk 0 shifted by d.

For B_(j+1) and A_j all four contributions translate by jd, giving exactly D+jd.

Let M be the largest H among reads from T through the last move of the certificate of walk 0. This includes the whole last block. All future reads of A_0 have H ≤ M since H(e) ≤ 0. The test requires every point in D to have H > M.

Inductively suppose the future from A_j eventually follows a translating highway and all its reads have H ≤ M+4j. From A_(j+1) the first 104 moves are the corresponding segment of walk 0 shifted by (j+1)d, so these reads have H ≤ M+4(j+1). They end at B_(j+1), whose board differs from A_j only on D+jd, strictly above M+4j. The ant is in the same position with the same heading and can never read a discrepancy. The remainder follows A_j exactly, completing the induction.

## 5. A double turn

For deletion indices 11 and 3 there is one family that first travels back toward the center, travels out again and then leaves sideways. The following proof uses only the finite checks in `turn.py` plus the identification of this family by `replay.cpp`.

Write d = (−2,2), H(x,y) = y − x and R = 104. Put p = (−84,94). The base first reaches p at step 31,168. The code verifies the forward translation of both colors and first-read status from that phase on H > 46. Thus p + jd is first reached at step 31,168 + jR, for every j ≥ 0. Case j adds this mark. Count local time from its first read.

**First cut.** Take T = 52,520. All reads in the first T + R steps of case 0 are above 46, so these steps translate by jd. As in §4, at local time T + R in case j + 1 and time T in case j, position and heading coincide. Their black sets differ by Δ + jd, where Δ is the difference for j = 0. The finite calculation gives 2,438 points in Δ with minimum height 124. Here and below a plus sign with a vector translates a set. A difference of black sets means symmetric difference.

**Second cut.** Let U = 57,928 and define E_j as the state of case j at time U + jR. All these states have the same position and heading. Writing B_j for their black sets, we claim

    B_(j+1) = B_j XOR (Δ + jd).

Indeed, in case 0 the portion from T up to U reads at heights at most 112. Inductively suppose case j from T to U + jR reads at heights at most 112 + 4j. After its extra R steps from T, case j + 1 can copy this entire segment. It never sees a discrepancy because the minimum height in Δ + jd is 124 + 4j. The extra R steps themselves are translates of the first R steps of that segment in case 0 and stay below or at 112 + 4(j+1). This proves the bound, common pose and formula by induction.

**Exit.** All future reads from E_0 have height above 52. The finite trace has minimum height 61 through time 62,608 and ends with a certified southwest highway. Its drift (−2,−2) preserves H. To certify this last highway the code compares black sets across its final block using the forward coordinate −x − y, which increases by four per period.

Starting from E_1 the next R reads have heights 61 through 74. They end at the pose of E_0 translated by d. On H > 56 the resulting black set equals B_0 translated by d. For E_(j+1), the differences from B_1 are precisely the XOR of Δ + id for i = 1 through j. They all lie at height at least 128. The same R moves therefore occur and the resulting board agrees with B_j translated by d on H > 56, by the formula above. If the future of E_j stays above 52 and eventually follows a highway, this aligned continuation stays above 56 and follows the translated highway. Including the first R moves proves the induction for E_(j+1). This covers the whole exceptional family.

## Reading pair.csv

The columns give the removed indices, base certificate end, base direction and L, the base first read and coordinates of the added mark, certificate length measured from first read, changed direction, case type and cut. Directions 0 through 3 denote NE, SE, NW and SW. S denotes a single case, F a forward family, B a return family and T the double turn. The cut is −1 when unused. Each family includes the indicated point and all positive translates by the base displacement.

## Credit

Payden Miller initiated the project. OpenAI Codex developed the calculation and wrote this note and code. The two-mark deletion method extends the [earlier exclusion for the 15-square start](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Fourteen/exclusions). See also the [highway certificates project](https://github.com/barislabs/langtons-ant-highway-certificates) for related one-addition questions. The source code is covered by the accompanying MIT license.
