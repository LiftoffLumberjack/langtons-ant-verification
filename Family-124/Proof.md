# Nine rays resolved in family 124 of Langton’s ant

**Every placement on the nine targeted rays eventually sends the ant onto a permanent diagonal highway.** Each ray contains infinitely many possible places to add a twelfth black square. None makes this eleven-square start visit the whole plane. The number of unresolved rows falls from 8,423 to **8,414**.

Payden Miller · Independent researcher · 29 December 2026. Payden Miller initiated this study. OpenAI Codex developed and ran the computer-assisted extension. Independent external review is pending.

## The theorem

Start at the origin facing north. East and north are positive. At each step turn right on white or left on black, flip the square and move one unit. Begin with the following eleven black squares and a single additional black square q.

```
(-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
(-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)
```

Take L divisible by four with L ≥ 144 and any odd H ≥ 127. Write n = L + H. The added square and the number of moves C before the ant first reads it are

```math
q=(4L-1,-4n-24),\qquad C=256n^2+3064n+32L+8729.
```

A pose consists of the position and heading. The earliest time from which every pose repeats 104 steps later, translated by (−2,−2) with heading unchanged, is C + T, where

```math
T=4622L+5586H+436587.
```

At that time the ant is at (−4n−39, 123) facing north. All later reads lie on the 104 forward progressions of a single block. They and the finite prefix omit infinitely many lattice sites. The timing assertion concerns this specific 104-step translation.

### How the nine rows follow

The affected rows are 6925, 6927, 6929, 6931, 6933, 6935, 6937, 6939 and 6941. Row numbers count data lines in `remaining.csv` from one, excluding the header. For each j from 0 through 8, row 6925 + 2j starts at (563, −1096−8j) and advances by (4,−4). Its parameter H stays at 127 + 2j, and its parameter L starts at 141 and increases by one.

The earlier `Jump` proof covers odd L here because both parameters exceed 118. For L congruent to 2 modulo 4, the two `Extra` entries (134,127) and (134,129) extend by multiples of four in each parameter and cover those values starting at 142 on these rows. The new theorem covers the last residue starting at L = 144. The earlier finite run had already checked that first term, so the outstanding entries in `tails.csv` were exactly

```math
q=(591+16k,\,-1124-8j-16k),\qquad k\geq 0,\quad 0\leq j\leq 8.
```

Substituting L = 148 + 4k gives the entire progression for each j. Each row had precisely one remaining progression. Removing these nine leaves 46,605 unbounded progressions on 8,414 rows, of which 186 rows and 716 progressions belong to family 124. These counts inherit the earlier inventory and its exclusions. This result leaves open whether a different twelfth mark could make this start cover the plane.

### A concrete start

At q = (591, −1124) we have L = 148, H = 127 and n = 275. The ant first reads q at move 20,216,065. It enters the repeating pattern 1,830,065 moves later, at move 22,046,130. Its position is (−1139, 123), facing north. The position 104 moves later is (−1141, 121).

## Proof of the extension

The [previous study and discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8191675674) supply the [pinned input archive](https://github.com/user-attachments/files/36974237/Ant-Ray-Check.zip). Inside `Ant-Review.zip`, use the proofs and sources under `Sweep`. The only new choices in `Half.cpp` are the base heights, the range of stored double laps and the two tolerances. All acceptance tests stay in force. The earlier correction in `Correction.md` applies to the inherited scan in `Jump.md`. The new cases use the linear construction in `Half.md`.

### 1. First contact

`TurnWords.md` and `FirstReads.md` prove the schedule of the eleven-square walk. The origin of the first change is the read at offset 10 of copy L in row 11 of double lap n, with all indices starting at zero. Both L and H exceed the required lower bound of 32. The template has constant position (−1,−24), lap displacement (0,−4) and copy displacement (4,0). Its first-read test excludes all earlier visits, including even numbers of visits that would restore white.

The prefix and completed double laps take 6076 + 256n² + 2584n moves. Rows 0 through 10 add 2643 + 480n, then the copies and offset add 32L + 10. Their sum gives C. The extra black square can therefore be inserted just before this read.

### 2. Extending the two representatives

Use the representatives (144,127) and (144,129) with respective tolerances 55 and 60. Write L = 144 + 4i and H = h + 4r for independent nonnegative integers i and r. Every odd H ≥ 127 belongs to exactly one of these two grids. The previous tolerance 85 failed the path checks at the lower heights. The new choices move the boundary where the two coordinates of a site change together. The width of an inserted strip stays eight, or sixteen for the double horizontal strip.

For each black site at contact and each site on the representative path, `tag` assigns vectors A and B. Its ordinary image is z + 8iA + 8rB. A strip of type 0 adds 8kD for k from 0 through i. Type 1 uses k from 0 through r. A second independent copy direction at a site causes rejection.

`separate` checks injectivity of this construction on the entire footprint. The two half-planes move apart or stay fixed. Primary intervals on the left use absolute horizontal position, and those on the right use absolute vertical position. On either side the four intervals have positive, disjoint ranges. A primary image determines the original primary coordinate and any shared copy index. Within that coordinate the checker compares consecutive secondary shifts at both ends of each shared index and at worst-case independent indices. For identical tags inside a secondary strip, distinct positions retain distinct residues modulo the width. Thus no two image sites merge.

### 3. Why finite board comparisons cover every enlargement

Encode the black set by the sum of its location monomials in the rational function field over the two-element field. A flip adds a monomial, and translations multiply by monomials. For one variable at a time, a repeated word gives a geometric sum whose endpoint velocities in the true board have components −16, 0 or 16. The fixed prefix is constant. Summing over complete laps adds a constant term or a term linear in the lap index when the ratio is one. This follows from the affine row templates in section 3 of `Growth.md`.

On the proposed board, ordinary images are exponential sequences. A copied strip gives a geometric sum with endpoints whose velocities have components in {−16, −8, 0, 8, 16}, as checked by `separate`. With E the forward shift, the same monic polynomial annihilates both board sequences in either variable.

```math
(E-1)\prod_{a=-2}^{2}\prod_{b=-2}^{2}\left(E-X^{8a}Y^{8b}\right).
```

The extra factor at 1 handles the linear term. This recurrence has order 26. Comparing the full black support at each pair of indices from 0 through 25 therefore proves equality everywhere, first by extending in i for the 26 sampled values of r, then in r for every i. The origin of each grid agrees by construction. `prior` checks the other 675 boards in each grid, plus the position and heading. The position is affine and the heading is fixed by the template. The largest sampled lap is 144 + 129 + 4(25 + 25) = 473.

### 4. Transferring the path

`pump` compares directed crossings of the two edges of each strip in chronological order, separately within each consecutive group of crossings of the same strip. It checks the adjacent ordinary shifts and requires each crossing to straddle its specified cut. The two ordered lists agree after translation through one strip. Distinct ordinary tags cannot touch along the walk, so an ordinary segment between crossings cannot switch sides unnoticed.

Insert a copy by following the original segments on each side in order, joining the next matching directed crossing at each interface. The records fix the arrival and heading. The paired lists are consumed together and give the same external crossing lists, so insertion can be repeated. Successive groups join at ordinary sites. Even if several groups visit a common site, their order there is preserved. The injective placement and correct initial colors then force exactly these turns and flips.

### 5. Permanence and exact onset

Write d = (−2,−2) and let U and V be the boards before and after a candidate block. The heading must return and the position must shift by d. For every read z of the block the test requires

```math
U(z+md)=V(z+(m+1)d)\quad\text{for every integer }m\geq0.
```

The two boards have finite support. After the ray leaves the checked square in the direction of d all remaining colors are white. The forward rays contain their translates. Matching reads and flips thus imply the same condition for the next block and induction proves repetition forever.

After 50 more blocks, all reads in the final block and all earlier path sites at least that far left have the same ordinary displacement (−16i−16r, 0). No black site at contact reaches the region and no other site can advance farther left than this shift. The full forward-ray condition therefore transfers to every enlarged board.

`onset` compares poses backwards with their translations 104 moves later through the first failure. The entire suffix, including that failure, has one ordinary tag. Hence the failure and every subsequent success survive enlargement. Before onset there are 18,488 visits to type 0 strips and 22,344 visits to type 1 strips. The elapsed time increases by 18,488i + 22,344r, which is exactly the change in T. The common shift gives the stated position. Failure one move before onset excludes every earlier start of this translation.

## Reproduction

These are the two successful C++ certificate records. Heading 0 means north. The onset and stop columns count moves from first contact. The stop column is the end of the checked finite path.

```text
lo hi onset addedL addedH x y heading stop tie
144 127 1811577 18488 22344 -1123 123 0 1817424 55
144 129 1822749 18488 22344 -1131 123 0 1828624 60
```

### Replay from a clean extraction

Use Python 3.9 or later and a C++17 compiler. Keep assertions enabled. The archive contains its inputs. From the extracted `Ant-Family-124` directory run

```sh
python3 -B replay124.py Ant-Ray-Check.zip
cmp replay-124/Half124.cpp Half124.cpp
cmp replay-124/certificate.txt certificate.txt
cmp replay-124/tails-after-124.csv tails-after-124.csv
c++ -O3 -std=c++17 direct124.cpp -o direct124
./direct124 > actual.csv
cmp actual.csv direct124.csv
```

The first command creates a fresh `replay-124` directory. It checks the SHA-256 digests of both prior archives, replays the baseline and first-read tests, regenerates the modified checker, runs it and reconciles all nine rows with the earlier inventory. It does not rerun every inherited exclusion. The source archive includes the earlier verification instructions and correction. The attached `Half124.patch` displays every change to the earlier checker. To check just the new certificates with no extraction of the earlier work, run

```sh
c++ -O3 -std=c++17 Half124.cpp -o half124
./half124 > actual.txt
cmp actual.txt certificate.txt
```

### Separate check from move zero

All 36 direct C++ simulations passed. They use L = 144, 148, 152 and 256 for each odd H from 127 through 143. Each run starts with all twelve marks on the board, tests the first read, checks the predicted position, verifies translation fails one step earlier and certifies the entire forward tail at onset. This provides a separate finite test of the formulas. The strip and recurrence arguments establish the infinite extension.

The new code is available under the enclosed MIT license. The embedded earlier archives are unchanged.
