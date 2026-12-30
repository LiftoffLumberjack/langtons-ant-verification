# Complete merger classification for family 124

**Payden Miller · Independent researcher**  
Research initiated by Payden Miller. OpenAI Codex developed the argument and ran the computations. December 29, 2026. Computer-assisted proof using prior results. Independent review pending.

Choose positive L from 2, 6, 10, … and positive odd H. For example, (14, 15) and (18, 11) agree forever from moves **554,106** and **466,650** at (−15, −143) facing south. One move earlier they occupy the same square facing opposite directions.

Open [calculator.html](calculator.html) locally after downloading it. The calculator works offline. For the pair above both ants have read their extra black square, taken different routes, and joined the same path for good **651 moves before either highway starts**.

**Theorem.** For any two admissible boards in family 124, one can decide whether their ants eventually visit exactly the same squares with the same incoming headings, in the same order forever, allowing a constant shift between their clocks. If they do, the procedure gives the first such pair of clock readings and the common pose. Exactly seven paths attract infinitely many starting boards.

The clocks count completed moves from the origin. Each ant turns right on white or left on black, flips the square, and moves forward. The initial pose is (0, 0) facing north. Agreement concerns position and heading before the next turn. The boards can retain different colors elsewhere.

## Replay

Use a recent Node.js release (tested on v24.24.0). Run from this folder. No package installation or network access is needed.

```sh
node verify124.js
node verify124.js 14 15 18 11
```

The first command simulates the 989 witnesses, checks the classification and compares the computed records with the bundled outputs. The second also queries one pair, given as L₁ H₁ L₂ H₂. A failed check stops the run. Run `node verify124.js --export` in a working copy to regenerate the two CSV files, the JSON report and the calculator’s embedded records and classifier. The self-contained calculator uses the same classifier and tables, which the default replay checks against the source.

- [verify124.js](verify124.js) contains the simulator, progression data, proof checks and exact-integer classifier.
- [progressions.csv](progressions.csv) lists the 32 input progressions before trimming. The delay column is measured from first contact.
- [witnesses.csv](witnesses.csv) gives each simulated onset relative to contact, its absolute position, drift and heading word. The auxiliary (96, 3) is outside the admissible domain.
- [results.json](results.json) lists the seven keys, trimmed constant-anchor tails, counts, exceptional class and synchronized pair.
- [calculator.html](calculator.html) compares arbitrary admissible inputs. For a nonmerging pair, the result concerns permanent agreement only.

## The seven infinite classes

Write n = L + H. The **interior** consists of L ≥ 30 and H ≥ 29. Every other admissible board is exterior. A class contains all starting boards whose eventual paths agree after shifting clocks. The anchor in the table marks a fixed point of the extended repeating path, defined below. All entries retain the restrictions on L and H.

| Drift | Anchor | All starting boards in the class |
| --- | --- | --- |
| NE | (1, 0) | L = 2 with H ≥ 5, plus (14, 7) |
| SE | (0, 13) | L = 10 with H = 11, 17 or H ≥ 33, plus H = 19 with L ≥ 34 |
| SE | (1, 6) | L = 14 with H = 25, 33 or H ≥ 37 |
| SW | (0, 69) | H = 25 with L ≥ 30 |
| NW | (0, −149) | H = 23 with L ≥ 30 except L = 38 |
| NW | (0, 173) | H = 7 with L ≥ 38 |
| NW | (1, −6) | H = 15 or 17 with L ≥ 30, plus L = 26 with H = 41 + 8k for k ≥ 0, plus the nine boards below |

The nine additional boards in the last class are (2, 1), (6, 1), (6, 5), (14, 5), (18, 17), (22, 5), (22, 17), (26, 5) and (26, 17).

**Finite classes disjoint from the interior have size 1, 2, 3 or 13.** Exactly one of these has size 13. Its anchor is (0, −1) and its drift is southwest. Its members are (6, 7), (6, 9), (6, 11), (14, 11), (14, 15), (18, 11), (18, 15), (18, 25), (18, 31), (26, 7), (26, 23), (26, 25) and (26, 33).

Classes meeting the interior have unbounded finite sizes. For a fixed odd n ≥ 59 the interior alone contributes 1 + floor((n − 59)/4) boards. The calculator also counts the exterior boards with the same path.

## Proof

### 1. Reduce the infinite domain to highway records

The fixed black squares are (−3, −2), (−4, −2), (−5, −1), (−3, 1), (−9, −6), (−8, −7), (−7, −8), (−6, −7), (−6, −6), (4, 1) and (0, 6). Add the black square (4L − 1, −4n − 24). All remaining squares start white. North increases y.

The [30/29 theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-30-29) supplies the interior and exterior highway formulas. The [merging-path theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-Merging-Paths) supplies the earliest interior agreement. The [cross-row theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-667) supplies the 667-step agreement. The replay here verifies the new finite computations and uses the earlier uniform extension proofs as lemmas. In particular, the finite overlap checks alone would not establish the infinite progressions.

Let A be the earliest clock from which the pose 104 moves later always has the same heading and differs in position by d = (u, v), with each component ±2. First contact occurs at C = 256n² + 3064n + 32L + 8729. Store the delay T = A − C, the onset position, d and the 104 incoming headings beginning at A.

Throughout the interior, T = 3602L + 3774H + 149006. The onset position is (−11, −38 − 4n), the drift is (−2, −2), and the onset word is that of (30, 29).

For the exterior, use the 987 admissible exterior points in L ≤ 146, H ≤ 161 and the 32 progressions in the [progression table](progressions.csv). Each row gives the initial L and H, then their increments, then the increments of T, x and y. The earlier exterior certificates translate the final ordinary segment containing onset and the first full period, preserving the heading word and drift. Hence the listed increments apply to every repetition. In particular, the delay increment applies after recomputing C.

Restrict each progression to admissible L, using every other term when its L increment is 2. The extra witness (96, 3) is a base for this calculation only. All 473 admissible overlaps with the rectangle agree in the entire record. Delete these overlaps. For each odd H < 29 the horizontal remainder starts at L = 150 with step 4. For each L < 30 the vertical remainders have steps dividing 48 and partition the 24 odd values of H from 163 through 209. This coverage repeats every 48 units. These facts prove disjointness and coverage.

### 2. Certify the finite records

Simulate the eleven fixed squares once, in order of contact time. Check the extra square is first reached at C and is white on the fixed board. Flipping it there gives exactly the twelve-square state at contact because no preceding read touched it. Simulate forward from a copy of that board.

At a candidate 104-step block with matching endpoint headings, let U and V denote the colors just before and just after the block. For every square z read in it, test `U(z + jd) = V(z + (j + 1)d)` for every integer j ≥ 0. Outside the checked square the board is white. Each forward ray eventually leaves that square permanently, so the test is finite.

The test says the translated board at the next block agrees with the first on the union of all future read sets in translated coordinates. The same reads therefore produce the same turns and flips. The untouched part of the union still agrees, and the flipped part changes identically. Induction proves translation forever. Step backward while the translation identity holds. Its first failure certifies minimality of A. The replay checks that this failure occurs after or at contact.

### 3. Decide whether two paths merge

Compare all rotations of the 104-letter heading word in the order E < N < S < W. Every record has a unique least rotation, so the heading period is primitive. There is exactly one least word per drift among the 989 witnesses, including the interior and auxiliary witnesses. The extension lemmas preserve this conclusion on the entire domain.

Let i be the offset of that rotation and (x, y) the position at A + i. Set `p = x mod 2` in {0, 1}, `k = (x − p)/u`, `b = y − vk` and `f = i − 104k`. The **key** is `(u, v, p, b)`. At the formal clock G = A + f the periodic extension has anchor (p, b) at the least rotation. This clock can precede the actual highway.

**Necessity.** Permanent agreement forces equal drift by looking 104 moves ahead. At any sufficiently late aligned occurrence of the unique least rotation the two positions coincide. Bringing each position back by whole drift vectors to x = 0 or 1 gives the same anchor. The only possible difference between the two clock readings is G₁ − G₂, since the drift is nonzero.

**Sufficiency.** Equal keys give the same anchor, heading word and drift. At any common time relative to G the extended poses agree, since the next incoming heading determines the next unit displacement. This proves agreement whenever both actual runs have reached onset. For example, (10, 31) and (14, 21) both drift northeast along the same diagonal, but their anchors (0, −175) and (1, −174) differ. No clock shift aligns them permanently.

### 4. Locate the first permanent agreement

Identical inputs agree at move zero. For distinct equal-key inputs put Δ = f₁ − f₂. If Δ ≠ 0 the first readings are `A₁ + max(Δ, 0)` and `A₂ + max(−Δ, 0)`. One path is exactly at onset and the other is strictly beyond it. Agreement one step earlier would transfer the latter path’s 104-step translation identity back one step on the former, contradicting minimality.

When Δ = 0 both onsets align. Subtract the following common number of moves from each A.

| Pair | Moves before onset | First common pose |
| --- | --- | --- |
| Two interior boards, same n, smaller L denoted by m | 38m + 1604 | (−4m − 53, −4n − 22), east |
| One interior and one exterior, same n, exterior H = 27 with L ≥ 34 or H = 21 with L ≥ 58 | 667 | (−13, −4n − 31), south |
| Exterior pair (14, 15) and (18, 11) | 651 | (−15, −143), south |

The interior key is (−2, −2, 0, −31 − 4n) and f = −650. Substituting into the exterior records leaves exactly the two indicated rows for equal key and equal f with an interior board. The earlier merger theorems settle the first two cases. Other mixed mergers use the unequal-offset rule.

For the last case compare every pair in the rectangle. Exactly one distinct pair has both equal key and equal f. Its common f is −7726 and the onsets are 554,757 and 467,301. The replay checks all poses back through 651 moves. At 652 moves before onset the ants both stand at (−15, −142), one facing east and one west. This proves sharpness.

On any remaining progression, drift and p are fixed, and (b, f) varies by a nonzero integer vector. Different indices on one progression therefore cannot give equal b and f. For a rectangle point versus a progression, solve the nonconstant coordinate and test the other. For the 496 pairs of progressions, first reject unequal drifts or parities, incompatible b residues modulo the gcd of the steps, or disjoint ranges. Only 15 pairs survive. Each fails the corresponding test on f. Thus the table is exhaustive.

### 5. Count the classes

For each key, count the matching rectangle entries and any interior contribution. A progression with nonzero b step supplies at most one additional board, found by integer division and a nonnegativity check. The 13 progressions with zero b step give exactly seven keys. None meets the interior. Checking the rectangle and solving against the remaining 19 progressions gives exactly the seven membership lists above. To check the simplified lists on the unbounded tails, observe that above the rectangle the only remaining congruence in the lists is H = 41 modulo 8 for L = 26. All vertical steps there are multiples of 8. All other listed conditions are constant on each trimmed progression.

Exclude those seven keys and every interior key. All rectangle and initial progression anchors have |b| < 2048, and each nonzero b step divides 128. Beyond that range, moving 128 units farther out preserves every progression membership test. The interior exclusion also repeats there, since it uses a residue modulo 8 on the negative side. Thus two outer bands and the middle interval suffice.

| Anchor b, inclusive | Size 1 | Size 2 | Size 3 | Size 13 |
| --- | --- | --- | --- | --- |
| −2176 to −2049 | 48 | 4 | 4 | 0 |
| −2048 to 2047 | 1105 | 72 | 56 | 1 |
| 2048 to 2175 | 26 | 0 | 0 | 0 |

Entries count distinct nonempty keys. No other sizes occur in the three bands. The outer counts repeat indefinitely and the unique size-13 class lies in the middle. This proves the classification.
