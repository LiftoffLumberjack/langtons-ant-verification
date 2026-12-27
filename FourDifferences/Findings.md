**An eight-square start would need at least four board differences to join any of the seven nine-square reference spirals by reference turn 400.** The new calculation rules out the three-difference case left by the earlier search. The candidate can take any finite number of steps before it joins.

**For 9f and 9g we can also restrict where a difference must occur, regardless of how many there are.** Through reference turn 6,840, at least one difference must lie in the 47 × 47 square centered on the original reference ant. Through turn 17,208, the corresponding square has side 71.

Research note · 27 December 2026. Payden Miller initiated the project. OpenAI Codex performed the research, calculations and writing. These are computer-assisted results awaiting independent review. No new result here has been formalized in Lean.

# What the results cover

The ant turns right on white and left on black, flips that square, then moves one step. The reference starts at (0,0) facing north. At a join we translate and rotate the candidate so the ants have the same position and heading. The candidate must make exactly the same left and right turns as the reference from index j onward, forever. Index zero is the first read. The candidate's own number of moves before the join is independent of j.

A difference is one square whose colors disagree at that instant. It can only occur where the reference never reads again. Both ants must see the same color at each first read of the shared future. Conversely, matching colors on all those sites suffice. Since the two ants subsequently flip the same sites, the set of differences remains unchanged.

The results leave open whether an eight-square start can actually join any of these spirals. They also leave open the existence of other spirals with fewer than nine starting squares. The coordinate bounds concern the board at the join, measured from the reference origin. They impose no direct limit on how far the candidate ant may travel.

# How the fourth difference follows

Any join at j ≤ 400 can be advanced to index 400. At that index each reference has 13 sites that it read before 400 and never reads again. Call these prefix-only sites. The other possible differences are permanent gaps, sites that the reference never reads at any time. The seven references start with white permanent gaps.

The enclosed baseline in `Gap-Checks/`, supplies the following inputs. All seven boards exclude at most one black permanent gap even if every prefix-only color is free. With exactly two black permanent gaps all seven exclude zero or one prefix-only difference. Thus any surviving case with at most three total differences would consist of exactly three black permanent gaps and otherwise identical colors.

Undo the shared reference prefix. Because none of the three sites is read on it, the reference path can be followed backwards unchanged. If the candidate has fewer than 400 opening steps at index 400, its own starting board would contain a reference state with at least nine black squares. Otherwise reversing 400 steps reaches the original nine marks plus the three extras. The new computation excludes a board with eight or fewer marks at any reverse depth from every such placement.

At index zero this means **at least four black permanent gaps**. At a later join the four differences can include prefix-only sites. The earlier result that at least two differences must lie on infinite diagonal rays also continues to hold.

## What closed the last families

The difficult board was 9b. The initial split left 36 families in which a distant change sent the ant back toward its earlier path. Keeping track of the farthest rows and columns already read eliminated ten. For each of the other 26, two black marks can move together arbitrarily far to the northwest. A cut in the returning path isolates 208 steps that can be inserted repeatedly. From that cut onward the reverse ant stays east of both marked columns, even after any number of insertions. A third distant mark first encountered there would force at least ten initial marks. Earlier contacts were checked individually or by translation.

The completed 9b run with all three marks outside both central strips tested 303,516 third-contact branches. It used 13,842 long traces and 158,479,776 simulated moves, with zero unresolved branches. These figures describe just that portion of the verification. A separate contact-order traversal also closed the exceptional families using a height bound instead of the single-column bound. Both approaches share the reference charts and parts of the translated-tail logic.

## Verification status

The clean replay reproduced all 28 primary logs byte for byte, including 2,792,504,416 moves in long traces. The alternative traversal finished on all seven boards with no unresolved families. Both use the same input charts and share some routines. Separate JavaScript checks reproduced the location bounds below. The earlier baseline was checked against its saved receipts. It was not recomputed in full as part of this replay.

A separate two-gap calculation strengthened the earlier limits. On 9d it excludes every join through index 272 with at most two black permanent gaps. At 400, exactly two black permanent gaps would require at least three prefix differences on 9b and 9d, and at least five on 9e and 9g. On 9, 9c and 9f the earlier calculation already excludes two black permanent gaps with all prefix colors free. All four supplementary receipts reproduced byte for byte.

# A location bound for 9f and 9g

Let X be the integer interval from −11 to 9 and Y the interval from −8 to 3. Call a site exterior if its x coordinate is outside X **and** its y coordinate is outside Y. A site in either central strip is therefore not exterior.

**Lemma.** No start with at most eight marks can reach either original reference board with any finite set of extra black marks restricted to exterior permanent gaps. This includes the empty set.

The lemma also applies at every later join if all differences are at exterior permanent gaps. At a join with arbitrary differences, the following finite bounds apply. Radius means max(|x|, |y|), measured from the original reference origin.

| A difference is required | 9f through index | 9g through index |
|---|---:|---:|
| In at least one of the two central strips | 1,813 | 1,805 |
| Within radius 23 | 6,848 | 6,840 |
| Within radius 35 | 17,216 | 17,208 |

At index zero the two strips together contain just 46 permanent gaps on 9f and 48 on 9g. At index 400 the 13 prefix-only sites increase these lists to 59 and 61 possible sites respectively. At least one of those sites must differ, however many additional discrepancies lie farther away.

## Proof of the location lemma

Give a black site weight +1 when x+y is even and −1 otherwise. On each column add 2 to its sum of black weights if it is strictly left of the forward ant, 0 if strictly right, and the appropriate entry of (−1, 0, 1, 2) on the ant's column in heading order north, east, south, west. For rows add 2 below, 0 above and use (0, −1, 2, 1) on the ant's own row. In the aligned frame vertical forward headings occur at even sites. Checking either turn for each heading shows the corrected sums are invariant modulo four. Residues 0, 1, 2 and 3 require at least 0, 1, 2 and 1 black sites on that line.

At index zero exterior extras have no effect on these central line sums. The checker subtracts every prospective starting pose correction and sums the minimum costs. The position of an ant strictly outside an interval has the same effect on the central lines regardless of its distance on that side.

| Minimum central cost | Below the interval | Inside | Above the interval |
|---|---:|---:|---:|
| Columns X | 20 | 6 | 22 |
| Rows Y | 15 | 8 | 9 |

Consequently the candidate starts inside X × Y. All eight starting marks must be in rows of Y, and at least six must be in columns of X. Every exterior extra must have been touched because it lies on an initially white row.

### The possible rows

The visit chart gives the following exhaustive lists of possible x coordinates for exterior permanent gaps. Membership in these lists is necessary. An individual listed point need not be a gap.

| Exterior row | Possible x coordinates |
|---|---|
| y > 3, even | 12−y, 7−y |
| y > 3, odd | 13−y |
| y < −8, even | y−10, y−9, y+2 |
| y < −8, odd | y−4, y−3, −y−7 |

The code tests the 133 exterior entries in the finite part of each chart and all 18 rays. On a ray, y has fixed parity and sign. There are at most three affine alternatives. If the first four points satisfy the list, one alternative holds twice and hence identically. The row residue must be zero, because every starting mark is in Y and both endpoint poses are central. With at most three possible sites, each occupied exterior row must therefore consist of a pair of opposite signs.

### The outermost row

Follow the reverse ant from (0,−1) facing south. It reads the forward opening in reverse order. If an outermost visited row lies beyond both endpoint poses, its visits come in pairs. The ant enters vertically, turns along the row and then turns back into the interior. Both read colors are equal. The first read has odd parity in the reverse convention. Thus each pair on the southern edge decreases the sum of x times black weight by exactly one, whether the two sites were white or black. Each northern pair increases it by one.

The walk cannot go beyond the outermost occupied rows and the central region. The extreme would then be empty at both endpoints despite a strict change of its moment. If there are any occupied rows above Y, the top row has moment 5, which cannot increase to zero. If any row below Y is occupied, the lowest such row must have a positive moment to decrease to zero. Inspecting the possible pairs leaves only even y₀ with a negative site at x₀ = y₀−9 and a positive site at y₀+2.

### The parity contradiction

That negative site is the unique westernmost extra. All higher even negative rows start at x ≥ y₀−8, all higher odd negative rows lie farther east, and there is no occupied northern row. The odd column x₀ therefore needs at least one negative starting mark. The total signed contribution of all exterior columns is zero modulo four because each exterior pair cancels. The central columns cost at least six, leaving at most two exterior marks. Hence there are exactly two, one negative at x₀ and one positive elsewhere.

Both central costs must now be attained exactly. Combining the headings with the required position parity leaves just two possible starting poses, east at (−2,−3) or west at (−3,0). For both, the central columns require exactly two negative marks on odd columns. Including x₀ gives three. On the central rows, the number of negative marks on even rows must be even. Two are forced by residue 3, and every residue 2 contributes either zero or two negatives when its cost is attained. All initial marks lie in central rows. A negative mark is on an odd column exactly when it is on an even row. The counts must agree, a contradiction.

If there are no extra marks, the first reverse read on a row outside Y occurs at depth 150 for 9f and 290 for 9g. Every population up to and including that depth is at least nine. Any longer opening visits an exterior row empty at both ends at the extreme, again impossible. This proves the lemma.

## Moving the bound to later joins

When all differences are permanent, reversing the shared prefix is valid. A candidate with a shorter opening would start with at least the intermediate reference population. For the two boards the direct check gives at least nine throughout the first 200,000 steps. The exact last visits to X × Y are at indices 5,085 and 5,077. Afterward the reference pose alone forces at least nine marks by the same central cost table applied to the unmodified reference.

To remove the assumption of permanence up to a fixed index J, it suffices to verify that every reference site outside the specified region read before J is read again at or after J. The finite simulation checks this by recording each site's last observed read. The minimum over observed sites outside that region is a valid inclusive J. No inference about unobserved later visits is required. Every permanent gap in the central strips has radius at most 23 by the chart. Thus if there were no differences in the specified region, all differences would be exterior permanent gaps and the lemma would apply.

## Why the finite chart test covers the infinite lattice

The checker partitions sites by signs, dominant coordinate, the smaller absolute coordinate m and the difference g of the two absolute coordinates. A coordinate below 36 is fixed. Above that threshold use its representative from 36 through 39 plus a nonnegative multiple of four. For each site class, six samples propose visit times as quadratic polynomials of the two nonnegative parameters. Headings and read colors are fixed for each event.

The verification refines the threshold to 40. This buffer keeps the class of each neighbor fixed as the free parameters vary, with its parameters affine in the original ones. A change of sign or dominant axis can occur only in a direction that is fixed in the refined class. Two quadratic polynomials agree everywhere if they agree at the six interpolation points. The program checks predecessor and successor times and headings in neighboring lists this way. The gaps between successive local events, less one time unit, have nonnegative coefficients in the basis 1, u, v, u(u−1)/2, uv, v(v−1)/2. The same check applies to the first time relative to zero. The local colors start correctly and alternate.

The origin facing north is the unique event at time zero. Every other event has a predecessor one time unit earlier, so tracing back reaches the origin. The successor checks and strict local ordering then give the unique ant trajectory by induction. Empty lists are precisely permanent gaps. This is why the initial 400,000 observations can be used to propose the chart without imposing any time cutoff on the proof.

# Appendix A. Checking all triples of permanent gaps

The primary search uses `main/three.cpp`, `main/proof.h` and `main/joint.h`. See `main/Joint.md` for its line tests. A second traversal in `path/` branches in order of first contact. The additional two-gap tests are in `second/`. The earlier package under `Gap-Checks/` supplies the chart method and the pair proof.

## What this test proves

Fix one of the seven reference boards at turn zero. Add exactly three black sites anywhere among its permanent gaps. A permanent gap is a site the reference never reads at any nonnegative time. No finite reverse walk from this augmented board leads to a board with eight or fewer black sites. A reverse step is the usual ant step started one site behind the forward pose with opposite heading. Here the reverse ant starts at (0,−1) facing south.

The permanent gaps are a finite list plus diagonal rays. The accompanying generator checks their chart using ant.js. The tests use an integer encoding x + 4096y relative to a central offset in the finite computation. The induction on translated families is on the infinite lattice. The edges of the array are never used as boundary conditions for the ant.

## Classification and finite choices

Call a gap near when either absolute coordinate is at most 23. Every other gap is far. The program checks that every ray origin is outside both strips and that its step points outward on both coordinates. All the near sites therefore come from the finite list. All origins and finite gaps have sum of absolute coordinates at most 130.

For k from zero to three, enumerate every k-element set of near marks and set their colors immediately. No other near gap can be black. Postpone the remaining 3−k far marks until the reverse ant first reads them. The search tries each fresh far gap as the next insertion, following the ordinary walk through every earlier unmarked site. Any omitted marks only increase the true population until first read. Thus each prefix, every depth before insertion, and the possibility of never inserting the remaining marks are covered. A branch pruned by an invariant excludes completions with the full three marks, including completions with marks never touched.

## Line costs and extreme lines

The candidate's starting pose has both coordinates in [−23,23]. If a coordinate has magnitude at least 24, all nine lines at magnitudes 15 through 23 on that side acquire a correction difference of two. The reference marks have magnitude at most 14. This would cost at least 18 minus three, exceeding eight. At each heading the x and y parities must sum to the heading parity. The routine central minimizes the required marks on the central columns and rows separately for each of the eight compatible heading and parity choices. It includes all selected near marks on each applicable axis. All later insertions are far.

On either axis, compute a lower bound F on the cost of the already specified exterior marks. Each contributes a unit with sign given by the parity of the sum of its coordinates. With at most three terms there can be a saving of at most two units relative to counting them separately. This requires either two opposite signs on one line or all three signs on one line. The test allows a saving whenever either may occur. Marks shifted by the same parameters have fixed relative coordinates. A later mark with additional parameters can shift by arbitrary nonnegative multiples of the common step relative to the earlier one. The test relaxes some triple coincidences to mere divisibility, which can only weaken the bound.

The boundary argument of the earlier pair proof gives a further charge. If an actual read goes past the assigned support and past the central strip on a side, the eventual extreme line on that side is beyond both endpoint poses. Visits to the extreme line come in adjacent pairs. The first moment of the color bits XOR checkerboard parity changes strictly in one direction at each pair. Thus this line cannot be white at both ends. If white at the join, its residue is zero and at least two initial black marks are necessary there.

Let w count such overshot sides on an axis and r be the number of pending far marks. The exterior cost is at least F + 2w − r. Indeed each pending mark placed among previously charged lines can reduce their cost by at most one. On an overshot side with no new mark beyond the old support, the two-unit charge stands. With just one new mark there, its distinct line still costs one. With two or more the relaxed charge is at most zero. The sides are disjoint. Without boundary charges the cost also has the parity of the number of exterior terms modulo two when using minimum absolute residues. The code uses the stronger of these lower bounds. It rejects only if every compatible pose exceeds eight on at least one axis.

A separate joint test counts initial marks in all four coordinate parity classes. For pending far marks it tries all multisets of coordinate parity pairs, with repetitions. Their placeholder coordinates merely encode these parities and exterior status. Every actual placement is included in the relaxed line partitions. Either test may reject a branch.

For the joint check, group the exterior marks into lines of matching coordinate parity. Fixed coordinates coincide exactly when equal. For variable coordinates allow any coincidence consistent with parity. For each pose and line profile, distribute positive and negative units among lines so their differences have the specified residues. Remove one nonzero residue at a time, testing every allocation within budget. When only zero residues remain, the remaining signed total must be divisible by four. For each axis store a bit for each of the 495 possible quadruples of counts on even-even, even-odd, odd-even and odd-odd sites with sum at most eight. A feasible start must give a common bit on both axes at a compatible pose.

For finite placements all four sides may be used. When an independent translation parameter becomes active, the program forgets previous extrema and keeps only the new outward extrema thereafter. These translate as far as, or farther than, every assigned mark in that direction. An overshoot in the representative therefore persists. Short checks at the beginning of some fully assigned walks simply apply the same rule before attempting a longer simulation. They restore the board exactly.

## Unlimited time and distance

A simulated trace checks the population at each depth and ends only with a translated tail certificate. The proof is the eight-block argument in the earlier `pair/Proof.md`. Eight blocks of 208 moves must agree in positions and headings up to translation by D = (±4,±4). The final pose and gain of 24 are checked. Write h(z) = D·z/4. The last block must be strictly higher than the initial support, the inherited footprint and the reads through the first block. Shifting blocks two through seven onto three through eight gives equality of both colors and visited status on that upper region after translation. Thus the tail repeats with a gain of 24 per block.

Above the largest sum of absolute coordinates of a finite gap or ray origin, every gap is on a ray parallel to D with the same orientation. Gap status is stable under translation there. After a whole block of reads lies above both thresholds plus a margin of 170, a single block suffices to represent all subsequent choices of first contact. Each phase acquires an arbitrary nonnegative translation parameter. The margin affects only the number of finite cases.

Between a translated contact and the next decision the representative path must stay above the inherited threshold, up to a justified stop or a checked splice. For an infinite outward continuation the final drift must have nonnegative height. All independent parameters still in play must use the same D, checked explicitly when a new parameter is introduced. For nested parameters first apply the innermost shift and then the earlier ones. Each adds 24 marks per period and preserves the colors and fresh status needed by the next comparison. A newly placed mark moves with all prior parameters. A failure to certify one of these conditions counts as an unresolved branch.

## When a translated path returns

For a single active parameter the comparison uses the returning splice in the earlier `pair/Proof.md`. At the two cut times i and j = i + 208, the pose for parameter zero at i equals the pose for parameter one at j. The program computes their exact board difference by toggling one extra period, both placements of every shifted mark and all intervening reads in the two histories. The test apart verifies that the representative continuation from i misses every nonnegative translate of this difference, including on its infinite terminal tail. The cuts precede any loss of the local translation coupling. The population comparison at the cuts includes the 24 extra marks of the additional parent period.

It follows by induction that for parameter k the path after i is the block [i,j) translated successively by kD through D, then the original continuation from i. All the added blocks have the checked population lower bound. The program uses this directly after the last placement.

For 26 two-mark families on 9b there is still a third far mark available. Both marks move with the same parameter. Their distinct columns are west of −23, the step points west, and the minimum central column cost is at least five. The program requires a westward overshoot of both marks strictly before cut i. It also requires every representative read from i onward to have x strictly greater than the larger of the two marked x coordinates. It checks the entire trace from i and that the terminal drift points east. The splice transfers this inequality to every parameter because each copied block shifts west by at most the shift of the two marks.

A third far mark first read at or after i must then be on a third distinct exterior column east of both. The earlier extreme remains beyond all three marked columns to the west. This costs at least 5 + 3 + 2 = 10 initial marks on columns alone. Thus it suffices to try all third contacts strictly before i. If there is no third contact the unplaced mark only raises the population. This is the additional step that closes the returning two-mark families.

## Acceptance

The top-level `python3 replay.py` command runs these checks, including compilation and input generation. To run just the primary search, change to the `main` directory and execute the following.

```sh
set -eu
node generate.js ../ant.js
c++ -O3 -std=c++17 -UNDEBUG three.cpp -o three
for board in 9 9b 9c 9d 9e 9f 9g
do
  for k in 0 1 2 3
  do
    ./three "$board" "$k"
  done
done
```

Every board must complete all four near counts with zero unresolved branches. The reported moves count only the long traces, excluding short preliminary tests. The field min is the minimum in these traces at the indicated level. A sentinel 10000 means there was no trace at that level for these inputs when run is zero. The conclusion uses both the checks and the arguments above. This is a computer-assisted proof subject to review.

# Appendix B. Executable checks

Run `node location.js` to check the gap chart, geometry, pose costs and timing bounds for 9f and 9g, plus the seven-board reference data. This file is self-contained. The C++ searches in Appendix A are separate.

# Reference material

The [reference catalogue](https://github.com/nasqret/langton/blob/5197e740315cc467761206cbf83ae3b8219a371a/data/boards.json) supplies the seed names. Bartosz Naskręcki is credited for 9 and 9d through 9g, and Henrique Balieiro for 9b and 9c. See the [research discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8111457282) for the challenge. The enclosed `Gap-Checks/` directory contains the claims used in the reduction to three permanent gaps.
