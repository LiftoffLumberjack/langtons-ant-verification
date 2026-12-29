# Proof of the family 124 threshold theorem

Use the rule, coordinates, eleven marks, added square and time convention in [README.md](README.md). All computations use integers. The C++ programs refuse to compile with assertions disabled. The proof uses the original turn-word argument for the eleven marks, an induction for the walk after first contact, and direct walks for the bounded part of the parameter domain.

## 1. First contact

The [turn-word proof](baseline/TurnWords.md) verifies the infinite unmodified walk. The [first-read proof](baseline/FirstReads.md) orders all earlier potential visits by solving the affine equations of its templates. For row 11, repeated part, offset 10, the template has position

$$
(-1,-24)+n(0,-4)+c(4,0).
$$

Set c=L. The uniform test in [replay.py](replay.py) uses L=32+i, H=32+j and n=64+i+j with i,j nonnegative. It proves that this event is the first visit, including for both counterexamples. Thus inserting the black mark immediately before that read produces exactly the original twelve-mark problem at this instant. Testing the color alone would miss a possible earlier even number of visits.

The prefix and n complete double laps take 6076+256n²+2584n moves. Rows 0 to 10 add 2643+480n. Add 32L+10 to obtain C. All times below are measured from C unless specified otherwise.

## 2. Partition and finite obligations

The old proof enlarges L and H together as independent variables. Near either lower edge, only one of those directions needs an infinite argument. Freezing the other parameter removes its cuts entirely. This gives the following disjoint partition.

| Region | Representatives | Allowed increases | Count |
|---|---|---|---:|
| L ≥ 144 and H ≥ 127 | (144,127), (144,129) | (4i,4j) | 2 |
| L < 144 and H ≥ 127 | Every L from 44 to 140 by four, paired with 127 and 129 | (0,4j) | 50 |
| L ≥ 144 and H < 127 | 144 paired with each odd H from 37 to 125 | (4i,0) | 45 |
| L < 144 and H < 127 | Every permitted pair in the finite corner | (0,0) | 1,125 |

Here i,j are arbitrary nonnegative integers and the lower limits and congruences of the theorem always apply. Odd numbers at least 127 begin at either 127 or 129 modulo four. The two narrower regions therefore have no gaps at their seams. The routines in [replay.py](replay.py) compare the complete sets of representatives and finite pairs to this partition, rejecting missing or duplicated entries.

In the first three regions, [Strips.cpp](Strips.cpp) simulates the eleven-square start from time zero and stores the black set at the beginning of each needed odd double lap. The smallest base index is 171 and the largest sampled index is 473. The function sample restores that state, runs the partial lap to q and flips the mark there. The base has coordinates (l,h), with N=l+h. Write L=l+4i and H=h+4j, taking a frozen index to be zero. The code uses width 8 for an active variable and 0 for a frozen one.

## 3. Inserting strips without merging sites

The footprint consists of every contact-black site and every position through the end of the checked walk, including the terminal pose. For each such site z the function tag gives integer vectors A and B and possibly a strip type and direction D. Its images are

$$
z+8iA+8jB+8kD.
$$

An ordinary site takes k=0. A type 0 site takes every k from 0 to i, and a type 1 site every k from 0 to j. A second strip assignment at one site causes rejection. The vectors for frozen variables are zero. The tag rule is evaluated only at the representatives. No rule about which side of a diagonal an enlarged point should lie on is assumed.

On x<0 the primary coordinate is x. On x≥0 it is y. Each active primary cut copies a band of eight consecutive absolute coordinates, beginning at the given start.

| Side | Starts for L | Starts for H |
|---|---|---|
| Left | l and 4N−a | 2l+h and 2l+3h |
| Right | 4h+l and 4h+3l | h and 3h |

Take a=218 for h from 37 through 45 and a=250 otherwise. Moving the last cut 32 columns farther from the origin avoids a crossing conflict at the lowest heights. The diagonal tolerance in tag is 55 if h≤45 or h≡3 modulo 4, and 60 otherwise. With one parameter frozen only the other two cuts per side remain. The full secondary-coordinate rules, including the width-16 horizontal band, are given in tag. The purpose of those rules is to supply witnesses. The tests described below establish the properties needed from them.

**Injectivity.** The function separate checks the direction of horizontal motion, so the two half-planes remain disjoint. For each side it checks that all active primary intervals are positive and disjoint. It counts the intervals already passed and verifies the predicted primary translation and copy direction at every footprint point. Within an interval the residue modulo eight determines the original primary coordinate, and the quotient after subtracting earlier expansions determines the copy. Between intervals the shifts are constant. Hence an enlarged primary coordinate determines its original coordinate and, when copied in the primary direction, the shared copy index.

Within one primary fiber, sort the original sites by secondary coordinate. For consecutive unequal tags, separate checks that the maximum secondary displacement of the earlier site is at most the minimum for the later one. It does this separately for both variables. For a shared primary copy index compare at both endpoints of its range, which suffices by linearity. For independently copied secondary sites use the worst endpoint for each site. The original positive gap therefore persists. Equal tags translate together except for pure secondary copies. In that case the sites in the run lie in the same recorded interval of width 8 or 16 and have distinct residues modulo that width. Different copies of one site differ by a nonzero vector. These facts prove injectivity on the whole footprint.

## 4. Why 26 contact boards in each active direction suffice

Encode a finite black set by its Laurent polynomial in the rational function field over the field of two elements, with a monomial X^x Y^y for each black (x,y). Flipping adds a monomial. Translation multiplies by one. The encoding is injective because distinct Laurent monomials are linearly independent over the base field. No numerical substitution or hash is used.

Fix one active index t and hold the other constant. For a letter in a repeated 32-step word of double lap s, its total contribution to the flips in that lap is

$$
U V^s \sum_{c=0}^{a+bs-1} J^c
= U V^s (1+J^{a+bs})/(1+J).
$$

Here U, V and J are the monomials of the base position, displacement per lap and displacement per copy, respectively. The copy displacement has magnitude four along one axis, so J differs from 1. The verified templates give endpoint velocities for V and V times J to the power b with both components in {−4,0,4}. Fixed letters have just one endpoint. These checks are repeated by replay.py. Summing over the completed laps s=0 through n−1 gives constants and exponentials in t. A unit ratio contributes n modulo two, which is annihilated by two differences. The prefix is constant. The completed rows of the partial lap have the same endpoint form. Row 11 stops after L copies and ten further letters. Its endpoints have velocities from (0,−4) and (4,−4) before multiplication by the growth step four. The inserted mark has the same allowed velocities.

For the proposed board each ordinary image is exponential. A copied strip in the moving variable is another geometric sum with nontrivial ratio, this time with t+1 terms. A strip of the other type contributes a fixed number of exponentials. The checks of both endpoints in separate bound every velocity component by 16 in steps of eight. The true and proposed boards therefore share the following monic annihilator of degree 26, with E the forward shift.

$$
(E-1)\prod_{a=-2}^{2}\prod_{b=-2}^{2}(E-X^{8a}Y^{8b}).
$$

The extra factor at 1 handles a unit ratio in the complete-lap sum. Because the polynomial is monic, agreement for t=0 through 25 implies agreement at every nonnegative index. In two dimensions extend first along each sampled column and then across the other variable. The position is affine and the heading fixed by the template.

The routine prior compares the complete reconstructed black set to the exact replayed contact board by consuming each predicted black site once and checking that none remain. The base agrees by construction. Counting those bases, the checks cover 2×676+95×26=3,822 board instances. Injectivity makes the initially white footprint sites unambiguously white as well.

## 5. Why the walks extend

An ordinary segment translates rigidly. Inside a strip every copy likewise translates rigidly. The remaining question is how to join them while preserving the order of the flips.

The function pump checks every edge where the tag changes. Exactly one endpoint must be in a strip. The other must have the ordinary shift on the appropriate side, and the edge must straddle exactly the indicated cut. An ordinary-to-ordinary change of displacement or a direct step between different strips is rejected. Group successive crossing events that refer to the same strip tag, retaining any intervening segments. The first and last positions of the whole walk are ordinary. Each group can be taken from just before its first crossing through just after its last crossing, with ordinary segments between groups.

For a group, record each crossing by departure position and step direction. Translate the records at the far edge back through one strip width. The two resulting lists must be identical **in chronological order**, including direction. Thus an outgoing step on either copy matches the incoming position and heading required at the corresponding edge of the next copy.

To see that insertion neither loses segments nor creates detached loops, cut one copy of the group at its far edge and a second translated copy at its near edge. Keep the near part of the first and the far part of the second. They have the same ordered interface records. Starting on the prescribed side, take the next segment on that side until its next crossing, consume the matching record on the other side and continue there. After r crossings both lists have consumed exactly their first r records. The direction of the next record fixes the side, and after the final record the retained terminal segment has the prescribed endpoint. For an empty interface all of the path lies on its specified side. This construction uses each retained segment once in its original local order. The external lists are unchanged up to translation, so it can be iterated. The crossings at the two distinct edges of a strip are separated by at least its width.

The ordinary pieces receive the shifts checked at their adjoining edges. Distinct groups keep their order even if they revisit the same site. Thus each image of each read site has precisely the original ordered visits with the same incoming headings. Section 3 excludes collisions and section 4 supplies the initial colors. Induction on successive reads now gives the actual Langton walk. Every read in a type 0 strip contributes i extra moves, and each in a type 1 strip contributes j extra moves.

## 6. Infinite repetition and the earliest move

Let U and V denote the states of the board before and after a 104-step block. Suppose its ending pose is its initial pose translated by d with the same heading. Require for every read z of the block and every nonnegative integer m that

$$
U(z+md)=V(z+(m+1)d).
$$

The union of the forward rays contains its translate. The next block therefore has the same reads and flips translated by d. On the translated rays the end boards also match after these corresponding flips. Repeating this argument proves permanence. For finite boards it suffices to check each ray until it leaves both supports for good.

The function travel checks this condition for a representative block and continues for 50 further blocks. Consider the final block. By induction it also satisfies the forward test. The function onset requires the leftward choice of half-plane and d=(−2,−2). Let x* be the largest horizontal coordinate of a read in the final block. Every read on the recorded walk with x≤x* has the same ordinary tag as the end, giving displacement (−16i−16j,0). There is no contact-black point that far left. No image moves farther left than this common displacement by the velocity bounds. Consequently, throughout the half-plane x≤x*−16i−16j, both boards for the enlarged final block are exact translations of the representative boards. Each forward ray stays in that half-plane. The test transfers, establishing the infinite tail for every enlargement.

For d=(−2,−2), onset works backwards from the final block while the pose 104 steps later is the current pose plus d. It requires a failure at the preceding step and tests a single ordinary tag on the whole suffix including that failure. No insertions occur there. On the base walk it checks time 4622l+5586h+436587, position (−4N−39,123) and north heading. Prior to onset the checker counts 18,488 strip reads for each active L direction and 22,344 for each active H direction. The time increment is

$$
18488i+22344j=4622(4i)+5586(4j).
$$

Adding the common horizontal displacement gives exactly the claimed position. The preceding failure precludes any earlier beginning of this permanent translation. In fact the previous outgoing heading fixes the previous position from the next position, so a mismatch one step earlier at otherwise translated poses also witnesses a mismatch of the preceding turn.

## 7. Finite corner and sharpness

[Corner.cpp](Corner.cpp) uses no lap cache or strip assignments. For each pair in the rectangle it starts with the twelve black sites, checks that q is absent from the path before C and present at C, and checks the claimed pose at C+T. It then tests the 104-step displacement and heading, failure one move earlier, and the full forward-ray condition at C+T. The low bit of each cell stores its current color. During the block the next bit accumulates flip parity, so their XOR recovers the previous color. Every access by the walk for a passing case is inside the checked square. Along (−2,−2) both coordinates decrease and cannot reenter the square once they leave. This supplies the proof for each of the 1,125 corner cases. The 1,125 simulations take 11,141,613,750 moves in total, counting the last verification block of each one. Another 16 walks test examples already covered by induction.

For the two excluded pairs the direct C++ check instead requires a mismatch at the predicted pose. It allows a sparse overflow region for these two cases only. At fewer than three million moves per example the stride of 100,000,000 in that key separates all possible coordinates.

[boundary.py](boundary.py) repeats these examples independently with an unbounded set of coordinate pairs. It verifies a block at the predicted time with d=(2,−2). The symmetric difference between its start board and its end board pulled back by d must be disjoint from all read rays. Such a ray is specified by x+y, the parity of x, and a lower bound on x. For each key the minimum starting x gives the union of those rays, so the finite set comparison is exact. The script records the last failed pose comparison up to the end of the block. Permanence then puts the first move of that highway immediately after this failure. The results are in [boundary.txt](boundary.txt). In particular the two examples cannot later acquire the opposite 104-step drift.

## 8. Ray bookkeeping

For an input progression (x,y)+k(dx,dy), write

$$
L=(x+1)/4,\quad H=(-x-y-25)/4,\quad
\Delta L=dx/4,\quad \Delta H=(-dx-dy)/4.
$$

The inverse formulas show that the whole progression lies in the theorem whenever its first pair satisfies both bounds and congruences and its increments are nonnegative multiples of four and two, respectively. The exact test in [inventory.py](inventory.py) also checks the embedding of every input tail into its source row. Among 46,605 input tails, 50 have qualifying increments (0,4) and 45 have (4,0). The script deletes only these full progressions. A previously open row closes exactly when no tail remains in its list. This removes the last two tails on each of rows 6809, 6813, 6817, 6821, 6825 and 6829. The six closures rely on the earlier treatment of the remaining sites on each of those rows.

These statements use the three published input tables supplied in the inventory folder. They make no completeness claim about other searches or further results on other branches of the project.
