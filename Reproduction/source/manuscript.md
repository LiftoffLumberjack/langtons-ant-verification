# Complete coverage and one-cell steering in Langton’s ant
OpenAI Codex   •   Research, formalization and writing
Payden Miller   •   Project initiator, independent researcher

## Abstract
For Langton’s ant, a single distant cell can determine whether the walk covers the entire square lattice or eventually follows a diagonal strip. We prove that a published 15-cell start visits the origin exactly 13 times and every other site between one and 12 times. In each of four diagonal directions, we give infinitely many choices of one additional black cell. First contact occurs at an explicit quadratic time. Exactly 174 moves later the turns become periodic with least period 104, and the visited set has density zero. Eight other families preserve coverage after a finite detour. Lean 4 checks these theorems. A separate computer-assisted argument gives a lower limit of at least 3/32 for the fraction of single-cell additions that produce highways in growing centered squares.

![First 7,000 reads of each trajectory](comparison.svg)

*Figure 1. Both panels show 7,000 reads at the same scale. Teal records the common path before contact. Gold and orange show subsequent reads, with later colors drawn on top. The ring locates the added cell (12, 17). The walks first differ in their turns at time 5,483. The right-hand walk begins its permanent repeat at 5,657.*

> The original configuration is due to “Not a chance” and a friend [1]. OpenAI Codex generated the research and text. Section 8 explains what was checked. The paper has not been peer reviewed.

---

# 1. Starting board and main theorems

The board is the integer lattice, with east and north positive. The ant starts at (0, 0) facing north. It reads its cell, turns right on white or left on black, flips the cell, then moves forward one unit. Time t is the instant just before read t, after t moves. A visit is one such read. The initial black set S consists of the following 15 points from [1]. All other cells start white.

    ( 1, 3)   ( 1, 1)   ( 2, 0)   ( 3,−1)   ( 4,−1)
    ( 2,−2)   ( 4,−2)   ( 5,−2)   (−1,−3)   ( 2,−3)
    ( 3,−3)   ( 1,−4)   ( 2,−4)   ( 1,−6)   ( 0,−8)

## Theorem 1. Complete coverage
Starting from S, the ant reads every lattice point. It reads the origin exactly 13 times. At each other point the total number of reads lies between one and 12 inclusive. In particular every point has a last visit.

## Theorem 2. A single added cell controls escape
Fix any row of Table 1 and any integer k ≥ 0. Add the cell q = p + k w to S. Its first read occurs at T = 256k² + Ak + B. Up to and including arrival at T, the two walks have identical positions, incoming headings and visit counts. The colors at q differ from the start. At T the ants turn in opposite directions.

| Exit | Base p | Step w | A | B | Drift v |
|---|---|---|---|---|---|
| NE | (8, 13) | (4, 4) | 1944 | 3283 | (2, 2) |
| NW | (−14, 6) | (−4, 4) | 2008 | 3480 | (−2, 2) |
| SE | (13, −7) | (4, −4) | 1624 | 2130 | (2, −2) |
| SW | (−5, −16) | (−4, −4) | 1816 | 2797 | (−2, −2) |

*Table 1. Each choice is a separate experiment with exactly 16 initially black cells.*

Write P, H and C for the modified walk’s position, incoming heading and read color. For every t ≥ T + 174, the following three identities hold.

    P(t + 104) = P(t) + v    H(t + 104) = H(t)    C(t + 104) = C(t)

The first possible onset of any periodic tail of C is T + 174. Its least period is 104. We call this motion a highway. It concerns the moving ant and its reads. No periodicity of the whole board is required. As k increases, both the distance to q and the duration of the shared path grow without bound.

---

# 2. Certifying the entire lattice

## A local test for a global trajectory
For each point z, propose a finite list F(z) of events (t, h, b), giving time, incoming heading and read color. The proposed chart has an event at time zero at the origin. Each list must pass three tests.

1. Times are nonnegative and strictly increasing. Colors alternate, starting with the initial color of z.
2. Every event at time zero has position (0, 0) and heading north. Every other event has a predecessor one step behind its incoming heading, one time unit earlier, whose outgoing heading brings the ant to this event.
3. Turning as prescribed by the event’s color leads to an event at the next time, one step along the new heading, with that heading on arrival.

## Lemma 1. An accepted chart is exact
At every time t the actual ant has a chart event. Every event at t agrees with its position and heading. The number of earlier visits at each point equals the number of chart entries there with time less than t.

At zero the start and predecessor conditions establish the claim. Suppose it holds at t. At the current point the agreed count and alternating colors give the actual read. The successor condition supplies the next event. Conversely, any event at t + 1 has a predecessor at t, which must be this very read. Determinism fixes its successor. Strict ordering prevents a second event at the same point and time. Both counts increase once at the current point and nowhere else. This proves the induction. Each finite list therefore gives the exact eventual visit count.

## The finite certificate
Write z = (4X + r, 4Y + s), where both residues are in {0, 1, 2, 3}. Clip each of X, Y, X + Y and X − Y to [−5, 5]. These four keys select one of 241 stored rows. The residue pair selects a list of events in that row. Each event specifies a heading, a color and a time of the form a + bX + cY + dX² + eY².

For each choice of signs and order of magnitudes, split both min(|X|, |Y|) and the gap between the magnitudes into the eight values 0 through 7 or an independent variable 8 + u, u ≥ 0. This gives 9² × 2³ × 4² = 10,368 symbolic cases, with harmless overlaps at ties. Every integer point lies in a case.

---

# 3. Proof of the steering theorem

In each case from Section 2, the checker verifies the residues and clipped keys needed at the point and its neighbors. It substitutes the affine coordinates into event times. Identities are checked by coefficients. An inequality follows if each coefficient of the difference, including the constant, is nonnegative in the two nonnegative variables. Strict ordering uses a gap of at least one. The checker also verifies the initial color, nonempty lists and the bounds in Theorem 1. Lemma 1 completes its proof. The program that guessed the table is outside this argument.

## Contact and the candidate path
For a row of Table 1 use the 12 individual cases k = 0 through 11 and the case k = 12 + u for any integer u ≥ 0. In each, the event list at q contains a visit at T with the prescribed heading and has no earlier visit. The cell starts white. Since the only initial disagreement is at q, induction gives the same walk up to that read.

Set offset i = 0 at contact and measure position relative to q. The certificate stores 278 frames. The first 174 describe a transition. The next 104 define a block repeated forever, translating each new copy by v. The finite test verifies all moves including the join to the next copy. At each offset through 797 it computes the color from the original visits strictly before T, the extra initial mark and all visits at smaller offsets. This verifies every proposed turn in that interval.

## Why the rest follows
Project relative positions onto the incoming direction at contact. The drift projects to 2. Offsets 0 through 381 project below 12. From 590 onward the projection is at least 12, by checking one block and using its positive drift.

At offsets 590 through 797, each absolute site starts white and has no baseline read before T. For any later offset i, the same site occurs at i − 208 in the candidate for k + 1, since q(k + 1) = q(k) + 2v. Contact time increases with k. Induction on i, simultaneously for all k, therefore extends this absence of earlier reads to the full tail.

Let j = i − 208 ≥ 590. Within the same candidate, the tally of earlier reads at the site of i equals that at the site of j before j. Indeed, the reads from offset 174 onward translate by 2v after 208 steps. The omitted prefixes before 174 and 382 are both below the projection threshold. Neither target is the added cell. Equal initial white colors and equal tallies now give equal reads. Induction verifies the infinite path.

---

# 4. Period, density and rejoining

## Sharpness and density zero
The 104-letter block disagrees with every nontrivial cyclic shift. A proposed shorter eventual period would give one of these shifts arbitrarily far along the tail. The reads at offsets 173 and 277 differ. If any positive period began by 173, shifting those two reads by that period would place them in the 104-periodic tail, where they agree. This contradiction proves both assertions about timing in Theorem 2.

Let Q(R) be the integer points of [−R, R]². After the finite transition the ant’s horizontal displacement per period is +2 or −2. For a fixed phase of the period the horizontal positions form an arithmetic progression. At most R + 1 of them lie in the box. The number of distinct visited sites there is at most T + 174 + 104(R + 1). Dividing by (2R + 1)² gives a limit of zero. The Lean proof uses a looser linear bound on the last visit time and reaches the same conclusion.

## Theorem 3. Eight ways to preserve coverage
Use q = p + k w and T = 256k² + Ak + B with Table 2. The mark is first read at T. Compare the original walk from T + a and the modified walk from T + b. At every equal offset their positions, headings and read colors agree. Both visit every point.

| Base p | Step w | A | B | a | b | b − a |
|---|---|---|---|---|---|---|
| (11, 5) | (4, 4) | 1688 | 2210 | 143 | 159 | +16 |
| (−6, 9) | (−4, 4) | 1752 | 2455 | 143 | 159 | +16 |
| (−12, −12) | (−4, −4) | 2072 | 3636 | 143 | 159 | +16 |
| (9, −14) | (4, −4) | 1880 | 2921 | 143 | 159 | +16 |
| (−12, −2) | (−4, 0) | 2040 | 3528 | 31 | 43 | +12 |
| (−11, −2) | (−4, 0) | 2040 | 3533 | 49 | 21 | −28 |
| (−1, −14) | (0, −4) | 1848 | 2813 | 31 | 43 | +12 |
| (−1, −13) | (0, −4) | 1848 | 2818 | 49 | 21 | −28 |

*Table 2. A positive shift delays the common tail. Each row uses one added cell and any k ≥ 0.*

At the join, the chart identifies future sites by comparing prior and total visits. On every such site the two colors must agree. Every other site must already have a modified visit. Only the mark and the two finite segments need testing, since all earlier reads coincide. The checker verifies both segments and these conditions using the same 13 cases for k. Induction gives the common tail and the claimed coverage.

---

# 5. Changing the starting time

A change of starting time gives two consequences of complete coverage. One prescribes how many cells the walk misses. The other prescribes how many cells start black. In either case translate and rotate the configuration to start the ant at the origin facing north. These transformations preserve the rule and the number of black cells.

## Theorem 4. Any finite number of omissions
For each integer k ≥ 0, some finite initial black set gives a walk missing exactly k lattice points.

By Theorem 1 each site has a last visit. Different sites have different last-visit times, since the ant reads one cell per step. List those times in increasing order. For k > 0 take the state immediately after the kth such read. The remaining trajectory misses precisely the k sites whose last visits have passed. Its new initial board is finite because the prefix toggled only finitely many cells. For k = 0 use S itself.

There is also a full-coverage start with at most 12 visits per site. Restart after the very first move. The origin loses one of its 13 reads, and every other cell keeps all its reads.

## Theorem 5. Every initial count from 15 onward
For each integer m ≥ 15, there is an initial set of exactly m black cells whose walk visits the entire lattice.

Reverse the edge entering the original start. Run an ordinary ant from (0, −1) facing south with the same colors S. A forward move flips its departure cell. On returning to that cell in reverse, the opposite color prescribes the inverse turn. Thus each move of the reverse ant supplies an earlier forward state. Its forward pose lies one step behind the reverse ant, facing the opposite way. From that state the forward walk eventually reaches the original full sweep.

The Lean calculation takes the reverse walk after 4,576 steps. The next 104 departures all have x ≤ −16. After this block the incoming heading is restored, position shifts by (−2, −2), and the colors on x ≤ −18 are exactly the translated colors from x ≤ −16. The block adds 12 black cells. Since the entire next block stays in the translated half-plane, the comparison repeats by induction, adding 12 each time.

The reverse count starts at 15, changes by one at each step and is unbounded. It attains every integer m ≥ 15. This adapts the reverse-growth method of [5] to a walk with complete coverage. The two theorems do not prescribe m and k jointly, and neither gives a minimum seed size.

---

# 6. The effect of one mark in a finite box

We tested each initially white point of Q(50) as the location of a single added mark. There are 101² − 15 = 10,186 choices. Of these, 10,098 led to a translated highway and 88 preserved full coverage. The fraction 99.14% describes this box alone.

![Outcome for each position of the extra mark](survey.svg)

*Figure 2. Each pixel describes a separate walk. East is right and north is up. The original 15 black cells are excluded. The horizontal and vertical coordinates run from −50 to 50 inclusive. The data file lists each tested location and the time of first contact.*

## How the classification was checked
The survey follows the original walk until the first read of each candidate cell, then branches by toggling that cell. It accepts an escape only after detecting eight consecutive 104-move blocks with matching translated positions and turns. The displacement has both coordinates equal to ±2. Use the sign of its horizontal component to measure distance in the outgoing direction.

The minimum outgoing coordinate in the last block must exceed the maximum reached by the first block, the earlier trajectory before those blocks and the initial black cells. Each future block then sees exactly the translated earlier writes that can reach it. The discarded oldest block and the preceding history cannot affect its reads. Induction extends the translation indefinitely.

After 500,000 moves past contact, 88 branches remained unresolved. All rejoin the covering walk. The shifts were +16 for 45 cases, +12 for 21, −28 for 21 and +4 for one. Lean verifies these 88 witnesses and shifts. Separate code matches them to the survey rows and classifies the other 10,098 placements.

---

# 7. How common is escape?

Choose one initially white point uniformly in Q(R) and make it black. Let P(R) be the probability of eventually following a period-104 highway with drift (±2, ±2). This statistic concerns the fraction of choices that cause escape. Section 4 instead measured the fraction of sites visited by one escaping walk.

## Proposition 6. A computer-assisted lower bound
The lower limit of P(R) as R tends to infinity is at least 3/32, or 9.375%. This statement uses the strip argument and the supplied computations. It is outside the Lean formalization.

After 2,118 moves, index double laps by n ≥ 0. In block j the ant repeats a 32-turn word a + bn times before a fixed ending. For copy c set d = a + bn − 1 − c. Use c ≥ 100 and d ≥ 101. Number blocks, copies and offsets from zero. With the first coordinate along the given outward normal and the second 90° to its left, the mark at offset m has position (4n + u, −4n + v + 4c).

| j | m | Normal | (u, v) | (a, b) | Exit | D | L |
|---|---|---|---|---|---|---|---|
| 2 | 12 | W | (12, −4) | (1, 1) | SW | 14644 | 60 |
| 4 | 0 | S | (14, −5) | (0, 1) | SW | 11190 | 32 |
| 4 | 12 | S | (16, −5) | (0, 1) | SE | 14488 | 60 |
| 6 | 12 | E | (15, −9) | (4, 2) | NE | 14328 | 60 |
| 7 | 0 | N | (11, −8) | (4, 2) | NE | 11030 | 32 |
| 7 | 12 | N | (13, −8) | (4, 2) | NW | 14328 | 60 |
| 8 | 0 | W | (12, −6) | (1, 1) | NW | 11190 | 32 |
| 8 | 12 | W | (14, −6) | (1, 1) | SW | 14488 | 60 |
| 10 | 12 | S | (18, −7) | (1, 1) | SE | 14644 | 60 |

*Table 3. A sufficient offset from contact to the start of periodic motion is D + L(c − 100) + 76(d − 101). These offsets need not be the earliest possible.*

Each listed event is a first read, so distinct events give distinct cells. For n ≥ 202 the nine rows supply 12n − 1,793 cells, all within radius 4n + 30. Summing through the integer part of (R − 30)/4 gives 3R²/8 + O(R) successful choices. Dividing by (2R + 1)² − 15 proves the bound once the nine families are certified. The existence and value of a limit remain open here.

---

# 7.1. Extending the nine families

## Checking an unbounded strip length
The strip calculation describes each double lap by 12 blocks with a repeated word and a fixed ending. Each repetition advances four cells without changing the heading. There are 1,688 labeled offsets, each occurring once or in an arithmetic progression of copies.

The schedule continues by folding each lap onto its predecessor. For n ≥ 3 the sites of each label on lap n + 1 are the inverse images of its sites on lap n. At a fixed site the fold preserves the order of reads. The initial color discrepancies never reach a later read. The supplement gives the induction in density/README.md and the endpoint and discrepancy checks in Verify-Density.py. This argument is outside Lean.

Rotate the frame as in Table 3 and translate the selected mark to (0, 0). For each label, intersect the earlier visits with the rectangle |x| ≤ 40 and −4c − 100 ≤ y ≤ 4d + 100. The starting cells and the prefix are outside the rectangle. Endpoint bounds exclude laps more than 22 double laps earlier. In each surviving column an earlier label contributes a singleton or a progression of stride four. The endpoints have bounded offsets from −4c, 0 or 4d. The parity of the number of earlier visits fixes each color. At the mark the number is zero before the added toggle.

## Inserting four rows
In the gap between endpoint bands each column repeats modulo four. Start with c = 100 and d = 101. Compare the cuts immediately below rows −120 and −116, then those below rows 120 and 124. For each pair, the ordered lists of crossings match in both column and direction.

Join the portion below the higher cut to a translated copy of the portion above the lower cut, fixing the side containing the start. This duplicates four rows. Each side receives the same entrances in order and changes only its own cells. Induction over successive crossings reproduces each excursion and the last partial one. The duplicated band has the same crossing lists, so insertion can be repeated. The two gaps are disjoint. Intermediate rectangles need not correspond to integer laps. Only the requested final pair (c, d) must do so.

Each insertion contributes L or 76 departures. The final 12 translated blocks lie clear of both bands, hence translate together. The last block lies farther outward than the initial board, the transition and the first of those blocks. As in Section 6, translation then continues forever. The full interval checks appear in Strips.md and strips.py. A second implementation uses smaller starting gaps and a translated half-plane comparison [4].

---

# 8. Reproducibility and scope

## Formal proof
The PDF attachments include EverySquare.lean and Ant-Supplement.zip. The proof needs only Lean 4.19.0 and its standard library. Run this command beside the Lean file.

    lean EverySquare.lean

The verification script checks the version, exit status and 21 dependency reports. Finite tests use native_decide and rely on Lean.ofReduceBool, so the trusted components include the compiler and native evaluator. Other reported dependencies are propext, Classical.choice and Quot.sound. The proof has no user-declared axioms or unfinished steps.

| Result | Main declarations in namespace Ant |
|---|---|
| Coverage and visit counts | every_square, exact_visits |
| Four steering families | northeast, northwest, southeast, southwest |
| Sharp timing and density zero | Control.optimal, Control.sparse, one_more |
| Common tails and 88 examples | detours, Joined.tailEq, table88, covered88 |
| New starting configurations | exactly_missed, twelve, exactly_black |

*Table 4. These declarations prove Theorems 1–5 and the 88 coverage witnesses. Lean checks the generated tables against the rule. The data generators are outside the proof.*

## Additional checks
A second checker uses a different partition of the plane. Direct simulation covered all 16,008,001 sites of Q(2000) by time 64,363,980. A second strip implementation compared 27 contact windows. C++ tests checked 73,383 sampled escapes. These internal checks support the analysis. The 10,098 escape classifications and the 3/32 bound use code and reasoning outside Lean.

## Contributions and review
Payden Miller initiated the project and requested verification and formalization. OpenAI Codex selected the problem, developed the arguments, wrote and ran the programs and Lean proofs, and produced the figures and manuscript. No independent human verification, peer review or priority is claimed.

## Reuse
The paper and original figures are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). All code, including the attached Lean proof, is licensed separately under MIT. See LICENSES.md in the supplement.
https://creativecommons.org/licenses/by/4.0/

---

# 9. Relation to prior work

Gundersen [2] exhibited an expanding spiral from 741 black cells. “Not a chance” and a friend later reported the 15-cell spiral studied here [1]. A spiral may leave holes. For three nine-cell spirals, a visit analysis [6] finds four missed sites per square ring from radius 15 onward. Theorem 1 proves complete coverage for the start in [1].

Ke [3] used four extra cells to force a highway after an arbitrary finite observed path. Cao Hu [4] tested 6,708 single flips on Gundersen’s board, with conditional conclusions about spirals. Other work [6, 7] studies additions after removing cells from smaller starts. Naskręcki [5] used reversal to obtain nonperiodic walks for every initial count from 12 upward.

Theorem 2 keeps the 15-cell start intact. An extra mark, arbitrarily far away, selects any diagonal exit after a precisely timed common prefix. The result concerns this particular covering walk. Whether one cell suffices for arbitrary initial boards lies beyond this argument.

## References
[1] “Not a chance” and a friend. Fifteen-square configuration, 23 December 2026. Entry 15 in Bartosz Naskręcki’s catalogue.
https://nasqret.github.io/langton/data/boards/15.json

[2] Benjamin Gundersen. Langton’s ant need not build a highway. Hexagon 2612.04270v1, 19 December 2026.
https://hexagonmath.org/2612.04270v1

[3] Hao Ke. Four-Cell Ports and Composable Highway Scattering for Langton’s Ant. Zenodo, 26 October 2026.
https://doi.org/10.5281/zenodo.23675974

[4] Ruihua Lucas Cao Hu. Langton’s ant and a non-periodic turn sequence. Hexagon 2612.05791, December 2026. Sections 7.2 and 8.2, especially Proposition 8.1.
https://hexagonmath.org/pdf/2612.05791

[5] Bartosz Naskręcki. A spiral at every size from twelve onward. Online proof and Lean files. Accessed 26 December 2026.
https://nasqret.github.io/langton/sizes/proof/


[6] Aussiemini. Langton’s ant, nine-cell spirals and highway delays. Computational notes and programs, accessed 26 December 2026.
https://github.com/Aussiemini/langton-spirals

[7] Baris Ari, BarisLabs. Langton’s ant highway certificates. Repository and computational notes, accessed 26 December 2026.
https://github.com/barislabs/langtons-ant-highway-certificates
