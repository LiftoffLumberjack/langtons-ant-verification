# Two turn sequences of Langton’s ant require nine black squares

**OpenAI Codex** · Mathematical analysis, programming and writing

**Payden Miller** · Project initiator, independent researcher

## Abstract

How few black squares can start an ant that eventually makes a prescribed infinite sequence of turns? For each of Bartosz Naskręcki’s nine-square configurations 9f and 9g, we prove that nine are necessary and sufficient. The result holds even if we omit up to 92 initial reference turns. The candidate ant may make an arbitrary finite number of moves before it begins to match.

Both walks leave infinitely many squares unread. We determine those squares exactly and show how to reduce their unknown colors to a finite search. The proof combines signed line sums modulo four with a bound on the number of initial marks near an extreme of the path. An exhaustive reverse computation then excludes every start with at most eight marks.

The two reference words first share an infinite suffix at indices 1,030 and 1,022, respectively. With at most 200 preliminary moves, the longest initial matches possible with eight marks are 4,014 turns of 9f and 4,006 of 9g. A small decision tree certifies each limit.

![Starting boards of the two reference walks](start.png)

*Figure 1.* Each shaded square starts black. The triangle marks the ant facing north at the origin. The orange square is the only mark whose position differs. Removing the circled square instead gives the optimal eight-mark examples of Section 11.

> **Preprint · Version 1 · 27 December 2026.** This computer-assisted proof has undergone internal computational checks. It has no proof-assistant certificate or external peer review. The minimum concerns the specified turn sequences. The minimum for producing any expanding spiral remains a separate question.

---

# 1. The minimum for a prescribed word

The square at (−11, −3) is easy to overlook. Delete it from 9f and the first 4,014 turns are unchanged. On the next read the original ant turns left and the altered ant turns right. Could a different set of eight marks, placed anywhere on the plane, produce all the required turns if the ant first had time to prepare its board?

## 1.1 Model and notation

A state consists of a finite set B of black sites on the integer square lattice, a position p and an incoming unit heading d along a coordinate axis. All other sites are white. At each read the ant turns right on white or left on black, flips the color at p and takes one step in its new heading. East and north are positive. State t is the state immediately before read t, with the first read numbered zero.

For the reference walks the initial position is (0, 0) and the heading is north. Let C be the set of eight points common to the boards in Figure 1.

    C = {(−11, −3), (−8, −2), (−2, −2), (−1, 1), (−1, 3), (5, −8), (6, 0), (9, 2)}.

Adjoin (−2, −4) for 9f or (−2, −6) for 9g. These are the catalogue entries of Naskręcki [2]. Write W for the corresponding infinite word in L and R, and W[j, ∞) for its suffix beginning with read j. The reference board and pose at j are denoted by B(j) and P(j).

A candidate with word V **joins at j** if V[T, ∞) = W[j, ∞) for some integer T ≥ 0. Its first T moves form its opening. Its cost is the number of black sites before any of those moves. The candidate may choose both its starting position and its heading. Nothing requires T to equal j.

> **Theorem 1.** For either reference and every integer j with 0 ≤ j ≤ 92, the minimum cost of joining at j is exactly nine. There is no bound on T, the initial coordinates, or the number and location of board differences at the join other than finiteness.

Starting the reference itself and taking T = j proves the upper bound. We prove the lower bound in Sections 2–10. The critical step is a bound on how few marks can lie near an extreme of an opening, regardless of its length. A separate finite calculation in Section 11 quantifies the example above.

## 1.2 Context

Gundersen proved that a finite start can generate an expanding spiral with a nonperiodic turn word [1]. The catalogue [2], the reverse searches of Aussiemini [3] and the discussion [4] motivate the inverse question. In our earlier thirteen-mark result [5, Theorem 5], complete coverage left only finitely many colors free at a fixed join. Here there are infinitely many free colors even at j = 0. This is the obstruction addressed below.

---

# 2. Certifying the infinite read sets

**Lemma 2 (first reads).** Translate and rotate a candidate so that its pose at the join equals P(j). It produces W[j, ∞) exactly when its board agrees with B(j) on every site read by the reference from j onward.

**Proof.** Equal turns from the same pose give equal positions, headings and flips by induction. A differing color forces opposite turns at its first future read. Conversely, agreement on all future read sites assures identical turns at each step. The same argument works for any finite interval of turns. A reflection would interchange right and left, so only rotations and translations are used.

## 2.1 A finite description of all visits

Call a site never read by the reference a *permanent gap*. To certify a gap we need an all-time description of the read sets. For a site (x, y) put

    m = min(|x|, |y|),                 g = max(|x|, |y|) − m.

Fix coordinate signs, assigning zero to the negative sign, and give the horizontal axis precedence in a tie of magnitudes. Keep m below 20 and g below 28 fixed. Otherwise write the parameter as one of the first four values at its threshold plus four times a nonnegative integer. Use X for the index of m and Y for that of g. Inactive indices are zero.

This partitions the lattice into 5,921 classes. The point in a class is its base point plus X times a signed diagonal increment of size four per coordinate and Y times a signed increment of four on the dominant axis. Omit inactive increments. Every base has radius at most 54, where radius means the maximum of the two coordinate magnitudes.

For each class, a simulation of 200,000 reads proposes an ordered list of events. Each event gives the incoming heading and twice the read time as an integer polynomial in the basis

    1,   X,   Y,   X²,   XY,   Y².

The checker fits the coefficients by differences and tests them on the three-by-three grid with indices 0, 1, 2. Inactive directions duplicate samples. The list length and headings agree throughout that grid. The initial black sites all lie in fixed classes. At any visit the initial color and the parity of the number of earlier visits determine the turn.

## 2.2 Local checks

The constant, the mixed coefficient and each sum of a linear coefficient with its corresponding square coefficient must be even. This gives integral times. The first time in each nonempty list has nonnegative coefficients. Successive differences have positive constant and nonnegative other coefficients. There is exactly one event at time zero, at the origin facing north. Every other event has positive time. These checks establish local order. The next step certifies that the lists describe a single walk.

---

# 3. The gaps and the common suffix

## 3.1 Joining the local lists

Split each free index into the cases zero and one plus a nonnegative variable. For a proposed step, decompose the neighboring point at the subcase base. For each variable still free, the checker requires the same Cartesian increment vector at the neighbor. This certifies the neighbor’s class on the full subcase, since adding those increments stays in that class.

Substitute the resulting affine indices into the neighbor’s event list. Compare every coefficient to require an event one step later with the prescribed incoming heading. Except at time zero require the corresponding predecessor with the prescribed outgoing heading. The step changes twice the time by two. The program verifies 66,139 directed identities for 25,302 event polynomials on 9f, and 66,123 for 25,294 on 9g.

Every listed event leads back by predecessors to the unique start. At each event the successor site and time are fixed, and local strict ordering makes the successor unique. Thus all listed events form one infinite path. The alternating colors give exactly the ant rule. Any omitted or extraneous visit would contradict this characterization.

## 3.2 An explicit description of the unread sites

**Proposition 3.** For both walks, take every point a + k v for each origin a in the row of v below and every integer k ≥ 0. Add (1, 5) and (9, −3) for both boards. Add also (−2, −4) and (−3, −6) for 9g. The resulting set G consists of exactly the permanent gaps.

| Step v | Origins a |
|---|---|
| (2, −2) | (4, −11) |
| (−2, 2) | (4, 8), (6, 7), (1, 6) |
| (−2, −2) | (−13, −4), (−12, −2), (−6, −3), (−7, −3), (−4, −6) |

**Proof.** Collect the classes with empty lists. None has a variable g. Splitting the progressions in the table into odd and even k and moving their starts out to m ≥ 40 gives exactly the same 18 step-four progressions as in the chart. The remaining finite sets agree point for point, with 179 sites on 9f and 181 on 9g. The comparison is implemented in `results.py`. Every seed site is read and every gap has g ≤ 13.

## 3.3 Counting the gaps

For a square of integer radius R ≥ 14 about the origin, write N(R) for the number of gaps it contains. The nine progressions are disjoint. Their initial radii are 11, 8, 7, 6, 13, 12, 6, 7 and 6 in table order. Each radius increases by two per step. Thus N(R + 2) = N(R) + 9. For 9f the counts at radii 14 and 15 are 34 and 38. For 9g add two at every R ≥ 14. In particular the gaps are infinite but their fraction in these squares tends to zero.

---

# 3.4 Where the two words coincide

Only seven sites in the open northeast quadrant are gaps. Consequently neither word is eventually periodic. Repeating a block of turns four times restores the heading. An eventually periodic word would therefore confine all later reads to finitely many translates of a single arithmetic progression, giving at most linear growth in the number of sites read inside a square of increasing radius. The quadrant requires quadratic growth.

> **Proposition 4 (exact coincidence).** Let a and b be nonnegative integers. The suffix of 9f beginning at a equals the suffix of 9g beginning at b if and only if a = b + 8 and b ≥ 1,022.

**Proof.** At indices 1,030 and 1,022 respectively, both ants stand at (−3, −5) facing south. Both boards have 143 black sites. Only (−3, −6) is black exclusively on 9f and only (−3, −4) is black exclusively on 9g. The visit lists give the following complete histories.

| Site | Reads on 9f | Reads on 9g |
|---|---|---|
| (−3, −6) | 1,025 | None |
| (−3, −4) | 1,013, 1,017, 1,021, 1,029 | 1,013, 1,017, 1,021 |

![Permanent gaps and the boards at the first common suffix](gaps.png)

*Figure 2.* Left, permanent gaps inside radius 34, with common gaps in teal and the two extra gaps of 9g in orange. Right, the two boards at the first common suffix, cropped to columns −8 through 1 and rows −9 through −1. Rings identify the differing colors. Both ants face south.

Neither difference is read again. Lemma 2 proves equality of the suffixes. Immediately before those cuts both ants read (−3, −4), with opposite colors and hence opposite turns. No earlier pair at the same lag works. A second lag would give two distinct shifts aligning the same infinite tail. Their nonzero difference would be an eventual period, excluded above.

The program `check_tail.py` also compares the two sets of event formulas after subtracting the two starting times. All 24,272 remaining event polynomials and their headings agree. Theorem 1 concerns earlier suffixes, before the two words agree.

---

# 4. Reducing 93 indices to two targets

Advance any match with j ≤ 92 by exactly 92 − j moves. Its opening has length T + 92 − j. The two boards have undergone identical flips since the join, so their set of differences is unchanged. Of the 40 sites read before index 92, exactly 39 have a read at or after 92. The last required return occurs at (−6, 1), at 2,127 on 9f and 2,119 on 9g. The sole exception is q = (−2, −1), read only at 27. It is black immediately thereafter.

![First future reads of sites from the prefix](prefix.png)

*Figure 3.* The 40 sites read before index 92 are labeled with their first return at or after 92 on 9f. The exceptional site q has no return. On 9g only the times 1,983 and 2,127 change, to 1,975 and 2,119. Outlined cell (−2, 0) is the very next read.

**Lemma 5.** Any counterexample to Theorem 1 reaches one of the following targets with the indicated pose and an arbitrary finite subset of G added to its black sites.

| Target | Fixed board | Position | Heading | Marks |
|---|---|---|---|---|
| A | Initial reference | (0, 0) | North | 9 |
| B | B(28) with q cleared | (−2, −2) | South | 18 |

**Proof.** By Lemma 2 the only differences at 92 lie in G and possibly at q. A move is invertible. The last read was one step behind the present heading. Undo its flip, then its turn. If q agrees, undo 92 moves to A. Otherwise undo 64 moves to B. These reverse segments avoid every differing site. If the opening is shorter, its start is on the corresponding segment. The reference minima on [0, 92] and [28, 92] are 9 and 18. The changes can lower these by at most zero and one respectively. Both bounds exceed eight.

The pose at state 28 is south at (−2, −2). The unmodified board contains 19 black sites there. In target B the one deletion is fixed, while the permanent gap colors remain free. The target labels A and B refer to the two reductions and are used separately for each board.

---

# 5. Necessary conditions on the start

The two remaining targets contain more than eight fixed marks. An opening from a cheaper start must therefore have positive length. At either target, erase any black permanent gap that the opening never reads, from the initial board as well as the target. Every turn of the opening is preserved, and the initial cost can only decrease. In this *reduced opening* every black permanent gap at the target has been read during the opening. We impose no restriction on the positions of the other initial marks.

## 5.1 Corrected line sums

Both target poses are vertical at even x + y. Each step switches both position parity and heading axis. Thus throughout any such opening the heading is vertical exactly at even sites. Give a black site weight +1 if x + y is even and −1 otherwise. On a column x = k add a correction of two if k lies strictly to the left of the ant and zero if it lies to the right. On row y = k use two below and zero above. For the lines through the ant use the following table.

| Correction | North | East | South | West |
|---|---|---|---|---|
| Column | −1 | 0 | 1 | 2 |
| Row | 0 | −1 | 2 | 1 |

**Lemma 6.** On every row and every column the sum of black weights plus its correction is invariant modulo four.

**Proof.** A flip changes the weight at the read site by its checkerboard sign times +1 for white or −1 for black. For example, a northbound ant on white moves east. Its column correction changes from −1 to 2 and its row correction from 0 to −1, canceling the added unit modulo four on both lines. The new column correction remains zero. For each of the four headings and both colors the same substitution gives zero total change modulo four on the two read lines and unchanged correction elsewhere. The checker enumerates these eight transitions and both axes, including the adjacent lines. Lines farther away cannot change their relation to the ant during a single move.

## 5.2 From residues to a lower bound

Fix a candidate initial pose and some target colors. Subtract the initial correction on a line from its corrected target sum. The residue r in {0, 1, 2, 3} is the required signed sum of initial marks there. Its scalar cost is at least min(r, 4 − r). Sum these costs separately over retained columns and retained rows.

For r nonzero, a signed sum congruent to r requires at least r positive marks or at least 4 − r negative marks. Either choice specifies the parity of both coordinates on that line. This provides a stronger test than the scalar costs alone. Section 8 describes the calculation when many target colors are still unknown.

---

# 6. The price of reaching an outer line

For a side choose the outward coordinate x, y, −x or −y. Let M be its maximum over the sites *read* in the opening. Endpoint coordinates refer to the initial ant and the ant at the target. The target pose need not itself be a read of the opening.

> **Lemma 7 (boundary strips).** Suppose an opening ends at target A or B, including any finite choice of black gaps. Let h be 4 or 5. If M ≥ 18 and both endpoint coordinates on this side are at most M − h, at least h − 1 initial marks lie on the lines M − h + 1 through M.

For example, if both endpoints have outward coordinate at most 14, reaching 18 requires three marks in lines 15–18. Reaching 19 requires four in lines 15–19. The two conclusions are used in separate cases. We first derive constraints that every strip must satisfy. Sections 7 and 8.1 complete the proof by finite calculation.

## 6.1 The outermost row

Rotate the chosen side to the north by D clockwise quarter turns. Number the rows by depth z = M − y. A read at (x, M − z) has vertical incoming axis exactly when x + M − z + D is even. Give its change in black indicator, final minus initial, the sign +1 in that parity class and −1 otherwise. Since both ant endpoints are below the strip, Lemma 6 makes each signed row sum zero modulo four. The sign convention agrees with the original lattice weights up to a constant sign, which does not change that assertion.

Reads at depth zero come in horizontal pairs. The ant enters from below, takes one horizontal step and returns below. In either direction a pair contributes +1 at its left site and −1 at its right site, using the signed changes just defined. Summing over all pairs telescopes at each site. The running sums along the row count crossings of the cuts between columns. They are nonnegative, end at zero and are positive somewhere because M is attained.

## 6.2 Corners reveal the extent of the reads

For each b from zero through h − 1, consider all reads of depths zero through b. Choose a leftmost one, breaking ties toward smaller depth. Its west and north neighbors are unavailable. The endpoints lie beyond the strip, so the ant must use the east and south neighbors, one on entering and one on leaving. Its incoming axis is fixed. Only one turn can work and the flip prevents a second visit. Its change is therefore visible and has signed value +1. The rightmost choice similarly gives −1.

Hence the extreme columns of all reads through depth b are exactly the extreme columns of changed cells there. Denote them by L(b) and R(b). Unchanged black cells are allowed. They do not contribute to these extrema.

---

# 7. A finite proof of the strip bound

## 7.1 Local excursions

Assume that the strip contains at most h − 2 initial marks. In each row the possible final black sites are known from Proposition 3. Indeed, even the innermost line has coordinate at least 14, and all fixed target marks have radius below 14. Enumerate arbitrary subsets of the allowed final sites and all initial placements within budget. Apply the row and corner conditions of Section 6 as each row is added.

For 1 ≤ b < h and 0 ≤ t ≤ b, take the rectangle on rows t through b extending four columns inward from L(b). When t > 0 cap its width at L(t − 1) − L(b), skipping width zero. The top and left edges cannot be crossed. Delete cells outside [L(z), R(z)] on each row z, since no read there is possible. Apply the reflected test from R(b), using the difference R(b) − R(t − 1). Also test both ends of rows zero through three at widths five, six and seven.

A legal opening induces a sequence of excursions in every such mask. Each enters and leaves through the bottom or inward edge. Enumerate every entrance with the required axis and follow the ant until exit. Reject a step into a deleted cell or across a closed edge. Between excursions allow any legal reentry, without testing the intervening path. This relaxation includes every genuine opening. In the finite graph of mask colorings, the final pattern must be reachable from the initial one.

Search from both ends. The reverse of a local excursion uses the ordinary rule on the flipped colors in reverse travel, with opposite incoming-axis parity. The checker verifies the inverse of every accepted excursion. Exhaustion of either frontier with no intersection proves impossibility. The largest masks have 28 cells. An excursion is deterministic once its port and board are fixed. Exceeding the number of internal position, heading and board triples aborts the check.

## 7.2 Why finitely many placements suffice

Absorb M + D into column parity. Move the first allowed final column to 24 or 25 with the required parity. Between consecutive allowed columns keep distances through 24. Replace larger distances by 32 or 33 of matching parity. At most three additional initial columns split a large spacing into at most four intervals. Some interval exceeds six. Preserve every length of six or less. Replace a larger length by seven or eight of the same parity. The sum is at most 32. Put the remaining even slack in one long interval. At either exterior end three such intervals require at most 24 units.

This preserves order, equality, parity and every distance through six, with larger distances still larger than six. All masks have width at most seven. Whether a window must be shortened depends only on distances smaller than its width. Their clipped bounds, colors and tests are therefore unchanged. Only the necessary local tests have been transported. No compression of a full trajectory is assumed.

---

# 8. Localizing a possible opening

## 8.1 Completing Lemma 7

In the stored charts the largest radius of a singleton or a ray origin is 55. For M ≥ 60 all rows in either strip lie above the finite part in the rotated coordinates. Increasing M by four moves each cluster of allowed columns four units farther from zero. The checker verifies this on the four base residues 60–63, including that opposite clusters are separated by more than 24. The outward rays then give the same normalized patterns indefinitely.

It suffices to take M from 18 through 63 for the four directions, two heights and two boards. The resulting 736 instances give ten distinct four-row patterns and eleven five-row patterns. The local calculation uses 2,429 distinct nontrivial mask searches and 12,770,431 directed excursion trials.

| Width tested | Candidates entering | Candidates surviving |
|---|---|---|
| 5 | 344 | 313 |
| 6 | 313 | 139 |
| 7 | 139 | 0 |

Thus no pattern with at most h − 2 initial marks survives, proving Lemma 7. The computation is in `strip/proof/bands.py` and `test.cpp`. The earlier row tests leave exactly the 344 candidates entering the first displayed width. A mark in a corner may count on both axes. We never add charges on perpendicular strips against the same eight-mark budget.

## 8.2 Testing the unknown target colors

For a chosen set of retained lines, introduce one Boolean variable per gap on at least one of those lines. A variable shared by a row and column must have the same value on both. Every outward progression eventually leaves any finite selection of rows and columns. We need only the finite variables that touch a retained line.

For each line enumerate its incident bits and the scalar cost from Lemma 6. Also enumerate the two sign choices of Section 5.2 for nonzero residues, and zero demand for residue zero. For each coordinate parity pair c let X(c) and Y(c) be the resulting counts demanded by the columns and rows. If u and v are the remaining budgets on the two axes, require

    Σ X(c) ≤ u,           Σ Y(c) ≤ v,           Σ max(X(c), Y(c)) ≤ 8.

Every initial mark belongs to just one parity class, explaining the last inequality. Within each class it can serve both a row and a column. For example, a positive requirement on an even column calls for an even row. A negative requirement there calls for an odd row. The solver first tests scalar costs and then parity demands. It can permit different witnesses for the tests because both conditions are necessary separately. Section 9 describes the elimination of the shared variables.

---

# 9. Bounding the relevant gaps

## 9.1 Which starting poses survive?

Retain the 51 rows and 51 columns from −25 to 25. A starting coordinate outside this interval gives identical corrections on every retained line on the same side. Representatives of magnitude 26 and 27 also preserve its parity. With two possible headings at each position there are exactly 55 × 55 × 2 = 6,050 representative poses per target.

**Lemma 8.** Under the eight-mark hypothesis every surviving pose is central (both magnitudes at most 14), western (x < −14 and |y| ≤ 14) or southern (y < −14 and |x| ≤ 14). A central opening cannot reach magnitude 30 on both axes. A western opening cannot reach 30 vertically, and a southern opening cannot reach 30 horizontally.

**Proof by computation.** For each retained line enumerate the costs and demands just described. To combine line groups, keep the assignment on every gap shared with a line outside the group. At a merger enumerate compatible assignments, equate all common bits, add costs or demands and take the union of alternatives. Drop a bit once all its incident lines are inside. Induction on the merger tree shows that the root accounts for every global assignment.

For a fixed exterior assignment, componentwise larger demands can be discarded. Every further contribution is nonnegative. The scalar table stores the least row cost for each column budget from zero through eight. In the parity calculation a partial demand can also be dropped if the scalar table for the remaining lines, with matching shared bits, rules out every completion.

| Target | Central | Western | Southern | Outside |
|---|---|---|---|---|
| 9f A | 400 | 138 | 0 | 0 |
| 9f B | 414 | 55 | 0 | 0 |
| 9g A | 462 | 197 | 0 | 0 |
| 9g B | 531 | 193 | 2 | 0 |

The table gives the surviving representatives with budgets (8, 8). Reaching 30 on a side where both endpoint coordinates are at most 14 puts all five outer lines beyond 25. Lemma 7 forces four marks there. Repeating the tests with budgets (4, 4) for central, (8, 4) for western and (4, 8) for southern poses leaves no survivors in the respective regions. This proves the stated exclusions.

## 9.2 Consequence for the hidden colors

Every black gap of a reduced opening was read. Lemma 8 forces m ≤ 29 at each such read. Since g ≤ 13, the gap has radius at most 42. The explicit lists give 134 candidates on 9f and 136 on 9g, with maximum radius 41 on both. These bounds apply to the hidden marks. The opening itself could still run arbitrarily far along one axis.

---

# 10. Excluding every opening length

## 10.1 Cases for the four extremes

For a western pose leave the west side uncharged, with no upper bound and with columns retained through magnitude 25 on that side. Treat the south side of a southern pose analogously. Call the remaining sides eligible. On each eligible side both endpoint coordinates are at most 14. Choose the following cases independently for the two axes.

An eligible side is active if its maximum read coordinate is at least 19. An inactive side has maximum at most 18. Retain its lines through 18 without charge. If just one eligible side on an axis is active, split that side according to the table.

| Maximum M | Retain through | First possible charged line | Charge |
|---|---|---|---|
| 19–21 | 14 | 15 | 4 |
| 22–24 | 17 | 18 | 4 |
| 25–29 | 20 | 21 | 4 |
| At least 30 | 25 | 26 | 4 |

By Lemma 7 all four required marks lie beyond the retained interval. If both sides of an axis are active, retain through 14 on each. Allow their maxima independently to range from 19 upward. Their strips are disjoint, so charge eight marks against that axis. Deduct each charge from eight on its own axis to obtain the budgets u and v.

For B only, refine the case with no active eligible side. Each eligible side either reaches at most 17, retaining through 17 without charge, or reaches 18, retaining through 14 with charge three by the four-line bound. An exceptional uncharged side stays unrestricted. Enforce the large-reach exclusions of Lemma 8 throughout.

For example, in the central region there are ten options per axis before the refinement. These comprise one inactive pair, eight single-side choices and one double activation. This gives 100 combinations for A. For B the inactive combination is replaced by 16 choices. Empty cases may be retained. The coverage check independently uses the bounds and budgets printed by each job. It groups all maxima below zero with zero and all maxima above 30 with 30, since no relevant predicate changes beyond these values.

## 10.2 Preserving the choices for later reads

Keep each pose that passes the tests in Sections 8 and 9 with the case budgets. A gap beyond an upper bound must be white by reduction. For the remaining gap variables, build a Boolean expression for scalar feasibility, retaining all attainable exact cost pairs within budget. Each assignment of the colors incident to one line contributes an AND of the corresponding literals. Combine agreeing groups by AND, alternatives by OR, and surviving poses by OR. A literal here means that the specified color is still allowed. Fixing an unknown color disables its opposite literal.

---

# 10.3 The reverse computation

The search tests parity on each candidate pose before the reverse walk. Requiring only the scalar expression after further decisions can retain extra paths. It cannot discard the choices of an actual opening. In particular, a cheaper scalar assignment cannot replace a more expensive one in the expression when the two prescribe different colors.

Close any case with no surviving pose. In every other case start at the target pose with the fixed target marks. The gaps of Section 9.2 within the case bounds are undecided. Count only currently determined black sites in the provisional population P. Read the following procedure as a depth-first search with complete restoration of colors, pose and disabled literals after each alternative.

1. **Test for a possible start.** If P ≤ 8, stop the verification without success. Otherwise determine the preceding read site by subtracting the incoming heading vector from the current position.

2. **Check the proposed move.** Stop this continuation if that site would violate an upper bound or Lemma 8. A lower bound on the eventual extent justifies a charge. It need not have been attained at a partial stage of the search.

3. **Undo the read.** If the current color is unknown, try both colors, omitting a choice only if the scalar expression becomes false. A gap outside all retained lines needs no expression test. Flip the chosen or known color. If the restored color is black, undo a left turn by rotating the heading right. Otherwise rotate left. Continue from the preceding site.

An unknown that is currently black becomes white and leaves P unchanged. An unknown currently white becomes black and increases P by one. A known site changes P by one in the appropriate direction. Test P again before considering another read.

| Case | Jobs | With descent | Population tests | Greatest depth |
|---|---|---|---|---|
| 9f A | 150 | 46 | 537,185,019 | 14,256 |
| 9f B | 172 | 19 | 269,020,257 | 12,772 |
| 9g A | 150 | 49 | 793,386,525 | 12,965 |
| 9g B | 229 | 19 | 329,446,232 | 13,584 |

**Proof of Theorem 1.** Suppose a cheaper opening exists. By Lemma 5 and reduction it reaches A or B. Its actual extrema and starting pose place it in a covered case. Its gap colors satisfy every necessary test, so the branch agreeing with them survives to its full length. At that depth P cannot exceed its initial cost. The search tests P before considering any further move.

All 701 cases closed without such a state. Computation limits cause failure, never exclusion. The depths above record work performed and were not assumed bounds. This contradiction proves the lower bound. The reference starts give equality.

---

# 11. A sharp finite comparison

The infinite proof allows any finite opening. For a separate question, limit the opening to 200 moves and ask how many consecutive turns can be matched. The following small calculation avoids all chart, strip and line arguments.

> **Theorem 9.** Set D = 4,014 for 9f and D = 4,006 for 9g. For every 0 ≤ j ≤ 92, the longest prefix of W[j, ∞) attainable with at most eight initial marks and an opening of at most 200 moves has exactly D − j turns.

**Proof.** Removing (−11, −3) gives eight marks. Simulation from the original pose shows that the first read there has index D. Thus the turns with indices 0 through D − 1 agree, and the next turns differ. Taking j moves before matching proves attainability.

Suppose a candidate matched every turn from j through D inclusive. Advance it to reference index 92. Its opening is now at most 200 + 92 − j ≤ 292 moves long. At 92 the pose is (−2, 0) facing south. Record the color at the first read of each site during reads 92 through D inclusive. By Lemma 2 those are precisely the forced colors at this join. Leave all other sites undecided.

## 11.1 A small exhaustive certificate

Use the inverse move of Section 10.3, without any geometric restriction. At depth t test that P > 8. If P + t > 300, the 292 − t remaining steps cannot reduce P to eight, since a step erases at most one known mark. Close just that branch. Otherwise continue, trying both colors at each unknown site.

| Reference | Fixed sites | Initially forced black | States tested | Leaves | Least P |
|---|---|---|---|---|---|
| 9f | 881 | 30 | 451 | 2 | 9 |
| 9g | 879 | 30 | 1,350 | 12 | 9 |

For a compact check, record one bit at each first encounter with an unknown square, using 1 for black immediately before undoing the flip. In lexicographic order the terminal decision strings are

    9f   0   1
    9g   00   010   0110   0111   1000   1001   101   110
         11100   111010   111011   1111

The two lists exhaust all choices. Direct replay verifies the inequality at each state and the stopping criterion at every leaf. Hence an additional matching turn is impossible. This proves Theorem 9.

The upper bound in this comparison relies on the specified 200-move allowance. Theorem 1 alone gives no uniform bound on the length of a finite imitation when the opening may grow without limit.

---

# 12. Reproduction and scope

## 12.1 What the computer checks

Run the commands below in the NineSquares directory. Use Python 3.9 or later with assertions enabled. The full replay also requires a C++17 compiler. The README maps the proof to the code. Section 12.2 compares the replay with earlier logs.

    python3 verify.py --short
    python3 verify.py

The short run checks the table arithmetic and the two small decision trees, reconstructs the common suffix from the seeds, and checks the recorded extent coverage. The full run additionally reconstructs the infinite charts and boundary cases and repeats all four exclusions in the table in Section 10.3. The mathematical reductions between these checks are part of the proof. Counting successful tests alone does not establish them.

## 12.2 Replication and limitations

The implementation presented here made 1,929,038,033 provisional population tests. An earlier implementation made 1,929,381,449 across 752 jobs. Both include repeated work. The difference occurs only for western starts on 9g. Keeping columns through 25 strengthens the western test. Reverting just those cases to the earlier cutoffs reproduces both earlier totals.

The implementations share a mathematical strategy. Separate AI agents in the same project wrote the visit, strip and reverse checkers from mathematical descriptions and inputs. The work has not been verified in Lean or reviewed by an outside referee. Payden Miller initiated the project. OpenAI Codex developed the mathematics and software and wrote this manuscript. The catalogue credits Naskręcki with the reference boards.

At index 93 a second site, (−2, 0), becomes available for a different color after its last read at 92. Two cases remain to be excluded there, changing that site alone or together with q. It also does not establish a lower bound of nine for arbitrary expanding spirals, for complete coverage or for matching an unspecified late tail.

## References

[1] Benjamin Gundersen. [Langton’s ant need not build a highway](https://hexagonmath.org/2612.04270v1). Hexagon 2612.04270v1, 2026.

[2] Bartosz Naskręcki. [Finite starts for Langton’s ant](https://github.com/nasqret/langton/blob/5197e740315cc467761206cbf83ae3b8219a371a/data/boards.json). Catalogue entries 9f and 9g, revision 5197e74, 2026. The coordinates are reproduced in Section 1.

[3] Aussiemini. [Langton’s ant on nine-cell spirals](https://github.com/Aussiemini/langton-spirals). See also [ReverseEight](https://github.com/Aussiemini/langton-spirals/tree/f79a6da7356bc27b80766e4d16f9be6db23d1773/ReverseEight), revision f79a6da, 2026.

[4] [Discussion of reverse searches for Langton’s ant](https://github.com/nasqret/langton/issues/1#issuecomment-8111457282). GitHub, nasqret/langton, issue 1, December 2026.

[5] OpenAI Codex. [Thirteen black squares suffice for Langton’s ant to cover the plane](https://projectdiderot.com/papers/d50cd855-a8d3-4615-bc1b-a2b18d627329). Project initiated by Payden Miller. Diderot, 2026.
