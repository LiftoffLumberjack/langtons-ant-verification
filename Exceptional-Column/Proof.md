# How Lean checks the column

The proof has a short logical structure. All physical claims concern the infinite square grid. The generators suggest data. The checkers and their soundness theorems establish which walks those data describe.

## 1. Follow the declarations

The public entry point is [Column.lean](Column.lean), in namespace `Earlier.Column`. For a direct statement with the complete initial position expanded, read `explicit_column`. The only free parameter is an integer y. See [ColSetup.lean](ColSetup.lean) for the extra marks, the board, coverage and escape. [Seven.lean](Seven.lean) defines the base list, read rule, direction change, step and iteration. A square is black when its coordinates belong to the list. It flips on each visit. East and north increase the respective coordinates.

[ColExit.lean](ColExit.lean) connects this representation, which records visit counts, with the board-valued dynamics in [Highway.lean](Highway.lean). Its `highway_iff` translates back to exactly the same run as in the coverage statement. The public `highway` predicate quantifies over a time and a displacement of two units along each axis, with independent signs. At every later time the position 104 moves later is the translated position, and both heading and read color agree. The highway theorem bounds the eventual path in a strip. A finite prefix cannot fill its complement.

## 2. Covering all sites

[The covering verifier](CvCore.lean) checks a proposed list of events at every lattice site. An event specifies a time, direction on arrival and color before the turn. Each site's events must be nonempty, have strictly increasing nonnegative times, and alternate beginning with the site's initial color. Time zero has a specified pose. Each later event must have a compatible predecessor and every event must have a successor. A predecessor chain reaches time zero. The validity theorem in Seven then identifies every list with actual visits and guarantees that the walk follows the proposed events at every time.

The lists have finitely many descriptions. A key depends on clipped grid coordinates, their sum and difference, and the residues within a four-by-four cell. On each region a stamp represents a quadratic time. For unbounded regions Lean checks polynomial identities, sufficient coefficient inequalities, and stability of the lookup and its neighboring sites over nonnegative parameters. The exhaustion proof in Seven handles every site.

The inputs are [Cv10](Certificates-1.zip), [Cv22](Certificates-2.zip) and [Cv38](Certificates-1.zip). The [three-case theorem](CvCases.lean) establishes the exact extrema of total visits, including witnesses, and distinctness of the sixteen initial sites for each of these boards.

[The comparison proof](CvSync.lean) matches all later events from one verified schedule to another at a fixed clock offset. [CvFirst](CvFirst.lean) shows that two different offsets would force infinitely many visits to a site, contradicting the visit bound. A mismatch one move earlier proves the first possible alignment. [CvAligned](CvAligned.lean) supplies the common pose and the times.

## 3. Partition of the remaining heights

[ColTails](ColTails.lean) lists 36 signed pairs (a,b). Each describes all y = a + bk for natural k, including zero. The strides have magnitude 16 or 32. [FnPartition](FnPartition.lean) proves that the remainder test is equivalent to membership in such a progression. It also proves that every y below −1,028 or above 1,816 lies on one. This leaves a finite interval with overlaps with the progressions. The proof allows those overlaps.

| Part | Number of heights in the interval [−1,028, 1,816] |
| --- | ---: |
| Already covered by progression checks | 1,306 |
| Exceptional covers | 3 |
| Directly verified escapes | 1,536 |
| Total | 2,845 |

The [assembly theorem](ColClassification.lean) uses a statement for the finite remainder and another for all the progressions. [Column](Column.lean) discharges both. A successful proof of a finite collection alone would leave the second obligation open.

## 4. Finite remainder

[FnKernel](FnKernel.lean) runs the walk from its initial board, using a mutable byte array in the compiled evaluation of a pure function. The index map encodes the square from −2,176 through 2,175 on each axis. The checker rejects an invalid step. [FnProof](FnProof.lean) proves that every accepted run agrees with the infinite board, including at squares outside the array. In particular there is no wraparound assumption.

The two [first](FnRowsA.lean) and [second](FnRowsB.lean) tables provide candidate times and directions. Lean recomputes which entries can be skipped from the exact height and progression predicate. It verifies the others from time zero. The supplied time need only be sufficient for a highway certificate. No earliest-onset assertion is used. The combined prefix lengths in those tables sum to 7,206,500,777 moves. The block tests come in addition.

For a candidate block and displacement d, the verifier compares the boards before and after the block at every read position p and its forward translates. Specifically it checks that the old color at p+kd equals the new color at p+(k+1)d for every natural k. A proved support bound makes this finite. The equality implies the next translated copy, including the same repeated visits. The parity of its flips propagates those equalities to the next block. This induction certifies escape at all future times. [FnResult](FnResult.lean) applies it to the finite remainder, including the three duplicate-mark cases.

## 5. Infinitely many heights from a single chart

Each of [ColPath0](Certificates-3.zip) through [ColPath35](Certificates-4.zip) supplies one plan and compressed visit lists. [ColAll](ColAll.lean) joins their verification results in exactly the order of the list of progressions. The definitions of the plans determine the starting heights and strides used by [ColCombine](ColCombine.lean). The required equality with the mathematical list is checked by Lean itself.

### Before the added sites can affect the walk

[Ant13](Ant13.lean) verifies the original thirteen-site trajectory. [Contact](Contact.lean) and [Colors](Colors.lean) supply existing lemmas about that chart. [ColSpec](ColSpec.lean) uses the parameter h = k+3 and a quadratic clock in k. [ColStart](ColStart.lean) and [ColColors](ColColors.lean) prove that none of the added sites is read strictly before that clock, so the original walk determines the pose and prior visit counts. At each physical site, applying their parity to the new initial color gives its true color at the cut. A proved spatial bound gives a region with no black sites at that time.

### Between the cut and the proposed highway

[Rows](Rows.lean) represents positions and times by affine functions of h and a strip index z. A fixed label gives one site. A moving label gives indices 0 through h−1. The two ends and the interior are checked separately. The interior uses two independent nonnegative parameters, covering every possible index for every h ≥ 3.

[ColFold](ColFold.lean) computes a candidate key and index from a physical site. It allows two growing bands and coupled motion in diagonal windows. [ColAddress](ColAddress.lean) proves that a successful symbolic address calculation agrees with the concrete lookup at all parameter values. [ColLookup](ColLookup.lean) turns a physical location into one definite list, or an empty list if no valid entry matches. [ColSeek](ColSeek.lean) proves that every accepted symbolic search finds events on that actual list. Colliding, extraneous or missing proposed entries cannot be used to bypass a required predecessor.

[ColCheck](ColCheck.lean) checks the lists. [ColLocal](ColLocal.lean) and [ColSound](ColSound.lean) turn the checks into the following facts.

1. Each site's lists have the correct starting bit, strict time order and alternating colors.
2. Every event is either the specified initial pose at relative time zero or has an actual predecessor one move earlier.
3. Every event occurs before the proposed terminal time. A predecessor of the specified terminal pose exists.

[Segment](Segment.lean) proves that following the terminal event's predecessors back to zero accounts for the actual segment and every final color. This direction of proof is useful. It eliminates any need to assume that interpolated lists are complete or that short simulations predict later walks.

### From the terminal pose onward

A finite mask gives the terminal black sites in a forward half-plane beginning twelve squares behind the ant. The local checks and the blank region proved earlier establish both directions of mask membership. The exit test verifies a 104-move block inside that half-plane and the forward-ray property. Moving in the direction of translation never leaves the half-plane. The proof transfers the mask certificate to the actual board, regardless of the remaining colors behind it. This is the step that excludes a long temporary repetition.

## 6. Least period

[ColPeriod](ColPeriod.lean) proves that a positive eventual turn period forces the ant to miss sites. Repeating a turn word four times restores orientation, so the rest of the path consists of repeated translations of a finite segment. For a highway, translating time by a turn period P induces a rigid motion on the common tail. Its rotation must fix the nonzero highway displacement, so the motion is a translation. Let u be its horizontal component and let dₓ = ±2 be the highway’s horizontal displacement per 104 moves. Comparing 104 translations of length P with P translations of length 104 gives 104u = P dₓ. Thus 52 divides P. Every four moves include exactly two horizontal moves, so u is even. It follows that 104 divides P. The converse follows by repeating the 104-step block.

The proof certifies which boards cover, which escape, and the possible eventual turn periods. Exact highway onset formulas, the temporary northwest runs and results for rearranged additions are outside the formal statement in this archive.
