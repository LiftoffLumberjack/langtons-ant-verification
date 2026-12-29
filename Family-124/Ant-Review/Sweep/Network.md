# Proving that a perturbed walk scales

Let S be the eleven-mark start in [Single.md](Single.md). A row in [NetworkData.txt](NetworkData.txt) is a certificate for infinitely many choices of the last mark. This note proves the extension used by [Network.cpp](Network.cpp) and [East.cpp](East.cpp). See [Growth.md](Growth.md) for the simpler geometries and the underlying contact-board argument.

## The input and the claim

The main data have 388 records. Each begins with a family number, row, sign, letter offset, base L and H, period p, edge count, order selector, cut adjustment, step count after contact, and final displacement components. The indicated number of edges follows. Each endpoint of an edge is a pair of two-dimensional integer vectors. The label, row, sign and offset must match the numbering in [FirstReads.md](FirstReads.md) and [Assess.py](Assess.py).

For each record the modified ant enters a permanent translating highway for every choice

$$
 L=L_0+pi,\qquad H=H_0+pj,\qquad i,j\ge0.
$$

All first reads and the trajectories up to them are supplied by [FirstReads.md](FirstReads.md). The number of completed 32-letter copies at contact is c = fn+sL where n = L+H. Thus the changes to c under the two increments are (f+s)p and fp. At contact both the representative and every enlarged walk have the extra mark present. Before that point its deletion would leave every turn unchanged.

To discover a candidate geometry, compare the words of absolute step directions when one parameter increases. Where the larger word adds a repeated run, its displacement gives a change in the translation of later positions. Record these translations as vertices, connecting successive ones. Shorten edges at intermediate vertices and include the lines needed for the original spiral. This search is heuristic. The proof starts afresh with the supplied integers. No claim about a sequence comparison or the accuracy of a fitted shape is needed.

## Encoding a proposed enlargement

For each black site at contact and each position of the representative trace, including both endpoints, assign a tag. An ordinary tag with velocities A and B represents one image of z at

$$
 z+iA+jB.
$$

A band tag also has an index h in {0,1}, direction D, width w and level c. Its images have the additional shift kwD for k = 0 through i if h = 0, or k = 0 through j otherwise. Here D is a nonzero vector with entries 0 or ±1. The notation c for a band level is local to this paragraph and the crossing test.

The routines init and classify specify the tags deterministically. A graph vertex (A,B) has nominal representative coordinates (L₀A+H₀B)/p, using integer division in the code. An edge connects two such locations. Its signed coordinate direction D is obtained componentwise from their difference. The edge changes one velocity at a time, using one band for each change of positive width. The width is the maximum absolute component of that change. The selector and adjustment specify ordering and cut positions. A site is assigned the tag at its longitudinal coordinate on the edge with the smallest computed squared distance, ties going to the first. These choices merely generate a finite table of proposed tags. Only the tests below give it force. All later visits to one site use the same tag.

## Disjointness without a common choice of axes

In audit the list of sites includes the whole initial black support and every pose in the trace through the final endpoint. A band uses the signed horizontal coordinate if D has a horizontal component and the signed vertical coordinate otherwise. Denote this linear functional by F, so F(D) = 1. The routine checks c ≤ F(z) < c+w for each of its sites. For two images with the same band tag, equality would require their original F values to differ by a multiple of w. Thus their F values and copy indices must agree, and then the original sites agree. Ordinary tags are translations and are already injective.

For two distinct tags consider any tested integer vector v. The coefficient of i in the projection of the shift onto v has a minimum and maximum. For a type-0 band these are the smaller and larger of v·A and v·(A+wD). For all other tags the two values are v·A. When i is positive this follows by writing k/i between zero and one. When i is zero the whole contribution is zero. The same reasoning applies to j and type 1. The code uses low and high for these extrema.

For an ordered pair of groups G and H, keep directions v for which the largest coefficient in G is at most the smallest in H in **each** parameter. Any strict separation v·z < v·z′ at the representative survives for every pair of images. The first test uses the maximum of v over G and the maximum of −v over H. Opposite directions are consecutive in makeNormals. If the groups do not separate as a whole, pairTest splits the larger group and requires both children to pass. Success covers the entire Cartesian product. It is immaterial whether the list of candidate directions could have been longer, since a failure would reject the certificate. This proves disjointness of all images used by the walk.

## Initial colors for arbitrarily large indices

Use the Laurent polynomial representation over the field of rational functions in X,Y over the two-element field from [Growth.md](Growth.md), section 3. A flip adds one monomial. Equality of the polynomials is equality at every site.

For the actual board, with one index held fixed, the nine velocities with components in {−4p,0,4p} and one additional copy of the zero velocity give a common recurrence. To recall why, each row of the original lap is a geometric sum over copies. The two endpoints move at these velocities as the lap index grows. Summing complete laps is another geometric sum, with ratio one giving a linear term modulo two. In the partial lap the copy index has slope 0, 1 or 2 per lap as allowed by the row. Its endpoint and the extra mark have the same velocity bounds. The repeated zero velocity handles the linear term.

For the image board, each ordinary point contributes a single exponential and a band contributes a finite geometric sum. Its two endpoint velocities are the base velocity and that velocity plus wD in its active parameter. The monomial ratio is nontrivial because wD is nonzero. In the other parameter the count of copies is fixed. The routine prior starts each velocity set with the nine actual-board velocities and adds the endpoint velocities of every initial black tag. If the sets have sizes a and b, the common annihilating shift polynomials have degrees a+1 and b+1, taking one factor for every velocity monomial and the extra factor at 1.

The checker uses indices 0 through a and 0 through b, **inclusive**. It reconstructs the whole contact board at each point from a genuine saved baseline lap and its partial trace. For every proposed image it checks that the site is black and clears it, then checks no black site remains. The sample at (0,0) agrees by definition. The initial pose is checked too. Its coordinates are affine and the heading is determined by the fixed letter. The monic recurrences extend equality first in i for each sampled j and then in j for every i. Therefore the claimed images give exactly the required board for all nonnegative increments.

## The enlarged trace

The contact and final positions are ordinary. The routine pump checks every unit step. When its tag changes it must cross between a band and an adjacent ordinary region. At the lower interface the ordinary translation equals the band's base translation. At the upper interface the active velocity increases by wD. The other velocity must agree. The step must straddle the indicated level c or c+w. The checker stores its departure relative to that level times D, together with its directed step.

Within each chronological group of crossings belonging to one band, the ordered lower and upper lists must match exactly. The band is entered and left through ordinary positions. To insert a copy, retain the initial lower part and band, and attach a translated band and upper part. Follow the path on the prescribed side up to its next crossing. The matching record on the other side gives the same arrival site and heading, so resume there. Each crossing consumes the corresponding record on both sides. The pieces preserve their own visit order, and the new exterior lists still agree. This works if a group starts on either side. Iterate for the requested number of inserted copies and apply the group's base translation.

At a change of band there is an ordinary portion whose translation is fixed from both sides. The groups thus concatenate. Even if the same site participates in several groups, their order is preserved. Each copy receives exactly the original local sequence of reads and flips. Disjointness and the proved initial colors now imply legality by determinism.

## The terminal highway

The representative passes the 104-step forward-ray color test in [Single.md](Single.md). Both components of the displacement have magnitude two and the heading is restored. The checker continues 50 periods. Let b be the minimum signed coordinate on the final block's reads for the advancing axis chosen by travel. Every black site at contact is strictly behind b. In particular the first read itself is black by freshness, so the loop starting at step one misses no high position. Every trace position at or above b and the whole final block have a common ordinary translation. Its signed component is 4p per increment, the largest possible by audit's endpoint bounds. Thus nothing below can cross the moving threshold. At or above the shifted threshold the color histories are exact translates of the representative. This contains all the relevant forward rays, proving perpetual translation.

The implementation stores lattice points in a checked 6,144-square grid and uses the same row pitch for packed displacements. The indexed components used for velocities and their sums are much smaller than half that pitch. Bounds are checked when building the baseline, sampling, simulating and forming board images. The forward-ray loop ends beyond all possible black sites. A ray leaving the convex bounding square cannot return. The grid bounds apply to the finite verification only.

## Completing the horizontal axis

[Axes.md](Axes.md) leaves two positive-horizontal residues modulo 48. They split into 12, 28, 60 and 76 modulo 96. The four witnesses in [EastData.txt](EastData.txt) start respectively at radii 1356, 1372, 1404 and 1420. Each increment adds 96 to the radius. [East.cpp](East.cpp) checks each smaller member of these progressions down to the first point outside radius 640 individually, giving 29 additional checks. [EastLog.txt](EastLog.txt) includes both kinds.

The first-read table gives row zero, fixed word, offset 88 at (272,0) in lap 64, advancing by (4,0) per lap. Hence for radius x the lap is n = x/4−4 and the complete copy count is n+2. All four progressions have this form. The verifier uses the same proof in one parameter, with p = 24 and initial lap and copy count both increasing by 24. The second velocities vanish and the checker disallows type-1 bands. Only one column of recurrence samples is required. The advancing terminal velocity is 96. This finishes all of both coordinate axes for additions to S.
