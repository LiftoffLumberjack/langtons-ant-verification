# One extra mark anywhere on either diagonal

Take the eleven-mark board S and the starting convention of [Single.md](Single.md).

**Theorem.** For every lattice point q outside S with \(|x|=|y|\), the board \(S\cup\{q\}\) fails to cover the plane. Except at \((-3,3)\), it follows a permanent highway. At \((-3,3)\) it follows the original walk and misses both original holes.

There are 513 diagonal sites in the old box of radius 128. The original board already contains \((-6,-6)\). The point \((-3,3)\) is never read. The other 511 all have highway certificates in additions.txt, as can also be seen by checking that all entries with \(|x|=|y|\) have flag 1. This uses the verification in Single.md. The proof below deals with the two diagonals beyond that box and gives a partial result on neighboring lines.

## Counts outside the box

Set \(w=\big||x|-|y|\big|\). In the region of maximum norm greater than 128 with \(w\le16\), the exact share of placements excluded by the certificates here and four earlier rejoining rays is **597/704**. This is a lower bound on the proportion that fail to cover, among just these strips. It gives no positive density in the full plane.

The fractions are limits in centered squares. Each phase is a representative \(p\) with maximum norm 125 to 128 and \(w\le16\). Write \(d(p)=4(\operatorname{sgn}p_x,\operatorname{sgn}p_y)\). Every placement in the strip outside the old box is uniquely \(p+md(p)\), with \(m\ge1\).

| Maximum w | Phases | Fully classified | Partly classified | Open | Share excluded |
|---:|---:|---:|---:|---:|---:|
| 0 | 16 | 16 | 0 | 0 | 1 |
| 4 | 144 | 116 | 11 | 17 | 27/32 |
| 8 | 272 | 213 | 20 | 39 | 223/272 |
| 12 | 400 | 322 | 28 | 50 | 671/800 |
| 16 | 528 | 428 | 41 | 59 | 597/704 |

Each line of RingWitness.txt supplies \((x,y,K,B,r,t)\). It asserts a highway for the entire ray beginning at \(q=(x,y)\) and continuing by \(r d(q)\). Here t counts steps from first contact in the base case. Each of the 671 witnesses uses an r dividing 60. RingData.py takes the union in each phase modulo 60. For each covered residue it adds individual checks for all positive indices preceding the first applicable witness. These 4,061 individual placements have ordinary 104-step highway certificates as in Single.md. Four phases come from the diagonal rejoining rays of joins.py, which prove the same two omissions as S. The highway share at width 16 is 1775/2112 and the rejoining share is 1/132. Each phase and residue contributes equally to the limiting count. RingCounts.txt gives all widths 0 through 16, followed by the remaining residues in the format x, y, modulus, number of remaining residues and their list.

## Reproduction

Use the same folder as exceptions.py, joins.py and the other files of Single.md. Run its baseline and rejoining checks first. Keep assertions enabled.

    python3 -B RingData.py > ring.in
    c++ -O3 -std=c++17 RingsProof.cpp -o rings
    ./rings < ring.in > ring.out
    cmp ring.out RingLog.txt
    python3 -B RingCounts.py > count.out
    cmp count.out RingCounts.txt

The log records anchor x, y, multiplier r (zero for individual checks), baseline time to contact, steps after contact, the two highway displacement components, a mask for the two original holes read during this finite part and the contact lap (−1 for individual checks). All positions in the finite replay stay strictly inside the array margins. The simulation stops with an error on any failed check.

## How a witness grows

For the base placement, replay S until first contact, then turn its still-white target black and continue for t steps. The verifier grows this **post-contact** trace by inserting identical strips. The initial colors needed by each insertion are proved directly from the unperturbed walk. In particular the path may cross the center, turn around and visit a different part of the boundary before escaping.

There are either one or two insertion intervals on each absolute coordinate. The sign of B selects one level for positive and two for negative. Let h be the number of levels, \(D=4r/h\), \(L=K+D\), and R the maximum norm of q. Use intervals \([K,L)\), and at two levels also \([R-L,R-K)\), which are checked to be disjoint. Each visited site receives a pair of velocity vectors A and U. Along each signed axis start with its sign times the number of intervals already passed for A, and the number entered or passed for U. The function `tag` then assigns the vertical velocities near a diagonal using the horizontal interval counts. At two levels it also uses the complementary counts near the southeast line \(|x|+|y|=R\). This lets paths crossing between edge midpoints grow in opposite coordinate directions.

For a nonnegative integer n, an ordinary site with A = U translates by \(DnA\). A strip site with distinct vectors has n+1 images

\[
 p+D(iU+jA),\qquad i,j\ge0,\qquad i+j=n.
\]

The target is ordinary and translates by \(nr d(q)\). Only sites touched by the base trace and its endpoint need images.

**Disjointness.** The horizontal map inserts n extra copies of each D-column interval, leaving distinct original columns disjoint. Within a copied column the horizontal position fixes i. The verifier checks that the vertical velocities of the distinct sites are nondecreasing with height at both endpoints of the index range, so the vertical order is preserved for every i. In a column that moves as a unit, two distinct sites have either ordered ranges of vertical velocities or a separation strictly below D, which cannot be canceled by multiples of D. Distinct images of one strip site differ along an axis with velocity difference one. Thus no two distinct sites or copies share a color history accidentally.

## Colors immediately before the changed read

Use the affine visit templates of [TurnWords.md](TurnWords.md). The first event e at q is found in the unperturbed schedule. For each image site, the two parameters i and j in the formula above may vary independently over all nonnegative integers. Coordinates modulo four stay fixed. After dividing out the residues the lap index, copy index and their bounds are affine in i and j. A moving site has maximum norm above 30 and cannot move inward, hence cannot encounter the seed or finite prefix. Ordinary stationary sites keep their prefix visits.

The function `gevent` requires that each possible baseline event is uniformly absent or uniformly present. To prove a form negative it checks a negative constant and two nonpositive coefficients. Nonnegativity is checked with all three coefficients nonnegative. Equality requires the zero form. Fixed-word membership uses equality on the tangent coordinate and repeated words use the two copy bounds. For each present event the lexicographic comparison with e must have a fixed outcome, using identically equal entries until an entry of strict unchanging sign. At the target this also verifies e stays first. Its heading is unchanged because the straight word preserves heading and the letter and row are fixed. The number of earlier flips at each image is therefore the base number. The new black mark affects exactly the image of q.

## Why the expanded trace is legal

Every edge either stays in a single velocity pair or crosses between one strip and one of its two neighboring ordinary velocities. The verifier rejects all other changes. In a strip choose the signed horizontal coordinate if that velocity changes, otherwise the signed vertical coordinate. Its increase along U−A is one. A crossing is required to straddle the corresponding lower or upper cut, and the departure site relative to that cut and full step direction are recorded. These records fix the two endpoints and the arrival heading.

Group consecutive crossings in chronological order by strip velocity pair, starting a new group whenever the pair changes. **Within each group separately** the lower and upper lists must coincide after translation by \(D(U-A)\). This is stronger than testing only the totals for each strip. Each group starts and ends on ordinary sites. Between its crossings there can be arbitrarily long excursions, all remaining within the current velocity pair until the next crossing.

To duplicate one strip in such a group, retain the lower exterior plus strip and take a second copy of the strip plus upper exterior translated by \(D(U-A)\). Join them at the first copy's upper interface and the second copy's lower interface. The two projected paths have exactly the same ordered directed interface edges. Start on the side containing the initial endpoint, follow that projection to its next interface edge and continue in the other projection just after its matching edge. Induction consumes both lists, preserving the read order in each retained piece and the ordinary endpoints up to their assigned shifts. The outer boundary lists are unchanged up to translation, so this repeats for n insertions. Apply the common shift \(DnA\) as well.

Successive groups connect through ordinary portions with the same translation at their common endpoint. Each site and each copy sees its original ordered read history, including across different groups, by disjointness and the group order. Together with the verified starting colors this gives the actual ant path by induction. The first site and terminal position are ordinary.

## Permanent escape

The final 104-step block restores the heading with displacement v whose components have magnitude two. The checker chooses a signed coordinate f increasing by two along v and lets b be its minimum on the block's reads. At contact all black sites have maximum norm at most \(\max(30,4N+28)\), where N is the first-contact lap. RingData.py checks this from the two extreme copy positions in each template at lap zero and the coordinate slopes of those extrema. The contact lap grows by \(rn\). The verifier requires b above the base bound. It also requires all trace sites with \(f\ge b\) and the final block including its endpoint to share an ordinary translation whose f component is \(4rn\). No other piece can shift farther along f. The half-plane starting at \(b+4rn\) therefore starts white at contact and receives exactly a translation of the original flips there.

At the two ends of the block, `exitblock` compares the entire black set in \(f\ge b\) before the block, translated by v, with the black set in \(f\ge b+2\) afterward. The equality is preserved under the insertions. Each further block now repeats by translation, since all its reads stay in the advancing half-plane. The resulting highway cannot cover the plane.

This argument checks only the supplied families. The remaining phases resisted the tested strip choices. Failure of a crossing or color comparison gives no conclusion about their behavior.
