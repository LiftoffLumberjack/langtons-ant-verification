# From the first-read partition to density one

Let S be the eleven-mark board in [Single.md](Single.md). Let E consist of sites q outside S for which the classical ant on S with the one added black mark q ultimately repeats an infinite 104-step highway. A highway has drift (±2,±2) per block and misses infinitely many sites. Let B(R) be the lattice square [−R,R]² and let N(R) count all q in B(R) outside S that do **not** produce such a highway. These include every possible complete cover in this experiment.

**Theorem.** For integer R ≥ 640,

$$
1270+8\left\lfloor\frac{R-640}{4}\right\rfloor
\ \le\ N(R)\ \le\
1270+25381\left\lceil\frac{R-640}{4}\right\rceil.
$$

Consequently N(R) is of order R. The proportion of highway placements tends to one, with deficit of order 1/R. The set of possible complete covers has density zero. In fact every possible cover lies on the 24,933 rays listed in [rays.txt](rays.txt), so there are at most

$$
24933\left\lceil\frac{R-640}{4}\right\rceil
$$

such placements in B(R). None can lie on a coordinate axis or main diagonal. The theorem does not assert that any cover exists.

## 1. Proofs covering the interiors

The [baseline proof](TurnWords.md) establishes the full schedule of S and its two omissions. [FirstReads.md](FirstReads.md) partitions all new sites from lap 64 onward into 128 two-parameter families and 8,720 individual rays. Every site outside B(640) occurs in that partition since the earlier part is contained in B(280) and both omissions are inside the box. A main-family member has two parameters L,H ≥ 32 and n = L+H. Its coordinates are affine functions of L,H. All these indices specify distinct first reads. Placing q before the walk starts is equivalent to changing its color immediately before that first read.

For each family we collect proved rectangles of the form

$$
L=l+pi,\qquad H=h+q'j,\qquad i,j\ge0.
$$

Here q′ is a positive integer step size. The proofs below certify an actual highway in each such rectangle, independent of how large i and j are.

| Source | Rectangles used | Weight in the 2,048-class count |
|---|---:|---:|
| [Earlier growth](Growth.md) and [first triangular scan](Jump.md), reduced modulo four by [Census.py](Census.py) | 1,769 | 1,769 |
| [Network](Network.md) with step 4 in both parameters | 220 | 220 |
| Network with step 8 | 32 | 8 |
| Network with step 12 | 72 | 8 |
| Network with step 16 | 64 | 4 |
| [Families 35 and 43](Triangle.md) | 32 | 32 |
| [Family 115, first return](Return.md) | 4 | 4 |
| [Family 115, split return](Split.md) | 2 | 1 |
| [Last branch of family 124](Half.md) | 2 | 2 |
| Total | 2,197 | 2,048 |

A rectangle contributes weight 16/(p q′). The weights are descriptive. **The proof checks the actual residues separately in each family.** The inherited starting pairs are the 1,769 disjoint entries of the earlier census. [Complete.py](Complete.py) checks every new rectangle belongs to an earlier missing class. In each family it takes the least common multiple of the first strides and the least common multiple of the second strides. It expands all rectangles to this finite grid, rejects any overlap, and requires every pair to occur. Thus no conclusion relies on adding potentially overlapping densities.

For a given family let A be the maximum of 31 and all values l−p, and B the maximum of 31 and all h−q′. In the residue pair assigned to a rectangle, any L>A has L≥l, since the largest smaller integer of that residue is l−p. The same holds for H>B. Thus the entire family is settled for L≥A+1 and H≥B+1. The 128 pairs of sufficient thresholds are in [limits.txt](limits.txt). Their componentwise maxima are **192 and 340**.

## 2. Exhausting the remaining locations by rays

In a given family include one ray for each L from 32 through A, starting at H=32 and increasing H by one. Then include one ray for each H from 32 through B, starting at L=A+1 and increasing L by one. These two parts are disjoint. Together they include all sites of that family outside the settled quadrant, including some already covered by a more specific certificate. Substitution in the affine coordinates gives 16,661 rays. Add the 8,720 rays from the first-read partition, giving 25,381. The pairs are disjoint as sites of distinct first reads.

For every anchor a and stride d the checker confirms that each component of d is 0 or ±4, and at least one coordinate realizing the maximum norm moves outward by four per step. The maximum norm is therefore exactly r(a)+4k on a+kd. The axial rays have a fixed coordinate of magnitude at most 772. On a diagonal ray both coordinates move away from zero, keeping the absolute difference of their magnitudes at most 1,385. It follows that every possible q satisfies

$$
\min(|x|,|y|)\le772
\quad\text{or}\quad
\big|\,|x|-|y|\,\big|\le1385.
$$

The old [finite computation](Annulus.md) gives exactly 1,270 non-highway walks in B(640), all missing the original two holes. Each ray adds at most the stated ceiling number of points outside this box. This proves the upper bound on N(R). For the lower bound use the eight distinct [rejoining rays](Single.md). They start well inside the box, each with radius increasing by four. Every one of their sites retains both original omissions and visits all other sites, so it cannot form a highway. This proves the two bounds. The denominator for the proportion of highway placements is (2R+1)²−11.

## 3. Removing entire rays

First move each anchor out to its earliest member of radius above 640, if necessary. [Complete.py](Complete.py) removes 16 coordinate-axis rays by [Axes.md](Axes.md) and the [east-axis completion](Network.md). It removes eight rejoining rays by matching directions and progression membership. For the certified diagonal strips it uses the phase representation of [RingProof.md](RingProof.md). A diagonal step increments the phase index by one. A whole ray may be removed if every one of its 60 residues is proved, including the early gaps. This removes another 424 rays, including the main diagonals.

The resulting [list](rays.txt) contains 24,933 rays. Its columns are family, starting x and y, and the two stride components. Family zero denotes a ray from the original first-read partition. For every listed row all later points use the same stride. This is a necessary-location list. Some individual points or infinite subsets still on it have already been excluded by the point checker.

## 4. Counts for any finite square

The disjoint count in [complete.txt](complete.txt) uses the radius-640 result, the main rectangles outside that square, the earlier diagonal strip highway certificates, the eight unchanged rays and all coordinate-axis placements beyond 640. The last group adds 4(R−640) sites. The diagonal strips and the axes do not meet outside the box. The rejoining rays have neither coordinate zero. The geometric tests in [Counting.md](Counting.md) show that the main families avoid those other contributions.

For a main rectangle, the norm is 4(L+H)+d for its known family constant d. All stride pairs used have q′ divisible by p. Split L into q′/p progressions of stride q′, with starts l′ = l, l+p, …, l+q′−p. In each, the exact number within radius R is zero when K is negative, otherwise (K+1)(K+2)/2, where

$$
K=\left\lfloor\frac{R-d-4(l'+h)}{4q'}\right\rfloor.
$$

Subtract the same sum at 640. This counts only proved exclusions. Missing entries in this count need not be genuine counterexamples or complete covers.

## Verification boundary

The growth arguments are mathematical inductions supported by finite executable checks. They require the supplied data, ordinary integer arithmetic, the compiler, and the stated assertions. The 388 network checks were replayed in two batches of 252 and 136 records. The combined log has a single header and total. The verifier can replay them all in one invocation. The new triangle, return, split, half-plane, axis and eastward checks were also run directly. The previous finite search receipts are included for reproduction, with an optional slower rerun. The argument for the ten-mark corollary additionally uses the earlier reduction and covering construction linked from [README.md](README.md).
