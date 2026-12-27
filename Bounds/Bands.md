# From a finite replay to an infinite family

Use east and north as positive x and y. The ant begins at the origin facing north, turns right on white or left on black, flips the color and steps. A read is recorded before the step, with initial time zero. The arguments here also apply to the equivalent rotated coordinate systems used in the programs.

## Highway certificates

Let a block of 104 steps have equal initial and final headings and displacement d = (2s,2t), with s,t in {−1,1}. Let P be the set of sites read in the block. Write B and C for the boards immediately before and after the block. Define

$$
H=\{p+jd:p\in P,\ j=0,1,2,\ldots\}.
$$

If B(p) = C(p+d) throughout H, the next block is forced to be the translate by d. Indeed, each read has the same color, including on revisits, because the earlier flips are paired by translation. At the end of the comparison the relation on H holds again, since the two blocks made corresponding flips. This proves it forever by induction. Only finitely many sites need comparing, since both colorings have finite black support. The resulting path misses infinitely many points, since sx−ty is unchanged by the translation and assumes only finitely many values on the path.

Two useful implementations follow.

* Put u = sx+ty and v = sx−ty. On the half-plane u ≥ min u(P), equality after translation can be checked by comparing the black sites there with the black sites on u ≥ min u(P)+4 at the end. This is stronger than checking H. The same comparison for the sets of ever-read sites certifies that the first-read phases also repeat, since corresponding new reads update the two sets together.
* For each fixed v and parity of x, keep the smallest u of a block read. This specifies a single ray with step d. Compare along these rays, undoing the flips of the block for B. A bounding square containing all reads and all initial marks bounds both supports. In a row-major array the linear address on a ray is also strictly monotone up to the boundary. In Triple.cpp the interval used contains every initial mark and read. Once a ray leaves that interval in its direction of travel, or reaches the guarded boundary, there is no further black site. A ray leaving the array never returns. The border is reserved and any attempted simulation read there fails.

Near-recurrence tests only nominate blocks for these checks. Neither a timeout nor a long run of similar-looking blocks proves a highway.

## Copying a band

Use u and v for the **unperturbed** highway direction. Take two cuts separating u < k from u ≥ k and u < k+4r from u ≥ k+4r, for a positive integer r. The ant starts below both cuts. All sites in between, k ≤ u < k+4r, are initially white. Record the full chronological list of directed crossings at each cut. A record specifies the direction across the cut and v at both endpoints. Since a step changes u by one, this determines both sites relative to the cut and the heading on arrival.

Require the two lists to agree under translation by r d. Require also a certified final block of the perturbed walk wholly below the lower cut with nonpositive u drift, or wholly at or above the upper cut with nonnegative u drift. The final infinite tail then contributes no more crossings. In particular there is no assumption that the ant escapes forward.

Keep the part below the upper cut. Attach a copy of the part at or above the lower cut, translated by r d. This duplicates the white band and shifts every initial mark above it. On each side, the proposed trajectory consists of the successive local segments of the corresponding old walk. Begin on the lower side. At each crossing, equality of the two ordered lists supplies the next entry site and heading on the opposite side. That side's earlier local visits and flips are exactly its previous segments, in order. By determinism it follows its next segment up to the next crossing. Induction on the crossing number joins all segments. The exterior side with the final infinite segment is preserved because the two lists have the same length and the walk ends outside the band. This also works if both lists are empty.

The duplicate has exactly the old ordered crossings on its boundaries. One can therefore insert any number of copies. A finite computation with a match proves escape for a whole arithmetic progression of placements. See [Poses.md](Poses.md) for multiple moving marks and for coverage of possible nonunit strides.

## Three marks near the ant and the fourth anywhere

**Theorem.** If at least three of four distinct black sites lie in [−2,2]², every placement of the remaining site produces a permanent highway. This allows a mark under the ant and any ordering of first contacts. In fact the fourth mark need never be read. The result also applies after simultaneous translation and rotation of the start and board.

Run the following from this directory, keeping assertions enabled.

    c++ -std=c++17 -O3 Triple.cpp -o Triple
    ./Triple 2 0 2300 60 > triples.out
    cmp triples.out triple5.txt

The program enumerates all 2,300 unordered triples in the box. For each triple it proves a highway with repeating first-read phases using the half-plane check. Fix a fourth square q not in that triple. Until the first baseline read of q the fourth mark makes no difference. If q is never read, the baseline certificate settles it. Otherwise q must be fresh at this contact. Inserting the mark immediately before that read exactly reproduces the walk starting with all four marks.

After the certified baseline block the program extends the path by 60 periods and one more reference period. It tests every eligible fresh site through that period. The reference period lies strictly beyond the u scores of the original triple and the certified baseline prefix and block. Precisely 22 sites of this period are fresh for each triple. The first-read comparison proves that every later candidate is one of those 22 translated by a nonnegative integer multiple of d.

For each of those sites, the code checks a band of width four beyond the origin and the entire original triple, with upper cut at or below q. It checks the crossings of the perturbed walk, optionally extending its proved final block by 50 translates to put the tail on one side. The band proof shifts just q by any multiple of d. It is immaterial whether any of the other three marks remain unread. Before the next test the recorded flips are undone, and the baseline is replayed one further step.

The run [triple5.txt](triple5.txt) certified 4,617,501 representatives, including 50,600 infinite families. The longest directly tested trajectory ended its certificate at time 249,399. Different triples may describe the same four-mark board. No uniform time bound on arbitrary distant placements follows.

These arguments use first-contact and crossing-list ideas from the [three-mark analysis](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/paper/README.md) and the [project's prior work](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen).
