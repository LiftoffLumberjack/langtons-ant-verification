# A two-parameter escape theorem for a perturbed spiral

For the eleven-mark board S and rule in [Single.md](Single.md), let E be the set of lattice sites outside S where placing one more initial black square gives a permanent diagonal highway. For centered squares the result here is

$$
\liminf_{R\to\infty}\frac{|E\cap[-R,R]^2|}{(2R+1)^2}
\ \ge\ \frac{1769}{2048}.
$$

The proof below uses exact computations, an algebraic recurrence for the colors at first contact, and insertion of repeated strips in the subsequent walk. It includes walks that return through the old spiral. The separate finite box and diagonal exclusions do not enter this density calculation.

## 1. Indexing and the finite certificates

Read [TurnWords.md](TurnWords.md) and [FirstReads.md](FirstReads.md) first. They prove the unperturbed schedule, including first visits. We use the following notation for the 128 main families. In row j let the number of repeated 32-letter words be a + bn. For a selected sign s and offset m put

$$
 n=L+H,\quad f=\mathbf 1_{b=2\ \mathrm{or}\ s<0},\quad c=fn+sL.
$$

The marked site is the position at offset m in copy c, indexed from zero. Both L and H are integers at least 32. The signs, offsets and numbering are enumerated in [Assess.py](Assess.py). A row with b = 1 has one sign, negative for an even row and positive for an odd row. A row with b = 2 has both signs. Offsets are 0, 1, 2, 10, 11, 12, 15 and 21 in that order. Families are numbered from 1 in increasing row, sign and offset order. A contact initially set black is equivalent to inserting that mark just before its first read. Proving freshness separately is essential, since the color alone cannot distinguish zero prior reads from two.

Each row of [witnesses.txt](witnesses.txt) or [extra.txt](extra.txt) specifies a label, j, s, m, starting L and H, a period p in {1,2,4}, two cut inputs, a width B used for ties, the number of moves after contact in the representative, and a mode. Its claim covers

$$
 L=L_0+p i,\qquad H=H_0+p j',\qquad i,j'\ge0.
$$

In the following, the two independent increments are called i and j′. [Plane.cpp](Plane.cpp) checks modes 0 through 2. [Extra.cpp](Extra.cpp) checks mode 3. Both start with the actual eleven squares and contain the row lengths. The following proof applies to both files. [Jump.md](Jump.md) gives a separate calculation for family 124, where the increment periods are 4 and 6.

## 2. Representing the expanded sites

The program assigns a tag to every black site at contact and every position of the finite representative after contact. Put w₀ = 4p. For modes 0 and 1 let w₁ = 4p. For modes 2 and 3 let w₁ = 2p. These widths are positive integers. An ordinary site z with vectors A₀,A₁ represents the single site

$$
 z+w_0 i A_0+w_1 j' A_1 .
$$

A site in a strip of type a additionally has a nonzero direction D and represents all sites obtained by adding wₐ k D to that expression, with k ranging from 0 to i if a = 0, and 0 to j′ otherwise. Only one type of strip can be active on a site. Any conflict causes rejection. Components of Aₐ and Aₐ+D are between −1 and 1, or between −2 and 2 for a = 1 in modes 2 and 3. This follows by adding one signed unit contribution per insertion interval. In an oppositely directed strip the contribution changes from the second signed coordinate vector to the first.

The integer arrays encode (x,y) by x+4096y with a fixed offset for positions. Signed displacements in the tags carry no offset. The functions Ldir and Hdir either use the original coordinate order or interchange the axes. In this paragraph call the resulting absolute coordinates X and Y. The first coordinate is stretched by inserting copies of one or more intervals on its positive and negative halves. The second can use a different set of intervals. Close to X=Y its motion is tied to the first coordinate. The other options provide ties near X−Y=4H or near a line of constant X+Y. These permit a route that crosses from a side of the spiral to an axis or to another side. The exact choices are the short functions config and tag. No classification of the global shape of the perturbed path is assumed.

### Disjointness

The routine separate checks the initial black support together with all the positions of the finite path, including its endpoint. Distinct first coordinates have disjoint sets of images. Indeed they undergo an ordinary one-dimensional insertion at disjoint absolute-coordinate intervals, each of positive lower endpoint. Within a copied interval, distinct first coordinates have distinct residues relative to the width. Outside it all subsequent coordinates move past the inserted copies. The same argument applies to negative coordinates by reflection. In any fixed image column the original column and the horizontal copy index, if present, are thus fixed.

Within an original column sort distinct sites by increasing signed second coordinate. For two consecutive sites with different tags, compare the largest second-coordinate shift of the lower with the smallest of the upper. This is a coefficientwise test for the two nonnegative parameters. For a horizontal copy index the two sites must use the same index. Their difference is affine in that index, so the two endpoint comparisons in separate suffice. A purely vertical strip has an independent index. Its extrema are used in the comparison. Non-strict ordering of shifts preserves the strict original separation.

Consecutive sites with identical tags move together except for a pure vertical strip. In that case they lie in a single interval of width wₐ at the recorded level, so distinct original sites have distinct residues modulo wₐ. This remains true throughout a run of identical tags. The other comparisons separate that entire run from its neighbors. Distinct copies of one site are separated by the nonzero strip direction. This proves injectivity wherever a black cell or read is used. The construction needs no images of the other white cells.

## 3. Proving the entire board at contact

The routine prior compares **complete finite sets**, without a probabilistic hash or a spatial cutoff on the theorem. It compares the proposed images of the representative black set with the actual black set at each sample. It also checks the position and heading. Here is why the small rectangular array of samples suffices.

Encode a finite black set by the sum of monomials XˣYʸ at its sites, in the rational function field over the two-element field. Negative exponents are allowed. This representation is injective. A flip adds the site's monomial and a translation multiplies by a monomial. We reason in the field without numerically substituting for X or Y.

Hold one parameter fixed and let the other be t with growth period p. In a complete lap h, a letter of a variable row contributes

$$
 U V^h\sum_{c=0}^{a+bh-1} J^c
 = U V^h (1+J^{a+bh})/(1+J).
$$

Here U is a fixed monomial, V is the displacement per lap and J is the nontrivial copy displacement monomial. Both endpoint velocities, those of V and of V Jᵇ, have components in {−4,0,4}. A fixed letter contributes just the first type of term. These velocities follow from the verified row schedule. [RingData.py](RingData.py) also checks the endpoint component bounds on the same templates. All velocities are multiples of four.

The board consists of the fixed prefix, the XOR of the complete laps 0 through n−1, the partial lap, and the inserted mark. Summing any complete-lap contribution over h gives a geometric sum. For ratio 1 this is n reduced modulo two. Every other ratio gives a constant and an exponential in t. Completed rows of the partial lap give the same exponential types. In the active row the number of full copies is c = fn+sL, followed by the letters strictly before m. The start and the moving endpoint of that progression again have coordinate velocities among {−4p,0,4p}. This follows since the copy-count slope divided by p is f+s or f, between 0 and b, and the displacement is axis-parallel of magnitude four. The extra mark itself has the endpoint velocity. The heading is fixed by the offset. The position is affine and its equality follows from the base and one increment in each independent parameter.

Thus the true board, as a sequence in t, is annihilated by the monic shift polynomial with roots

$$
 X^{a w}Y^{b w},\quad -d\le a,b\le d,
$$

and one additional factor for root 1. Here d = 1 and w = 4p, except for the split second parameter where d = 2 and w = 2p. The extra factor handles n modulo two. Indeed a first difference of a linear sequence is constant, and the second vanishes. A sum of exponentials satisfies the product recurrence since shifts commute.

For the proposed board each ordinary site is exponential. Each duplicated strip contributes a geometric sum with nontrivial monomial ratio, so its two endpoint terms use exactly the allowed velocity bounds. If the other parameter indexes the copies, that number of terms is constant in t. Consequently the difference of the actual and proposed boards satisfies the same recurrence of order 10 or 26. This argument needs the common annihilator, not equality of separate summands.

Equality for the first 10 values of i and first 10 or 26 values of j′ suffices. Extend first in i at each sampled j′, then in j′ at every i. The base sample agrees by definition. The rest are tested by exact replay from the stored beginning of the given double lap. This proves the entire contact state for all i,j′. Neither an observed trend in times nor coincident finite windows would suffice.

## 4. Carrying the path through the enlarged board

In pump each step must either preserve its tag or cross between a strip and an adjacent ordinary part. The two ordinary velocities at the strip boundaries are its base velocity and that velocity plus its strip direction in the active parameter. The other parameter is unchanged. The chosen longitudinal coordinate increases by one in the strip direction, and a crossing must straddle the specified cut. A record stores the departure position relative to that cut and the directed unit step. It determines both endpoints and the incoming heading after the crossing.

Group consecutive crossings using the same strip tag. This compares **each chronological group separately**. The lower and upper lists in each group must be identical after translation through one strip. The trajectory starts and ends on ordinary sites, so at a change of strip there is an intervening ordinary piece. Split there.

To insert one copy in a group, keep the original lower part and its strip. Attach a translated copy of the strip and upper part. At their interface the two ordered crossing lists coincide, including direction. Start on the side prescribed by the original endpoint. Between crossings follow the next original segment on the current side. At a crossing the next record on the opposite side specifies exactly the required arrival and heading. By induction this uses the successive local segments in their original order. Both lists are consumed together, with the prescribed final endpoint. Each retained part, including each copy of the strip, sees its original local read and flip history. The external lists still coincide up to translation, so the construction iterates. Apply the common translation of the whole group as well.

The groups concatenate at matching ordinary sites. Distinct groups can use the same cells, but retain their original chronological order in every copy. Disjointness from section 2 and the exact starting colors from section 3 now give the claimed trajectory by determinism. The number of steps can change with the parameters.

## 5. Certifying escape

travel checks a 104-step block with restored heading and displacement d = (±2,±2). For every read position z of that block it checks the color immediately before the block at z+kd equals the color immediately after at z+(k+1)d, for k ≥ 0. This uses the flipped parity of the block to reconstruct the old board. Beyond the bounded black support both colors are white. This equality on forward rays forces a translated copy of the block. Corresponding flips preserve the equality, proving perpetual repetition by induction.

The routine extends the verified walk by 50 periods. Choose a signed coordinate increasing by two under d. Let b be its minimum among reads of the last block. No black site at contact reaches b. Every trajectory site at or above b and the whole final block must have one common ordinary translation. Its signed component is the largest allowed growth, 4p per increment in the appropriate parameter. No other site can shift farther along this coordinate. Thus the enlarged board above the translated threshold has exactly the translated color histories. All forward rays of the block lie there. The same permanent highway follows.

The code checks array margins on every simulation. Before extending a verified block the read positions are within radius 1,898 and the array half-size is 2,048. Rays advance monotonically in each signed component and do not reenter after leaving the checked square. A failed test stops verification. The finite search limits provide no information about untested trajectories.

## 6. Counting and limitations

Give L and H their independent residues modulo four. Each main family gives 16 such pairs. For both coordinates at least 144, the starting thresholds of all witnesses are met. A period p dividing four covers (4/p)² pairs. The two verifiers and [Assess.py](Assess.py) check these counts and disjointness.

| Check | Witnesses | Newly covered pairs |
|---|---:|---:|
| Plane.cpp | 237 | 1,719 |
| Extra.cpp | 30 | 42 |
| Jump.cpp | 18 | 8 |
| Total | | 1,769 |

For Jump.cpp the 18 witnesses cover family 124 with H even or L odd. The case with L and H odd is already included, leaving eight new pairs with even H. This uses the whole residue calculation modulo 4 and 6 in [Jump.md](Jump.md). No contribution from a set of rays is added to the two-dimensional density.

For each such pair the number of choices with L,H ≥ 144 and L+H ≤ N is N²/32 + O(N). They are distinct first reads by [FirstReads.md](FirstReads.md). Every site in double lap n has maximum norm at most 4n+28. Set N = floor((R−28)/4). Summing gives at least 1,769 R²/512 + O(R) proved escapes in the square, as claimed. A finite lower bound per pair, when N ≥ 294, is (K+1)(K+2)/2 with K = floor((N−294)/4), since each residue has a representative between 144 and 147.

The [remaining table](remaining.txt) lists the 279 pairs outside this accounting. The cases below the two thresholds and the residual one-parameter rays also require separate treatment. The result gives a certified lower bound on escape, not an estimate of the true fraction of complete covers.
