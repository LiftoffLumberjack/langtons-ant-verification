# Finite counts without double counting

Let R be an integer at least 640. The square of radius R contains (2R+1)²−11 possible additions to S. The program [Census.py](Census.py) gives a lower bound on failures in this finite square. See [census.txt](census.txt). It includes only the following disjoint parts.

1. All 1,640,950 placements in the radius-640 square.
2. The two-parameter highway families outside that square.
3. The certified diagonal strip highways outside that square.
4. Points of the eight rejoining rays outside that square.

The tables in [Assess.py](Assess.py) index the certificates. Isolated probe results do not enter this count. All calculations apart from the final percentage use integers.

## Main families

Write the coordinates of each first read as affine functions of L,H using [FirstReads.md](FirstReads.md). One coordinate has the form ±(4L+4H+d), with 14 ≤ d ≤ 27. The other is a constant plus ±4L or ±4H. The code checks these identities and checks that 128 minus the absolute value of the latter constant exceeds 16. Since L and H are at least 32, the first coordinate is larger in magnitude by more than 16, and the smaller magnitude also exceeds 16. Thus these sites are outside the diagonal strips and the four rejoining rays parallel to an axis. Their exact maximum norm is 4L+4H+d.

For each family and residue pair modulo four, take the first allowed pair l,h of each applicable certificate. The family-124 certificate has been reduced to its parity condition in [Growth.md](Growth.md). If several certificates apply, the program checks that a single starting pair is coordinatewise minimal. So the union is precisely L = l+4i, H = h+4j with i,j nonnegative. Put

$$
 K=\left\lfloor\frac{R-d-4(l+h)}{16}\right\rfloor.
$$

There are zero choices for negative K, and (K+1)(K+2)/2 otherwise, by summing over i+j ≤ K. Distinct first reads give distinct placements. Subtract the same count evaluated at 640 for each pair. There are 1,769 such pairs.

## Diagonal strips and rejoining rays

The [diagonal proof](RingProof.md) certifies a collection of phase and residue pairs (p,j). In each, the radius is r(p)+4m with m positive and congruent to j modulo 60. Individual checks fill every initial gap before the corresponding infinite progressions begin. The code counts these arithmetic progressions between radii 641 and R by subtracting integer quotients. The four diagonal rejoining phases are explicitly disjoint from this collection.

The [rejoining proof](Single.md) supplies eight disjoint rays of the form a+kd. For k ≥ 0 the radius is r(a)+4k. Four are diagonal and four have a fixed coordinate of magnitude at most eight. Disjointness can be checked directly from the listed anchors and strides. The four diagonal rays stay in different quadrants. The rays on each shared axial line use different residues modulo four. Subtract the count through 640 here too.

## Cross-check

[CheckEdges.py](CheckEdges.py) enumerates each point at radii 641, 642, 643, 644, 812, 1030 and 1488 once. It uses first visits and the pointwise certificate rules to check the difference of the counts at successive radii. The columns of [edges.txt](edges.txt) are radius, main highways, diagonal highways, rejoins and uncounted points. This test checks the summation logic. The proofs of the certificates are separate.
