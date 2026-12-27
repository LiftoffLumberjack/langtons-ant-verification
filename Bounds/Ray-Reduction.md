# One possible ray for a distant final mark

This is a necessary condition for covering the plane in classical Langton’s ant. It works for every finite initial board whose ant eventually follows the standard highway. The argument gives a computable finite set of exceptions and one ray. It does not rule out that ray.

Hao Ke’s [one-cell analysis, sections 4–7](https://www.kehao.me/papers/langtons-ant-one-black/paper-v0.2.1.pdf) identifies 22 channels and the exceptional phase 72 for a perturbation of the blank trajectory. The calculation here uses that observation and independently reconstructs the 21 exclusions with a common half-plane. This formulation accommodates arbitrary finite history and needs no replay of the original board after the highway starts.

## Statement

White turns right, black turns left. Flip the current cell, then step. North is positive y. A read occurs before the move. All phase and time indices start at zero.

Fix a board B with a finite set of initially black squares. Suppose that from time T onward its reads follow the same 104-step cycle as the blank run from time 9,977, up to translation and rotation. One may wait to reach this phase. Rotate the coordinate system so that the ant faces west at T. Write a for its position and v = (−2,−2) for the drift per cycle. Let b be the set of black squares at T relative to a. Put

- s(x,y) = −x−y,
- M = max of s on b, taking M = 0 if b is empty,
- m₀ = max(19, ⌊(M+68)/4⌋ + 1).

If adding a previously white square q to the **initial** black squares of B yields full coverage, either

1. the original walk reads q strictly before time T + 104m₀, or
2. q = a + (−2,−8) + m v for some integer m ≥ m₀.

The finite set in the first alternative can be listed by direct simulation. The second lies on one half-line at spacing two in each coordinate. Among placements in [−R,R]², it contributes at most R+1 candidates for integer R ≥ 0. The conclusion remains valid with “full coverage” replaced by “infinitely many distinct values of both x+y and x−y.”

For any proposed four-mark covering board, one can delete any of its four marks and apply this test to the remaining three whenever their standard highway is established. No assumption about the order of the four first visits is required. The constants T, a and M can depend on the retained triple. The result gives no uniform bound on the size or location of such triples.

## Argument

Let H be the ordered list of the 104 positions in the standard cycle relative to a, with repeats. Let W consist of the positions of odd multiplicity in H. The finite checker verifies 0 ≤ s(p) ≤ 10 for p in H. For the board at the start of cycle m, with origin translated to a + m v, the black set is the symmetric difference of

- b − m v, and
- W − k v for k = 1,…,m.

Indeed the cycle with index r flips exactly W + r v in the coordinates centered at a, and subtracting m v gives k = m − r. The identity holds even if wakes overlap.

For m ≥ m₀, all of b − m v has score below −68, since s(v) = 4. For k ≥ 20, all of W − k v has score at most 10 − 80 = −70. Thus in the half-plane D = {p | s(p) ≥ −68}, the state in these moving coordinates always equals the fixed finite set S obtained by taking the symmetric difference of W − k v for k = 1,…,19 and intersecting with D.

Adding q can change the walk only at its first read on the original walk. A mark never read leaves a highway, which misses infinitely many lines. Assume that the first read occurs at phase j of cycle m ≥ m₀. Then q = a + m v + H[j]. The point H[j] must be absent from earlier phases of H. Also H[j] + k v must be absent from H for each k ≥ 1, since such a point in the preceding cycle m − k would give an earlier read. Here it suffices to consider k ≤ 2 by the score range of H, and m ≥ 19. These two tests leave exactly the 22 indices

13, 14, 15, 27, 28, 29, 32, 38, 45, 46, 47, 55, 56, 57, 60, 61, 62, 70, 71, 72, 75, 89.

At the start of this cycle the modified board agrees inside D with S together with H[j], since this mark has never been read. For each j other than 72, the checker starts at (0,0) facing west on this finite board. It verifies a finite prefix followed by a permanent translating period of length 104. Every read of the prefix and the first period has score at least −68, and the period drift w has s(w) ≥ 0. Thus every future read also lies inside D. By induction on the steps, no earlier history outside D can affect the walk. The modified walk consequently follows a highway and cannot cover the plane, since either x+y or x−y takes only finitely many values. The remaining phase has H[72] = (−2,−8).

## How the infinite tail is checked

Run `python3 ray_check.py`. The code needs only the Python standard library. Computations use exact integers and sets. There are no third-party tables. Candidate times in OFFSETS are witnesses checked by replay, without a minimality assumption.

For a suggested beginning of a permanent period, write C for the black set, F for the 104 read positions, C′ for the resulting black set and w for the displacement. Check that the heading is restored and both components of w have absolute value 2. Form U as the union over p in F of p + k w for integers k ≥ 0. The function `permanent` tests whether the finite set C Δ (C′ − w) is disjoint from U by exact divisibility tests. This is equivalent to agreement on U.

In the moving frame, the next block therefore has the same starting coloring on U, hence repeats the same reads and flips on F. Since U + w is contained in U, the subsequent translated block again agrees on U. This inductively proves the infinite claim. The same test establishes the blank reference cycle.

These are computer-assisted finite checks in ordinary Python, not a proof checked by a proof assistant. No finite exclusion of fixed triples settles the absolute minimum.
