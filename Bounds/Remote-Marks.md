# A geometric obstruction to complete coverage

Use the classical ant on the integer lattice, turning right on white and left on black, flipping the cell and stepping. It starts at the origin facing north, with north increasing y. A read is counted before moving. All indices start at zero.

**Theorem.** Suppose every initially black square p is outside [−87,87]². Suppose every two distinct initial marks p and q satisfy

- |(pₓ+pᵧ) − (qₓ+qᵧ)| > 71 and
- |(pₓ−pᵧ) − (qₓ−qᵧ)| > 71.

Then the ant encounters at most two distinct initial marks and eventually follows a permanent diagonal highway of period 104. This holds for any number of initial marks, with no upper bound on their distances. In particular, **any complete cover must have a mark in that box or two marks within 71 in at least one diagonal coordinate.** These are necessary conditions only. A pair arbitrarily far apart may have equal diagonal coordinates.

The proof uses the 22 possible first-contact phases from Hao Ke’s [one-cell analysis](https://www.kehao.me/papers/langtons-ant-one-black/paper-v0.2.1.pdf). A separate half-plane argument in `Ray-Reduction.md` handles 21 phases. Here we check the remaining phase **twice in succession**. The required finite calculations are in `remote.py` and `ray_check.py`. Keep the two scripts together and run `python3 remote.py`. The checker uses integer coordinates and Python’s standard library. This is a computer-assisted argument, without formal proof-assistant verification. No priority claim is made.

## Notation

Write u(x,y) = −x−y and z(x,y) = −x+y. Let gap(p,q) be the smaller of the absolute differences of these two coordinates. Put

- A = (−15,10), v = (−2,−2),
- B = (−21,35), w = (−2,2),
- C = (46,−58).

Then u(v) = z(w) = 4 and u(w) = z(v) = 0. The blank highway at time 9,977 begins at A facing west. Its 104 reads relative to A form the list H. The list G is H turned clockwise by 90°, so its drift is w. The exceptional phase is 72, with H[72] = (−2,−8) and G[72] = (−8,2).

## The two exceptional excursions

For **all** integers m ≥ 35 and n ≥ 24, define

- P = A + m v + H[72] = (−17−2m, 2−2m),
- Q = B + n w + G[72] = (−29−2n, 37+2n).

On the board with just P, at time 9,977 + 59,409 + 208m the ant reaches B facing north and begins the G highway. On the board with P and Q it still reaches B at that time. After a further 74,890 + 208n steps it reaches C facing south and follows the standard highway with drift (2,−2) forever. These statements include all m and n independently. In particular they do not require that one be much larger than the other.

The proof starts with m = 35, n = 24 by direct replay. The routine `permanent` checks that each advertised terminal route continues forever, by checking equality of the shifted coloring on every future translated read, as explained in `Ray-Reduction.md`. The code also verifies the headings and phase alignment of those routes.

Consider either excursion, the first from A to B and the second from B to C. Use e for its outward drift, s for its increasing diagonal coordinate, k for its parameter, and L for the number of returning blocks. The symbols in the next table apply to the base case.

| Excursion | e | s | k | L | cut d |
|---|---|---|---:|---:|---:|
| First | v | u | 35 | 33 | 94 |
| Second | w | z | 24 | 27 | 83 |

The `arm` check verifies the following exact partition of the steps, using their read positions in absolute coordinates. Addition to a list means translating each position.

1. The 104-read block F, then F+e, through F+(k−1)e. The block F is H+A or G+B.
2. An excursion E of 51,168 reads, including the first contact with its mark at index 72.
3. The 104-read block R+(L−1)e, then R+(L−2)e, through R, in that order.
4. A fixed remaining segment Z.

For an increase of k by one, add F+k e immediately before E, translate E and the corresponding initial mark by e, and insert R+L e immediately after the translated E. This increases L by one. The displacement of each new block cancels that of the other. The checks at the joins ensure that position and incoming direction agree, including the entry to E and the return from it. Thus we have a proposed trajectory with the same turns on each copy of a block. It remains to prove the ant reads exactly the colors required by those turns.

The checker verifies the following margins, including the initial marks and the permanent tail. The low pieces are F and R at the low end, Z, every exterior segment, the tail and the other mark if present. They all have s < d. The high pieces are E, the moving mark and the new blocks F+k e and R+L e. They have s ≥ d+4. Here s(e) = 4.

On the side s < d+4, the added blocks, E both before and after translation, and the moving initial mark are absent. Every read at every square there, in time order with its turn, is unchanged.

On the side s ≥ d+4, the new list of reads at any square p, including the turns, equals the old list at p−e. The fixed exterior segments, other mark if present, and the permanent tail are absent from both p and p−e since s(p−e) ≥ d. The new outward blocks starting with F+e are translations of all the old outward blocks. The new returning blocks down through R+e are translations of all the old returning blocks. E is translated too. The additional low-end F and R in this comparison cannot reach p.

In each case the initial color at p matches the old color at the comparison square. Thus alternating the color on every successive read gives exactly the required turn colors. This proves the proposed trajectory by induction on time. The same inequalities persist after increasing k because the high pieces move toward higher s, the low pieces stay fixed, and the other excursion is stretched orthogonally to s. This gives simultaneous induction in the two parameters. The one-mark version uses the same argument with the G highway as the terminal route.

## From the excursions to arbitrary remote sets

Treat all untouched marks as white until the moment one of them is first read. If there is no first contact, the blank highway persists. Otherwise the blank prefix and the first 35 cycles through cycle 34 lie inside the box of radius 87, so the first contact occurs in a cycle m ≥ 35. The checker verifies that the history at A is behind the half-plane threshold of `Ray-Reduction.md` by then.

At any of the 21 ordinary first-contact phases, the unperturbed history therefore has the universal half-plane form at the cycle start. The checker confirms that after this contact every subsequent read on that single-mark trajectory has gap at most 60 from the mark. The finite prefix to the outgoing highway is checked directly. The transverse coordinate of the outgoing highway is constant under its translation, so one block suffices to check its tail. No other initial mark can then be read.

At phase 72 the ant instead follows the first exceptional excursion. Every read on the F and R blocks differs from P by at most 71 in the transverse coordinate z. Every read of E has gap at most 71 from P, and Z lies in the box of radius 87. These facts persist under the extensions, since E moves with P and the block translations preserve z. Thus no second initial mark intervenes before B.

At B the first 24 cycles of G lie inside the box. All earlier reads and P have z at most 82, uniformly in m. Since z(B) = 56, after 24 cycles they have relative score at most 82−56−4·24 = −70, strictly behind the required threshold −68. Rotating the ordinary check preserves gap. If a second initial mark is read, the ordinary phases again preclude any further mark. At the exceptional phase the second mark must be Q. Its F and R blocks, E and Z obey the corresponding checks with transverse coordinate u. The southeast terminal highway stays within 71 of Q in u forever. No third distinct initial mark is read. This proves the theorem.
