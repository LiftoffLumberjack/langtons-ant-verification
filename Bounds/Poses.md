# What happens if the ant starts somewhere else?

## Statement

The files use the classical right-on-white, left-on-black rule. Read, turn, flip and step. Coordinates increase to the east and north. Let W be the thirteen-square covering set of this project. For each set B in [boards.txt](boards.txt), keep an ant at the origin facing north and consider every set

$$
Q B+z,\qquad z\in\mathbb Z^2,\quad Q\in D_4.
$$

Here the eight transformations are the four rotations and those rotations after x is replaced by −x. Reflections are tested explicitly because the turn rule is handed. Allowing arbitrary starting positions and headings on the original board is equivalent to just the rotation and translation part of this test.

**Result.** For each of the seventeen listed patterns, all placements other than the original (Q = identity, z = 0) have a permanent highway. Of the seventeen original starts, fifteen miss infinitely many points, one misses exactly two, and W covers the plane. Moreover, for each of the thirteen ways to remove one point of W, **every** placement of that twelve-point shape, including every placement of its mirror image, has a permanent highway.

Thus W has exactly one covering starting position and heading. No change of that pose or reflection can compensate for deleting a point. This is an assertion about the named sets. It does not classify all sets of a given size.

## Data and credits

Line i+1 in boards.txt begins with the cardinality of board i, followed by its coordinate pairs. The [catalogue](https://github.com/nasqret/langton) and the work of the following contributors supplied the first fifteen examples, in the convention used here.

| Indices | Marks | Source |
|---|---:|---|
| 0, 3–6 | 9 | Bartosz Naskręcki |
| 1–2 | 9 | Henrique Balieiro |
| 7–8 | 10 | offroad-ant |
| 9–10 | 10 | Henrique Balieiro |
| 11 | 11 | offroad-ant |
| 12 | 12 | Peiyuan Cai |
| 13 | 12 | offroad-ant |
| 14 | 14 | Peiyuan Cai |
| 15 | 11 | The two-hole board from this project, using (0,6) from offroad-ant's pattern |
| 16 | 13 | [W](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen), this project |

The coordinate files are authoritative for the claims. The visit method builds on Benjamin Gundersen’s approach, the catalogue's expanding walks, [Aussiemini’s earlier study](https://github.com/Aussiemini/langton-spirals/blob/main/visits.md) of the first three nine-mark boards, and the [earlier turn-word method](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen). The translation argument builds on the first-contact and band-copying methods described in [the project](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen) and [Qunxing's three-cell work](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/paper/README.md). No historical priority is claimed.

## Run the checks

Use Python 3.9+ with assertions enabled and a C++17 compiler. Run the commands in this folder. Progress on standard error is separate from each result file.

    c++ -std=c++17 -O3 Placement.cpp -o Placement
    ./Placement 40 0 0 < boards.txt > main.out
    cmp main.out placements.txt
    ./Placement 40 0 1 < deleted.txt > deletion.out
    cmp deletion.out delete-log.txt
    python3 -B Atlas.py > visits.out
    cmp visits.out atlas.txt

The first program proves the highway cases. It can only defer an original placement, at most once per pattern, and requires all seventeen such exceptions. It allows zero exceptions for the deletions. Atlas.py separately proves all seventeen exceptional trajectories. A candidate time limit is never used to deduce a nonperiodic walk. The files [placements.txt](placements.txt), [delete-log.txt](delete-log.txt) and [atlas.txt](atlas.txt) give the receipts. The placement counts include the original exceptions among the finite cases.

## Exhausting all relative poses

The blank ant's path from read F = 9,977 repeats a block of 104 reads with displacement d = (−2,−2). Placement.cpp verifies the first repetition by equality on the forward rays, as proved in [Bands.md](Bands.md). Use u = −x−y and v = x−y. Translating by d adds four to u.

If a set is never touched on the blank walk, the blank walk persists. Otherwise the first contact occurs at a fresh site of that walk. Enumerate each transformation Q and each choice of the first mark. Align it with that fresh site. Reject that alignment if any other transformed mark was read at an earlier time. The ant has the blank pose and coloring up to this time except for the untouched marks. This justifies inserting the whole set immediately before contact.

The finite portion contains all contact times strictly before F + 40·104. Use the next full cycle as a representative for every later one. To see that a later first contact with an aligned set gives an admissible representative, translate that set back by the appropriate multiple of d. No point of the representative set is in the pre-F footprint. Indeed the input checks bound the change of u between any two of its points by 64. The code checks that even the phase of smallest u in cycle 40, minus 64, exceeds the largest pre-F score. If a representative point had been read at or after F before the proposed contact, the corresponding translated read would contradict the later first contact. This gives all candidates, independently of distance.

## Proving the infinite placement families

For a finite prefix and final block, check the permanent highway by translated equality on every forward read ray. The radius includes all trajectory positions and all initial marks, even those left unread. The simulator reserves a flagged border, aborts on hitting it, and verifies the displacement componentwise as well as the restored heading. In cycle 40 the blank positions have x from −99 to −94 and y from −78 to −70. Even 230 extra diagonal shifts and a relative mark offset of 64 keep both coordinates within 623 of the origin, well inside the array. All later translations are mathematical consequences of the certificate.

For each unbounded family use two cuts at u = k and u = k+4r, where k ≥ 1, all marks lie at or above the upper cut, and r is a positive integer. The final block lies entirely in an exterior whose drift points outwards or parallel. The code can extend a certified block before selecting the cuts. It compares the entire ordered crossing lists. The integer used for one crossing encodes the departure v, the sign of the change in u and the sign of the change in v. Those signs and v determine both directed endpoints relative to the cut.

By the band argument in [Bands.md](Bands.md), a match proves escape after translating the whole initial set by every nonnegative multiple of r d. If r exceeds one, the code covers the remaining residue classes separately. If no match is available, the current placement already has a direct highway certificate. The next placement is tested from time zero with a new search for a band.

More precisely a job represents shifts j + n s for all integers n ≥ 0. It verifies j directly. If a matching r divisible by s is found, the job covers j + n r and creates jobs of stride r starting at j+s, j+2s, …, j+r−s. Otherwise it creates the single job (j+s,s). No positive remainder is dropped. All jobs must finish successfully. The fixed resource limits cause a failed check if they are reached. The finite proof tree then covers every permitted shift.

## Proving the original spirals

Atlas.py uses a simulation to propose an infinite sequence of turns. All subsequent verification is deterministic and independent of how plausible the proposal looks. Each proposed lap n = 0,1,… consists of a fixed list of rows. A row has a+bn copies of one 32-step word V followed by a fixed word. The code draws V and checks that it restores the heading and advances four units along it. Drawing each row also checks its affine starting position. The final pose is the following lap's initial pose as an identity in n. The prefix and all lap programs therefore give one proposed read at every time.

Write a lattice point (4X+i,4Y+j) with 0 ≤ i,j < 4. At any given letter of a word, coordinate residues are constant. After the residues are removed and the coordinates divided by four, choose an order of the axes N,T so each occurrence has the form

$$
N=p+Fn,\qquad T=q+Jn+Gc.
$$

Here c indexes a copy, F is ±1, and |J| ≤ 1. For V, G is ±1 and |b+GJ| ≤ 1. For a fixed word put G = c = 0. These conditions are checked for every letter. There is at most one matching event per letter. Set n = F(N−p), reject negative n and put d′ = T−q−Jn. A fixed letter requires d′ = 0. For V take c = Gd′ and require 0 ≤ c < a+bn. Prepend the true prefix visits to the events sorted by lap, row, word type, copy and letter.

Let M bound the absolute p and q values and the scaled seed and prefix coordinates, and let A be the maximum a. The code takes C = 2M+A+1. All necessary inclusion and order comparisons are signs of affine forms with constant terms of magnitude below C. In particular a+bn−c = a+Gq−GT+(b+GJ)n. The variable parts are among 0, ±X, ±Y, ±2X, ±2Y and ±X±Y. If the lap, row and word type tie, the difference of copy indices is constant because the tangent, G and J agree within a V row. The remaining order is fixed by the word.

Keep the signs and order of |X|, |Y|. Clip the smaller magnitude and the difference of magnitudes separately to at most C. Every listed variable part keeps its sign. Its magnitude is a nonnegative integer combination of those two quantities. Thus it either stays unchanged or remains at least C, and the comparison survives adding the constant. Prefix and initial-set membership are preserved as well. The code tests every resulting representative and all sixteen residues. At each point the proposed colors alternate from the true initial color. Induction on time proves that the proposed walk is the actual ant walk.

Finally every empty visit list has difference strictly below C, as checked. If its smaller magnitude is also below C, it gives just one omission. If that magnitude equals C, the full preimage is one diagonal ray with step (±4,±4). The code optionally coalesces isolated predecessors of a ray into the same ray. An output line `omit i x y a b` means the entire set (x,y)+j(a,b) for integers j ≥ 0 is omitted by board i. The zero step denotes a singleton. These lists give the *entire* complement. In particular the first fifteen all miss infinitely many points, board 15 misses just (−3,3) and (−2,9), and board 16 misses none.

These original trajectories cannot be permanent highways. Their complements are each contained in finitely many lines and points, while a highway visits only finitely many parallel lines and a finite prefix. A finite union of lines and points cannot cover the lattice. This also explains why adding or changing a finite prefix before any suffix of one of the first fifteen spirals cannot yield coverage. Its infinitely many omissions cannot be repaired in finitely many steps.
