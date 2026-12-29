# One extra square on the eleven-square spiral

## Cross-check of Oliver Boersma’s result 6 and the 46,413 remaining progressions

Payden Miller · Independent researcher · 29 December 2026

Payden Miller initiated this investigation. OpenAI Codex developed the comparison and ran the checks. Oliver Boersma, working with Claude, published the classification being checked. The conclusion below is a computer-assisted replication. The unbounded motion argument still uses Boersma’s verifier. There is no claim here of a second independent proof of that entire argument, a Lean formalization, or a human peer review.

### Outcome

**No single added black square repairs this spiral.** The combined checks reproduce Boersma’s classification. Every initially white placement either leaves the same two sites unvisited or sends the ant onto a permanent diagonal highway, which misses infinitely many sites. We found **no disagreement**. The finite motions, the first-contact argument, the geometry of the infinite cover and the assignment of every remaining progression were checked independently. For motion after first contact in the infinite families, we reran Boersma’s verifier and checked its predictions against independent walks.

All 46,413 progressions in [our inventory](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/e195dc338e582cc5f0192451c20207c521313e26/Ant-97) have a complete assignment to highway cases. This resolves all 8,400 open source rows for the coverage question **when incorporating Boersma’s result**. Our earlier method on its own still leaves those rows open. It also leaves the minimum number of black squares for an arbitrary covering start open.

The [source classification](https://github.com/oliverboersma/langtons-ant-4x4/tree/88174d49d1708a71b88eaecfc7da3272fc332890/twelve#s-with-one-more-square) concerns exactly this eleven-square start, with the origin facing north, east and north positive, the ant turning right on white or left on black, flipping the square and moving one unit.

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
    (-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)

Choose a single initially white square and make it black. A permanent diagonal highway consists of poses repeating every 104 steps with the same heading and displacement $(\pm 2,\pm 2)$. Such a trajectory visits only a finite prefix and finitely many parallel rays, hence misses infinitely many sites.

### What we checked independently

| Test | Result |
|---|---:|
| Progressions handled by one family from index zero | 42,223 |
| Further progressions covered entirely by combinations of families | 4,157 |
| Progressions needing at least one direct check | 33 |
| Individual placements outside the distant families on those 33 progressions | 73 |
| Distinct family IDs used in the assignment | 8,311 |
| Unassigned indices across all progressions | 0 |

**One example.** Progression 2,771 on source row 704 is $(516,709+16k)$ for $k\ge0$. For $k\ge10$, take $10+3j$, $11+3j$, $12+3j$ to lines 21,927, 22,192 and 22,028 of the family table, respectively. Nine earlier indices are in other families. The remaining square, at $k=1$, is $(516,725)$. The direct checker first reads it at move 8,496,991 and has a permanent northwest highway certificate after another 1,604,608 moves. This is a certificate time. We did not minimize the onset time.

### Complete comparison of the two inventories

In `mapping.csv` each entry gives a progression number, its original source row, a starting index, an index stride and a family line. Progression and family line numbers count data rows starting at one. Original source identifiers are preserved. A positive stride represents every index $k=k_0+j\,s$ with $j\ge0$. A zero stride is a singleton. Family zero requires a direct certificate. The mapping contains 53,260 infinite classes and 6,836 singletons. The largest index stride is 15. All 73 direct cases occur on 15 source rows, at maximum-coordinate radii 709 to 816.

The C++ generator partitions the index set into residues compatible with the family steps, then handles the terms preceding each applicable family. The Python checker `confirm.py` uses a different test. With family step $w$, write $U$ for the outward axial step on the dominant coordinate and $V$ for the signed diagonal step of size $w$ on both coordinates. Ties use the vertical coordinate as dominant. A family from $p$ has the form $p+iU+jV$. Type 1 forces $j=0$, type 2 forces $i=0$ and type 3 permits both. Both coefficients must be nonnegative integers.

For each infinite assignment, the checker solves the two-by-two integer system twice, once for the starting point minus $p$ and once for its step. If both vectors have allowed coefficients, every later term is in the family by addition. For each progression, exactly one infinite class must occur in every residue of the chosen stride. The singleton set must be exactly the missing initial indices in those classes. This proves disjoint exhaustion of the indices without a search cutoff. Deleting one class and assigning another to a wrong family both trigger rejection. Input digests pin both original tables.

### Direct proof that the family domains cover the distant plane

`Cover.cpp` independently checks the geometric union. It only needs the family coordinates and a finite set of early visits. It avoids assuming that later first-visit patterns repeat because a finite run appeared periodic.

Divide the plane into eight sectors by signs and whether $|y|\ge |x|$. On axes assign zero the positive sign. Set $a=\min(|x|,|y|)$ and $b=\big||x|-|y|\big|$. These coordinates and the sector recover the original point. In these coordinates a type 1 step increases $b$, a type 2 step increases $a$, and type 3 permits both independently. We check that the rays on sector boundaries remain there. The table has 5,789 type 1, 7,763 type 2 and 8,802 type 3 families.

All anchor coordinates $a,b$ are less than $N=1152$. Every type 3 step divides 192. Three regions therefore suffice.

1. **Both coordinates below N.** Mark the family union directly. The 10,607,617 legal coordinate pairs include all signs and ties exactly once. Of these, 690,903 sites lie outside the family union, the largest radius being 816. All are in the finite first-visit region, the original eleven marks, or the two sites the baseline never reads.
2. **Both at least N.** Only type 3 can apply. Beyond all anchors, membership depends only on the two residues modulo 192. All 294,912 sector and residue combinations pass.
3. **Exactly one at least N.** Fix the other coordinate and sector. There are 18,424 legal half-lines. Beyond N, only type 3 families and parallel rays can apply. Check a complete period given by the least common multiple of 192 and the parallel ray steps on this line. The largest period is 2,496. For residues already covered by a type 3 family, one representative suffices.

The checker also simulates the baseline through the start of lap 259 and verifies all 22,354 anchor lap labels. Here Boersma’s lap $k$ starts at the first read of $(10+4k,8+4k)$. The original `boersma/cover.cpp` separately passes its own test of 1,399,296 sites over laps 200–247.

### Which exceptions are actually different?

There are two never-read placements, $(-3,3)$ and $(-2,9)$. Either leaves the trajectory unchanged. Boersma counts only added sites read by the baseline. His six listed singletons and one additional ray head give these seven sites outside the following eight rays.

    (-7,-9) (-5,-8) (-4,10) (1,12) (3,1) (5,-4) (-5,2)

| Ray anchor | Step | Distant return family line |
|---|---|---:|
| (−15,−9) | (−4,−4) | 2,935 |
| (−9,6) | (−4,4) | 3,361 |
| (0,−9) | (4,−4) | 9,880 |
| (10,8) | (4,4) | 9,895 |
| (−8,−15) | (0,−4) | 6,601 |
| (10,−2) | (4,0) | 10,754 |
| (−8,−14) | (0,−4) | 6,602 |
| (9,−2) | (4,0) | 11,572 |

Our previous ray starting at $(4,-13)$ gains $(0,-9)$ at its head. Our ray starting at $(-13,10)$ gains $(-9,6)$. The point $(-5,2)$ is the next earlier term on that second line. Counting it separately gives exactly the convention in this table. No exception is lost or added. The earlier turn-word and detour proofs (`baseline/TurnWords.md` and `baseline/Single.md`) preserve exactly the two omissions for all these starts. The point $(-5,-8)$ follows a separate spiral. The two never-read sites must be added only when counting all possible initially white marks.

**Counting consequence.** In the square $[-R,R]^2$ for integer $R\ge15$, the number $E(R)$ of initially white placements that do not lead to a highway, including the two never-read sites, is

$$
E(R)=2R-\begin{cases}
10 & R\equiv0\pmod4,\\
9 & R\equiv1\pmod4,\\
8 & R\equiv2,3\pmod4.
\end{cases}
$$

Indeed, the eight disjoint rays have starting radii $15,9,9,10,15,10,14,9$ and advance by four. Add $1+\lfloor(R-r)/4\rfloor$ for each radius $r$, plus the nine other placements. This gives 246 at radius 128, agreeing with the earlier finite calculation. The script `counts.py` checks disjointness and all four residue classes. The corresponding highway fraction is $1-E(R)/((2R+1)^2-11)$.

### First contact for entire families

We checked more than the anchor labels. For every member of every family, `contact.py` independently establishes the first-read lap, the heading at that read and the ordering of all visits to the site by the unmodified spiral. It uses our turn-word description and no motion routines from Boersma. The start of his lap $k$ for $k\ge100$ has the turn-word event key $(k-1,1,1,0,28)$, in the order (double lap, row, fixed-word flag, copy, letter). This follows by applying the same first-read test to $(410,408)+j(4,4)$ for $j\ge0$.

The family steps are multiples of four, so each point has fixed residues modulo four. At each matching template, the possible event key and all feasibility tests are affine in the two free indices. One coordinate stays outside the prefix. For a nonnegative comparison, we check that the constant gives the required sign and the two slopes each preserve it. For an equality we require all coefficients to vanish or the nonzero constant and both slopes to keep the same weak direction. For lexicographic order each leading tie must stay tied, and the first strict difference must stay strict. Hence testing these conditions separately on the two generators proves them on the whole quadrant. The script uses a stricter equality test than the original one-variable `joins.py`.

For a member with allowed indices $i,j$, its first event has double lap increased by $(i+j)w/4$, with the same row, word and letter, and an affine copy index. The boundary event has a fixed word, hence no varying copy number. The same shift therefore applies to Boersma’s lap label. The exact time is $6076+256n^2+2584n$ plus the lengths of earlier rows in double lap $n$, earlier copies in that row and the letter offset. This independently reproduced first-read times for 62,296 family tests and all 46,413 progression starts, including the 20 starts outside the distant list. These test sets overlap.

### Independent finite dynamics

Before the start of lap 201 the baseline first reads 2,683,030 initially white sites. These include 1,617 points of the eight rays and the seven other read exceptions. We used `Audit.cpp` to check every other site, branching immediately before its first read. Up to that read both paths are identical. We shared prefix computation and restored every affected tile before taking a new branch. The ant alternates horizontal and vertical moves, so over 64 moves each coordinate changes by at most 32. This bounds the tiles and supplies a radius enclosing the board’s support. The runs in `near.csv` use 12 shards outside radius 640 and 12 at or inside it.

All **2,681,406** remaining cases passed the permanent highway test, with zero unresolved cases. The simulations used 451,275,487,232 post-contact moves. The longest run ended at 2,940,928 post-contact moves. We checked for a certificate every 1,024 moves, so this is an upper bound on the delay for this finite set.

**Permanent highway test.** Let $A,B$ be the boards just before and after a candidate 104-step block. The ant must finish with the same heading and displacement $d=(\pm2,\pm2)$. Let $T$ contain every read position of the block and all its translates by $md$ for integers $m\ge0$. Require $A(z)=B(z+d)$ on $T$. The checker recovers $A$ from $B$ by flipping each block read, counting repeats modulo two. It suffices to check each ray until it exits the bounding square, after which both sites are white. Identical reads and flips now occur one displacement ahead. Since $T+d\subseteq T$, the same test holds for the next pair of boards on the translated set, proving repetition forever. The program’s stopping limit cannot turn a failed test into a highway.

We separately targeted every progression start, each family anchor, one step in each permitted direction and the sum of both steps for every two-parameter family. Of 100,522 distinct sites, 16 were known return cases. We verified 97,390 highway certificates with `Audit.cpp` and 3,116 with `Large.cpp`. The latter uses a single board, undoes individual moves and checks every translated ray directly. We also ran both on the 73 residual placements, 53 of which were outside this targeted list. The separate outputs are in `residual-audit.txt` and `residual.csv`. They agreed on first read, certificate time and drift. Targeted points overlap the near region. The 46,413 starting placements split into 13,568 southwest, 13,356 northwest, 11,870 southeast and 7,619 northeast highways.

### Distant motion and consistency checks

For the unbounded post-contact part we replayed Boersma’s `far.cpp` on the supplied list. The verifier checks how to insert repeatable strips in a path, including the crossing order at the two boundaries, compatible shifts and colors, separation of the pieces and persistence of the final highway. Special cases use triangular sweeps and a second stage on the modified board. These growth arguments and their implementation remain a dependency. Direct walks at selected indices test their predictions and cannot establish the growth argument by themselves.

All 232 batches completed. The replay recovered **22,346 highway families and eight return families**, with no unresolved rows. The verifier reported 683 families with a zigzag and 18 verified in two stages. All 31,148 single-generator tests and 8,802 mixed tests matched the predicted drift and projection limits. Among the 46,413 progression starts, 46,393 belong to a distant family. Their drifts all agreed, and all 43,277 available lane comparisons agreed. The other 20 starts were checked directly among the 73 residual placements.

We retained the source under `boersma/`. For the replay we initialized the three vector fields in `Sol` to zero and used the compiler’s automatic initialization option. In the original optional prediction output, unused directions could contain uninitialized numbers. We reran the first 12 batches with initialization and compared all non-prediction lines against the initial runs. They were unchanged. We ignore unused directions, require every active displacement of the marked square to match the family basis and check the predicted highway shifts as follows.

For drift $(u,v)$, project the 104 positions onto $p(x,y)=(xv-yu)/2$. This is unchanged by highway drift. If a family step translates the highway by $s$, the minimum and maximum projections must both increase by $p(s)$. We compared those limits and drift against direct walks for each allowed generator and each mixed example. At progression starts we checked drift whenever mapped, plus the two projected limits wherever recorded. These tests measure the highway’s direction and transverse position. They do not compare the full time phase.

`Overlap.cpp` checks all pairs of families in the same sector. In each coordinate the intersection is empty, a singleton, or a progression obtained from the two congruences and lower bounds. In a nonempty intersection, classifications must agree. The predicted drift is constant and projected limits are affine, so equality at the first point and one step in each free direction proves equality everywhere in the intersection.

The check found **126,344 intersecting pairs**, involving 8,753 families. Sixteen pairs share a ray and 126,328 share an infinite two-dimensional grid. None intersected in just one point. All agreed on the classification and, for highways, on the drift and projected limits.

### Reproducing the checks

Unpack the companion ZIP and enter `Crosscheck`. Use Python 3.9 or later with assertions enabled and a modern C++17 compiler supporting `-march=native` and `-ftrivial-auto-var-init=zero`. The replay uses temporary directories, needs no network, and defaults to two workers. Set `CXX` and `JOBS` to change the compiler and worker count.

| Command | Scope |
|---|---|
| `python3 -B replay.py records` | Check digests, assignments, negative controls, stored counts and prediction comparisons. No ant simulations. |
| `python3 -B replay.py geometry` | Recompute symbolic first contact, baseline exceptions, infinite coverage, mappings and 73 residual walks. |
| `python3 -B replay.py examples` | Recompute all targeted placements. |
| `python3 -B replay.py near` | Recompute the entire finite region. |
| `python3 -B replay.py far` | Rebuild and replay the distant verifier and compare all intersections. |
| `python3 -B replay.py all` | Run every stage. Allow substantial CPU time. |

The stored records are for comparison. Full verification requires rerunning the computations and checking the mathematical arguments. `walks.txt` stores space-separated $x,y$, first read (time zero at the origin), elapsed moves from first contact through the certificate, drift components and projection bounds. `large.csv` and `residual.csv` omit the bounds. `families-replayed.txt` gives F for highway or B for return, the original seven fields in order, then for F the two highway translations, axial first. Inactive translations are normalized to zero. `near.csv` records each shard’s number of highway witnesses, misses, total post-contact moves and longest such run.

The linked revisions above supply the original inputs. The background notes under `baseline/` retain historical references to the wider project. All inputs for the commands above are included. Boersma’s `twelve` directory supplies `families.txt` and the two C++ sources under `boersma/`. Our `Ant-97` inventory supplies `tails-after-97.csv` and earlier baseline work. MIT notices are included. The accompanying report and comparison code were prepared for Payden Miller’s research project.
