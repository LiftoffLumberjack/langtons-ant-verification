# Four ants, one last reunion

## A classification of simultaneous and pairwise reunions for single-square starts

**Payden Miller, independent researcher · 30 December 2026**  
Miller initiated and directed the project. OpenAI Codex worked out the argument, wrote and ran the programs, and prepared the report. This is a computer-assisted proof with a Lean-checked graph calculation. Section 7 describes the verification boundary.

Put four ants on four separate boards. Each board starts white except for one black square. Choose the black squares at

$$
A=(4,8),\qquad B=(9,-7),\qquad C=(16,-2),\qquad D=(17,-11).
$$

All four follow the same path through move 524. They split on move 525. At move 590 they all stand at $(5,1)$ facing south. **That is the last time all four agree. Yet every one of the six pairs keeps meeting forever.** No two of the four eventual paths can be made identical by any fixed shift of the clock.

This set is unique among all unordered groups of four with those pairwise properties. There is no group of five. The distinction between meeting in pairs and meeting all together is already visible with three ants.

## 1. Statement and conventions

Every ant starts at $(0,0)$ facing north. East increases $x$, north increases $y$. Turn right on white and left on black, flip the cell, then step forward. The boards evolve independently. The pose $a_z(t)$ is the cell and incoming heading after $t$ completed moves for the board whose initially black cell is $z$.

We consider finite unordered sets of distinct seeds $z\in\mathbb Z^2$. There is a common clock and coordinate system. A meeting requires equal poses at the same time. Count consecutive matching times separately.

- **Recurrent pair.** The pair meets at infinitely many times.
- **Pairwise recurrence.** Every pair in the group is recurrent. Different pairs may meet at different times.
- **Joint recurrence.** All members meet simultaneously at infinitely many times.
- **Common route.** Some fixed integer $L$ gives $a_z(t+L)=a_{z'}(t)$ for all sufficiently large $t$. There is no spatial shift. Two routes are **nonmerging** if no such $L$ exists.
- **Same tail.** The two poses agree for all sufficiently large $t$ with $L=0$. These starts are eventually synchronized. The full boards need not become identical.

For a group $S$ of at least two starts let

$$
F(S)=\lim_{n\to\infty}\sum_{t=n}^{n+103}
   [\,a_z(t)=a_{z'}(t)\ \text{for every }z,z'\in S\,].
$$

The sliding count eventually stabilizes. The proof below explains why. A single isolated meeting, even one at a very large time, does not make the group recurrent.

### Theorem 1 · All routes different

For groups in which **every pair is nonmerging**, the following numbers count unordered sets of actual starting squares anywhere in the plane.

| Group size | All pairs recurrent | $F=0$ among them | $F=1$ | $F=2$ | $F\ge3$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 55 | 46 | 7 | 2 | 0 |
| 4 | 1 | 1 | 0 | 0 | 0 |
| 5 or more | 0 | 0 | 0 | 0 | 0 |

For three or more mutually nonmerging starts, any group that fails the pairwise test has $F=0$. The 55 triples together use 83 different start cells. They fit in $[-27,27]^2$. The nine triples with joint recurrence fit in $[-23,23]^2$. Both radii are sharp. All of the participating black cells are actually read.

There are no further cases at infinity. In particular, **a group of three or more with distinct routes can never have three simultaneous agreements per late 104-step block**. For two starts the previous classification allows up to 17 on separate routes.

### All nine recurrent triples

In each row $T$ is the latest of the three highway onsets. The last column lists the complete set of joint times in $[T,T+103]$. Add $104k$ to any listed time, for any integer $k\ge0$, to obtain all later joint times.

| First seed | Second seed | Third seed | $T$ | Joint times |
|:---|:---|:---|---:|:---|
| $(2,1)$ | $(1,4)$ | $(-3,3)$ | 1,035 | 1,095 |
| $(2,-4)$ | $(6,7)$ | $(10,11)$ | 2,057 | 2,082 |
| $(0,10)$ | $(7,12)$ | $(-12,11)$ | 7,241 | 7,340 |
| $(-12,6)$ | $(1,1)$ | $(-8,1)$ | 9,767 | 9,792 |
| $(-7,18)$ | $(1,1)$ | $(-8,1)$ | 9,767 | **9,802 and 9,803** |
| $(1,12)$ | $(13,-6)$ | $(23,-11)$ | 5,880 | 5,955 |
| $(4,8)$ | $(9,-7)$ | $(17,-11)$ | 8,345 | 8,380 |
| $(16,-2)$ | $(9,-7)$ | $(17,-11)$ | 8,345 | 8,413 |
| $(19,1)$ | $(13,-6)$ | $(23,-11)$ | 5,880 | **5,971 and 5,972** |

Both double meetings consist of consecutive poses. In `triples.csv` the other 46 triples are listed as well, with all three pairwise residue sets. `history.csv` gives the first disagreement and every intervening joint time before the last onset for all 55 triples and the quartet. This also determines each of their complete joint histories, starting at move zero.

## 2. The quartet in detail

The last of the four highways begins at $T=8345$. All four shift $(2,-2)$ every 104 moves. These are the equal-pose times in the first common window. Each entry repeats with an added $104k$.

| Pair | Count | Moves 8,345 through 8,448 |
|:---|---:|:---|
| A and B | 1 | 8,380 |
| A and C | 1 | 8,402 |
| A and D | 1 | 8,380 |
| B and C | 2 | 8,395 and 8,413 |
| B and D | 17 | 8,362, 8,376–8,383 and 8,408–8,415 |
| C and D | 4 | 8,397–8,399 and 8,413 |

At move 8,380, A, B and D are at $(30,-22)$ facing north. At 8,413, B, C and D are at $(35,-22)$ facing west. A and B can meet only at the first of these residues, and A and C can meet only at 8,402. Those two requirements alone preclude a four-way meeting in the repeating part.

Direct replay from the original boards checks every time through the first complete common window. The ants agree at all times $0$ through $524$, and once more at $590$. There is another useful distinction here. At move 1,863 all four occupy $(10,1)$, but A faces west and the others east. That is the last shared position even if heading is ignored. No four-way position occurs in the common window either, so the translation shows that neither kind of encounter returns.

## 3. Why a finite calculation covers the plane

We use the [single-square pair classification, pinned at ccd3870](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/ccd38700c1cfc8d0965215c8cdf88df587f34a26/One-Black-Reunions). All 30 files of that proof are included unchanged in `One-Black-Reunions`. It builds on [Hao Ke’s one-black highway result](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/one_black/PROOF.md). The bundled argument certifies its own absolute positions, phases and times from the ant rule. Here are the facts needed for this application.

**Partition.** Follow the blank ant. Before move 12,057 it reads 1,816 different cells. Name them $P_0,\ldots,P_{1815}$ in first-read order. Thereafter the new cells are 22 disjoint rays $R_r[k]=z_r+k(-2,-2)$ for $k\ge0$. The complement $U$ is never read. A black cell there leaves the entire walk unchanged. The ordinary ray proof translates the post-contact reads, and the exceptional ray $R_{72}$ adds a reverse block at each new depth. The proof for all depths appears in `One-Black-Reunions/ray-proof.md`.

**Signatures.** Each walk has an onset $A$ and a five-integer signature $s=(u,v,p,B,G)$. For each of the four diagonal displacements $w=(u,v)$ the certificate gives one primitive cyclic word $W$ of 104 incoming headings. If $V_i$ is the displacement from canonical phase zero to phase $i$, then, for $t\ge A$,

$$
t-G=104q+i,\quad 0\le i<104,\qquad
a_z(t)=\big((p,B)+qw+V_i,\ W_i\big).
$$

The first four entries identify a route and all five identify a synchronized tail. Here $p$ is the normalized horizontal coordinate, 0 or 1. The anchor $(p,B)$ is the phase-zero position at the formal time $G$ on the extended highway. Indeed, a fixed time shift aligning two tails must match their drift and their primitive word phase. The anchor positions then differ by a multiple of $w$. Since $p\in\{0,1\}$ and $|u|=2$, that multiple is zero. The necessary clock shift is the difference of the two $G$ values. Conversely these equalities suffice by the formula.

**Time residues.** For two different drifts, each time residue has at most one equal pose after both onsets. The relative position changes by a fixed nonzero vector per period. Thus even one such pair forces eventual joint count zero. Otherwise a common displacement is added to every position per period, making every equality periodic from the latest onset. This proves the claimed stabilization. For equal drift put

$$
M_{ij}=\{\,t\bmod 104:\ a_i(t)=a_j(t)\text{ in the common periodic part}\,\}.
$$

The signature formula can be evaluated at the formal times $0,\ldots,103$ by Euclidean division, including negative quotients. Adding a common large multiple of 104 takes all samples into the genuine highway tails without changing equality. For a group with a common drift, fix any member $a$. Its joint residues are exactly

$$
M(S)=\bigcap_{b\in S\setminus\{a\}} M_{ab}.
$$

Equality with the same member is transitive. This proves both directions and gives $F(S)=|M(S)|$.

**Pair completeness.** The bundled pair proof enumerates every positive equal-time pair in `positive.csv`. For one drift the finite comparison of 104 phases bounds the anchor-height difference by 9 and the clock difference by 446. Both differences are affine on ray indices. These bounds reduce all comparisons to single pairs, products with free choices, and linked progressions in which both indices increase by the same nonnegative integer. The underlying proof justifies the bounds and index cutoffs. The new argument uses those complete rules and does not assume a largest possible seed distance.

## 4. Proof of Theorem 1

Form a graph on actual starting cells. Connect two cells exactly when their routes are different and the pair recurs. A group in the theorem is pairwise recurrent precisely when its vertices form a clique, meaning all possible edges are present.

**Project each ray to one vertex.** Retain each prefix cell as a separate vertex and replace each whole ray and the unread set by their labels. Insert an edge whenever at least one original edge has those two labels. This deliberately allows different edges to use incompatible ray indices. A proof must address this possible overcount.

The pair table has 877 individual, 10 product and 4 linked-progression rules for different routes. No rule has equal endpoint labels. Hence every actual clique projects injectively. After duplicate edges are removed the projected graph has 849 nonisolated vertices and 885 edges, including 864 between prefix cells.

**No projected triangle uses a collapsed vertex.** Only 11 collapsed labels even have edges. The following table gives their entire neighborhoods. The prefixes are numbered from zero. Each displayed neighbor set is independent, meaning no two of its members are joined. This last assertion is checked directly against the edge set.

| Label | Neighbors |
|:---|:---|
| $U$ | $P_{369},P_{857}$ |
| $R_{13}$ | $P_{1348}$ |
| $R_{14}$ | $P_{857},P_{1348}$ |
| $R_{27}$ | $P_{857}$ |
| $R_{75}$ | $P_{259},P_{579},P_{697}$ |
| $R_{89}$ | $P_{857}$ |
| $R_{46}$ and $R_{57}$, each | $R_{47}$ |
| $R_{47}$ | $R_{46},R_{57},P_{1785},P_{1803},P_{1807}$ |
| $R_{55}$ | $R_{62},P_{1722},P_{1744},P_{1766},P_{1788},P_{1810}$ |
| $R_{62}$ | $R_{55}$ |

Any vertex in a clique of at least three belongs to a triangle. Consequently every such clique lies entirely among prefix cells, where each label represents exactly one start. **The projection is therefore exact in both directions for every group size at least three.** This is the step that excludes all further groups arbitrarily far down the rays.

**Enumerate once.** Remove a vertex of minimum remaining degree repeatedly, assigning ranks in order of removal. Write $N^+(a)$ for the neighbors of $a$ with larger ranks. Every row has at most three entries. For each $a$, take $b<c$ in $N^+(a)$ and keep the triple exactly if $c\in N^+(b)$. To extend, take $d>c$ in the intersection of the three forward neighborhoods. Each clique has one increasing order, proving completeness without multiplicity. The 55 triangles and the one quartet result. Its ranks are 802, 803, 804 and 805 in the order A, C, B, D. Five vertices would give two different quartets. Also, a clique's least rank would need at least four forward neighbors.

Finally intersect the phase sets on the edges incident to the least rank. The resulting sizes are 46 zeros, seven ones and two twos for triangles. The quartet intersection is empty. Every edge and both consecutive late windows of each group were checked again by direct ant replay. This proves Theorem 1.


## 5. Allowing shared routes

The size bound depends on what counts as different. Two walks can traverse the same route at different clock phases. Two seeds can even produce permanently synchronized walks. We give the remaining cases to make the classification applicable to arbitrary finite groups.

Replace each group of permanently synchronized members by one representative. Call the set of distinct five-integer signatures the **support**. Distinct supports are counted once, regardless of the number of seeds realizing each signature. Pairwise recurrence and $F$ are unchanged by this reduction. Two copies with the same signature agree at every sufficiently late time, and their late matches with any third member coincide.

### Theorem 2 · Distinct tails with arbitrary routes

The largest pairwise-recurrent support has **11** members. The largest jointly recurrent support has **6**. The table counts unordered sets of different signatures. The last column gives the full spectrum among the pairwise-recurrent supports of that size.

| Tails | Pairwise recurrent | Jointly recurrent | Possible $F$ |
|---:|---:|---:|:---|
| 3 | 13,943 | 3,134 | 0–5 |
| 4 | 43,874 | 1,061 | 0–2 |
| 5 | 82,668 | 180 | 0, 1 |
| 6 | 92,130 | 11 | 0, 1 |
| 7 | 61,864 | 0 | 0 |
| 8 | 25,523 | 0 | 0 |
| 9 | 6,454 | 0 | 0 |
| 10 | 936 | 0 | 0 |
| 11 | 61 | 0 | 0 |
| 12 or more | 0 | 0 | None |

There are 327,453 pairwise-recurrent supports with at least three tails. Two tails are handled by the pair rules, and a single tail gives $F=104$. For all sizes, failure of pairwise recurrence forces $F=0$.

**Six together.** Choose $(12,-8),(20,-14),(22,-5),(25,-12),(24,-2),(13,-2)$. They form six different tails on two routes. All six meet at move 9,931 and every 104 moves thereafter. There is exactly one all-six match per repeating period.

**Eleven in pairs.** Choose $(20,-19),(19,-13),(24,-2),(22,-16),(22,-2),(-13,-1),(13,-13),(2,-10),(19,15),(18,15),(-10,7)$. All 55 pairs have recurring matches. The eleven tails fall on two routes and never meet as a whole in the repeating part.

### Proof of Theorem 2

Let $S_0$ consist of the 1,490 different signatures realized by the 1,816 prefix seeds. Join two different signatures if their equal-time match count is positive. We first prove that **every triangle of different signatures lies in $S_0$**.

The ten constant classes, including $U$, all have prefix representatives. Among rays whose signatures vary with depth, the only signature also belonging to a prefix is $R_{46}[0]=P_{1807}$, where equality in this paragraph means equality of signatures. The only repeated signatures between moving rays are $R_{46}[k+1]=R_{57}[k]$ for $k\ge0$. These statements follow by taking the $F=104$ rows of the pair table. They identify all possible duplicates before we count any supports.

Use $E_i$ for the signature of $R_{46}[i]$, $J_i$ for $R_{47}[i]$, $K_i$ for $R_{55}[i]$ and $L_i$ for $R_{62}[i]$. Thus $E_0$ is in $S_0$ and $E_i$ for $i\ge1$ also represents $R_{57}[i-1]$. Reading all seven linked-progression rules and removing duplicates, the only edges wholly outside $S_0$ are

$$
\{E_i,J_i\},\ \{E_i,J_{i+1}\}\quad(i\ge1),\qquad
\{K_{i+6},L_i\},\ \{K_{i+7},L_i\}\quad(i\ge0).
$$

These edges form a bipartite graph. There is no triangle entirely outside. Exactly eight outside signatures have a neighbor inside, namely $J_0,J_1,K_1,\ldots,K_6$. They lie on the same side of this bipartition. Two outside neighbors of an inside vertex therefore cannot form an edge. The 13 crossing edges are given in `boundary.csv`. For each outside signature, no two of its inside neighbors are adjacent. That excludes the last way a triangle could cross the boundary.

Inside $S_0$ there are exactly 3,318 edges. We compute them twice, first by identifying equal signatures in the complete pair table, then by grouping the 1,490 signatures at each of 104 residues by drift, position and heading. The two edge lists and frequencies agree exactly. Distinct signatures of different drift have no edge, even if their early poses happen to agree.

In increasing lexicographic order of signatures, extend each partial clique by each higher common neighbor. After an extension intersect the current residue set with the new pair's residues relative to the first member. This enumerates each support once and calculates $F$ by the intersection identity. The counts give Theorem 2. The table `tails.csv` further separates the outcomes by number of distinct routes and gives an actual seed witness for every row.

As a counting check, at each residue divide the core signatures into buckets by drift and pose. A bucket of $m$ signatures contributes $\binom{m}{k}$ simultaneous $k$-sets. Summing over buckets and residues gives exactly the sum of $F$ over every listed $k$-support. The largest single bucket contains six signatures.

The number of three-route triples drops from 55 sets of actual starting cells in Theorem 1 to 53 supports because some different starts have the same tail. All nine recurring triples have just one realization each. The difference is entirely among the triples with no joint recurrence.

## 6. Any number of actual starting squares

If synchronized copies are allowed, no finite bound on the number of ants is possible. Even when every black square must be read, a constant-signature ray supplies arbitrarily many distinct starts that eventually all agree. There is nevertheless an exact decision and counting rule.

**Decision.** Locate each seed using the prefix, rays and unread complement. Compute the signatures. Equal first four entries flag a shared route. Equal full records flag synchronization. Look up every pair and intersect the equal-time residue sets as above. With different drifts the eventual answer is zero. The calculator also solves the relative-displacement equations for any isolated joint times after all onsets.

**Counting.** For a support with $k$ signatures, let $m_i$ denote the total number of starting cells with signature $i$. To obtain actual seed sets of size $n$, select a nonempty subset from each of these disjoint classes. If all classes are finite, the number is

$$
[x^n]\prod_{i=1}^k\big((1+x)^{m_i}-1\big).
$$

If any class is infinite, the count is countably infinite for every $n\ge k$ and zero below $k$. Each seed set determines its support uniquely, so these counts add without duplication.

The complete input to this formula is small enough to tabulate.

1. `core.csv` gives the 1,490 core signatures with their members and capacities. The ten constant classes are infinite. The others have their prefix multiplicity, augmented by one for $E_0$.
2. Outside the core, $E_i$ for $i\ge1$ has two members. All other classes are singletons. The four exterior edge families in Section 5 have respective frequencies $2,2,1,4$. The first has one route. Each of the other three has two. All four families have infinitely many edges. The first two allow two or three actual starts per edge. The last two allow exactly two.
3. `profiles.csv` groups core cliques of size at least two by tail count, route count, $F$ and sorted capacities. A capacity of 0 in this file marks infinity. `boundary.csv` handles crossing edges. No group spanning the boundary can have three or more different tails.
4. A group with one tail gives infinitely many possibilities at every size. The program `population.py` adds all contributions to count groups in which every pair recurs. Its rows are indexed by tail count, route count and $F$. Zero in the $F$ column means no joint recurrence despite recurring pairs. Groups failing pairwise recurrence always have $F=0$ and are excluded from that census.

### Corollary · The complete joint spectrum at any size

For $n\ge2$ distinct starts with no restriction on shared routes, the following table gives the **largest** population at which a specified joint frequency is attainable. Every size from two up to the indicated maximum occurs. The unrestricted $F=0$ case includes groups with different drifts.

| $F$ | Largest possible $n$ |
|:---|:---|
| 0, each of 1 through 9, 14 or 104 | Unbounded |
| 10 | 4 |
| 11 | 6 |
| 12 | 2 |
| 13 | 4 |
| 15 | 3 |
| 16 | 5 |
| 17 | 2 |
| 18 through 103 | Impossible |

For $F>0$ take the largest total capacity over supports with that $F$. The counting formula shows that every population between the support size and its capacity is possible. In this table each listed positive value already reaches its maximum with at most two signatures, as checked in `limits.csv`. This also excludes gaps in the attainable sizes. To realize zero at any size, start with two different drifts and add any further distinct seeds.

In particular, **three distinct single-square starts cannot have 17 joint matches per late period**, even if shared routes and synchronization are allowed. For three mutually nonmerging boards the much stronger bound is two.

## 7. Verification and files

Start from the unpacked `Ant-Multiple-Reunions` directory. Python 3.9 or later with the standard library is sufficient for the main computation. Leave assertions enabled.

~~~sh
python3 -B replay.py
python3 -B group.py 4 8 9 -7 16 -2 17 -11
python3 -B population.py 3
~~~

The first command checks the bundled pair manifest and replays the earlier proof from the update rule, including the infinite-ray certificate. It then checks the new computations and all exported data. `--tables-only` accepts the earlier tables as inputs and skips their replay. The second command classifies any finite list of distinct input pairs. The third counts the pairwise-recurrent sets at the requested population. The associated logs are included.

**Lean.** Run `python3 -B check_lean.py` with Lean 4.37.1. The generated `Lean/GraphData.lean` gives the forward adjacency lists and the phase residues between prefix cells. The replay checks that these are exactly the rows generated from the earlier calculation. The compressed ray edges have no fixed residue list. Lean proves they occur in no triangle before their phase data could matter.

`Lean/Meetings.lean` proves the specifications of the increasing triple and quartet enumerations. The Lean kernel verifies the 55 distinct triples, the exact list of nine with joint residues, the single quartet, the impossibility of five, and the absence of a common quartet residue. `lean.log` records the axiom checks. The formal results take the finite graph and phase data as inputs. The passage from ant dynamics to that graph, the early walk checks and the unrestricted population extension are computer-assisted mathematical arguments. The package does not claim an end-to-end Lean proof.

**Separate finite check.** Run `python3 -B audit_extended.py` with a C++17 compiler. A distinct array-based ant simulator rediscovers highway records for 2,256 touched starts through 40 blank highway periods. It supplies positions and headings for a common block beginning at move 106,258. A new graph search uses the Bron–Kerbosch maximal-clique algorithm and takes all subsets of size at least three. It finds 7,705 maximal groups in that size range and reproduces the 327,453 support totals, the frequency breakdown, the 55 individual triples with their joint residues and the quartet. The infinite-domain argument still comes from the projection and boundary proofs above. This check was run within the project and is separate from external review.

**Explorer.** Open `Ant-Multiple-Reunions.html` offline. It includes the quartet, all 55 triples and three examples with shared routes. It can be rebuilt with `python3 -B make_explorer.py` and tested with `node test_explorer.js`. The explorer plays no role in the proof.

