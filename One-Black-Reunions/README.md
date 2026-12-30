# When two Langton’s ants meet again

## A complete classification for one initially black square on each board

**Payden Miller, independent researcher** · 30 December 2026  
Miller initiated and directed the project. OpenAI Codex developed the arguments, wrote and ran the software, and prepared this report. This is a computer-assisted proof. The final section explains exactly what the checks cover.

Put two identical ants at the origin on separate boards. Give each board one black square, in a different place. Once both ants have settled into their repeating paths, how often can they be on the same square, facing the same way, at the same time?

**There is a gap between 17 and 104.** Every count from 0 through 17 is possible in a sufficiently late block of 104 moves. An eighteenth match forces agreement at every step of the eventual path. Exactly seven unordered pairs of starting squares attain 17. None of those seven pairs can be made to share a future path by adjusting the clocks.

For example, put the black squares at $(3,1)$ and $(2,4)$. In the 104 observations from time 617 through 720 they agree at time 629, at all eight times 643 through 650, and at all eight times 675 through 682. Add any nonnegative multiple of 104 to these times. The matches repeat forever, farther northeast each time.

### What is being counted

The ant starts at $(0,0)$ facing north. East increases $x$, north increases $y$. It turns right on white, left on black, flips the square and moves forward. A pose $a_z(t)$ records the **position and incoming heading** after $t$ completed moves, before the next turn. The sole initial black square is $z\in\mathbb Z^2$. The two ants evolve independently.

For distinct $z,z'$ define

$$
F(z,z')=\lim_{n\to\infty}\sum_{t=n}^{n+103}[a_z(t)=a_{z'}(t)].
$$

The integer sequence in this limit is eventually constant. Consecutive agreements count separately. We keep one absolute clock and one coordinate system. Early encounters during the transient do not affect $F$.

- **Common path** or **merger** means there is a fixed integer $L$ such that $a_z(t+L)=a_{z'}(t)$ for all sufficiently large $t$. No spatial translation is allowed.
- **Synchronization** means $L=0$ works. Board colors need not agree everywhere.
- **Separate paths** means no such $L$ exists. A pair on separate paths may agree at infinitely many individual times.

## 1. The classification

The entries count **unordered pairs of distinct black-square locations** across the entire integer plane. An infinity sign means countably infinitely many. A zero means impossible.

| Matches per 104 | Separate paths | Common path |
|---:|---:|---:|
| 0, 1, 2, 3 or 4, each | ∞ | ∞ |
| 5 | 53 | ∞ |
| 6 | 25 | ∞ |
| 7 | 12 | ∞ |
| 8 | 14 | ∞ |
| 9 | 7 | ∞ |
| 10 | 7 | 0 |
| 11 | 12 | 0 |
| 12 | 4 | 0 |
| 13 | 5 | 0 |
| 14 | 1 | ∞ |
| 15 | 5 | 0 |
| 16 | 7 | 0 |
| 17 | 7 | 0 |
| 18 through 103, each | 0 | 0 |
| 104 | 0 | ∞ |

The 159 separate-path pairs with at least five matches all fit in $[-37,37]^2$, and 37 is sharp. The unique separate-path pair at 14 is $(2,1)$ with $(1,4)$. The seven at 17 are listed below. The direction is the common displacement direction of their two different highways.

| First square | Second square | Direction |
|---:|---:|:---|
| $(-25,-3)$ | $(6,-7)$ | Northwest |
| $(-10,9)$ | $(-5,17)$ | Southwest |
| $(-6,1)$ | $(11,4)$ | Southeast |
| $(-1,4)$ | $(4,10)$ | Southeast |
| $(2,4)$ | $(3,1)$ | Northeast |
| $(9,-7)$ | $(17,-11)$ | Southeast |
| $(13,-2)$ | $(27,-16)$ | Southwest |

The spectrum is unchanged if both black squares must actually be read. All 19 possible values are already realized among the first 1,376 distinct cells read by the blank ant. The count of separate-path pairs at **three** matches changes to exactly 90 under this restriction. Its only infinite family uses one unread square. The other entries remain as displayed.

### A decision rule for any pair

The files `seeds.csv` and `words.csv` define the five-integer record for any square. Sections 2–4 prove the rules. The command `python3 -B classify.py 3 1 2 4` evaluates one pair, including its match times. The offline explorer uses exact integers to show the eventual count and the recurring poses.

The table `positive.csv` lists the entire positive relation in 37,868 disjoint rows. Each row specifies `kind, left, i, right, j, F, same_path, lag`. The row represents unordered pairs, with lag oriented by the displayed order. Use each possible pair of distinct locations only once.

| Kind | Meaning | Separate rows | Common rows |
|:---|:---|---:|---:|
| `point` | Use exactly the two indicated indices | 877 | 35,774 |
| `product` | Freely choose a member on each side, keeping a prefix cell fixed | 10 | 1,200 |
| `diagonal` | Add the same arbitrary integer $k\ge0$ to the two indices | 4 | 3 |

Every pair absent from the table has $F=0$. The common-path test below applies even at zero. Thus the classification includes infinitely many pairs that eventually follow the same route but have no late simultaneous matches. The 159 high-count separate-path pairs appear as ordinary coordinates in `rare.csv`. The separate row counts for every frequency appear in `census.csv`.

## 2. From a starting square to a highway

Hao Ke's [one-black proof](https://github.com/kehao95/langtons-ant-core/blob/b3429c25c33519c14f58f0a7171a857092bbd4cc/one_black/PROOF.md) already establishes eventual standard highway motion and describes 21 ordinary channels and an exceptional reverse block. We use that structure to study **pairs**. For reproducibility we give our own move-by-move certificates and proof of the infinite extensions for a common cutoff. No external code, precomputed theorem or network access is required for the Python replay.

Write $D=(-2,-2)$, and let $T=9977+20\cdot104=12057$. A black cell that the blank ant has yet to read cannot have affected any turn. Partition the plane by its first read on the blank trajectory.

1. $P_0,\ldots,P_{1815}$ are the 1,816 distinct cells read before $T$, numbered in order of first contact.
2. The period starting at $T$ adds 22 cells $z_r$. The label `Rr` uses the offset $r$ of the first read in that period. For $k\ge0$, $R_r[k]=z_r+kD$ is first read at $T+r+104k$.
3. $U$ is the complement. It is infinite, since the prefix is finite and the rays have bounded $x$. Every seed there gives the blank ant's exact trajectory.

The appendix proves this disjoint partition and certifies all unbounded walks. For each individual prefix cell we replay the ant from time zero and check agreement of board colors on all translated future read sets. The test is finite because both boards being compared have finite black support. We also check that the pose one step earlier fails the required translation identity. This certifies the first onset $A$ of the terminal 104-step translation.

In `seeds.csv`, `x,y` give a prefix location or a ray head. `contact` is the first read, with $-1$ for $U$. The pose at $A$ is `X,Y,H`. The displacement per 104 moves is $(u,v)$, with $u,v\in\{-2,2\}$. The columns `dA,dX,dY` give the increments per unit of $k$ on a ray. Ordinary rays have increments $(104,-2,-2)$. On ray $R_{72}$ the increments are $(208,0,0)$, since an additional reverse block cancels the displacement. Its seed is $(-57-2k,-38-2k)$, and its highway begins at time $73229+208k$, at $(-15,26)$ facing east.

## 3. Five integers determine the entire tail

For each drift, rotate the 104 incoming headings to the lexicographically smallest rotation under $E<N<S<W$. The replay verifies that all records with a given drift have the same rotated word $W$, and that its 104 rotations are distinct. Let $(x,y)$ be the position at the rotated starting phase, at time $A+i_0$. Define

$$
p=x\bmod 2,\quad q_0=(x-p)/u,\quad B=y-vq_0,\quad G=A+i_0-104q_0 .
$$

The record is $s=(u,v,p,B,G)$. The anchor $(p,B)$ at clock $G$ is a formal extension of the highway. It need not be visited at that time during the actual transient. The ray increments are $\Delta B=\Delta Y-v(\Delta X/u)$ and $\Delta G=\Delta A-104(\Delta X/u)$.

Let $V_i$ denote the displacement in the canonical word from phase 0 to phase $i$, with $V_0=(0,0)$ and steps in headings $W_1,\ldots,W_i$. For every $t\ge A$, use Euclidean division $t-G=104q+i$ with $0\le i<104$. Then

$$
a_z(t)=\big((p,B)+q(u,v)+V_i,\ W_i\big).
$$

**Path and clock test.** If two tails coincide after a time shift, comparing times 104 apart gives equal drifts. Their common primitive heading word then forces the phases to agree. At phase zero the anchors must differ by an integer multiple of the drift. Both horizontal coordinates lie in $\{0,1\}$ and $|u|=2$, so this multiple vanishes. Conversely, equal first four entries give a common path with unique lag $L=G_1-G_2$. Equality of all five entries is exactly synchronization.

**Different drifts.** In each residue class modulo 104 the relative position changes by a fixed nonzero vector per period. At most one time there can agree after both onsets. Thus $F=0$. The calculator solves these linear equations and reports any isolated agreements in that part of the two runs.

**Equal drifts.** The match indicator is periodic from the later onset because both poses translate by the same vector. Hence any 104 consecutive observations from then on give the same total. Set

$$
\alpha=p_2-p_1,\qquad b=B_2-B_1,\qquad g=G_2-G_1 .
$$

For each pair of phases $i,j$ with $W_i=W_j$ and each $\alpha\in\{-1,0,1\}$, form

$$
m=\frac{V_i^x-V_j^x-\alpha}{u}.
$$

Skip nonintegers. Otherwise increment the multiplicity of the triple

$$
(\alpha,b,g)=\big(\alpha,\ V_i^y-V_j^y-mv,\ i-j-104m\big).
$$

Indeed $m=q_2-q_1$ follows from the horizontal equation. The vertical and clock equations are then exactly those displayed. Conversely the equations produce a match at each sufficiently late occurrence of phase $i$. For fixed $i,g$, phase $j$ is unique modulo 104, so a time is never counted twice.

The loop has at most $3\cdot104^2$ trials per drift and covers **all integer offsets**. For each drift it gives 1,169 different triples of positive multiplicity. The origin has count 104. The other multiplicities are exactly $1,\ldots,17$. Every positive entry satisfies

$$
|b|\le9,\qquad |g|\le446 .
$$

This proves the gap. The distinct-seed results require the additional step of deciding which triples occur and how often.

For $(3,1)$ and $(2,4)$, the records are $(2,2,1,-4,293)$ and $(2,2,0,-3,303)$. Their triple $(-1,1,10)$ has multiplicity 17. Different horizontal anchors exclude a merger at any lag.

## 4. Exhausting the unbounded pair domain

The following are all the rates $(\Delta B,\Delta G)$ in the replay. A number in the third column denotes the ray with that contact offset.

| Drift | Rate | Members |
|:---|:---|:---|
| $(-2,-2)$ | $(0,0)$ | $U$ and 13, 14, 27, 28, 60, 61, 70, 75, 89 |
| $(2,-2)$ | $(-4,208)$ | 15, 45, 46, 47, 57 |
| $(-2,2)$ | $(-4,0)$ | 29, 32, 38, 55, 56, 62, 71 |
| $(-2,2)$ | $(0,208)$ | 72 |

Call the first row the ten constant sets and the other thirteen rays moving. These names refer to the five-integer record as the seed location varies. The prefix has $\min B=-96$ and $\max G=106117$.

- **Two prefix cells.** Group by drift and sort by $G$. Once the gap exceeds 446, skip all later records in that group. Reject a height gap over 9. Look up every remaining triple.
- **A constant set.** Compare once with every prefix cell of its drift and once with every constant set, including itself. The entire product has that value. Moving rays have different drift.
- **A moving ray and a prefix cell.** For all twelve decreasing heights, $B(0)\le-52$ and $B(k)\le-108$ for $k\ge14$. This misses every prefix height by more than 9. For $R_{72}$, $G(k)=72411+208k$ exceeds $106117+446$ from $k=165$ on. Thus only the indices below these respective cutoffs require testing.
- **Two moving rays.** For equal drift and unequal rates the only possibility involves $R_{72}$, whose $B=13$ is separated from all the others by at least 65. For equal rates only the index difference $j-i$ matters. Among the decreasing rays of one drift, each pair passes $4\cdot16-|B_1(0)-B_2(0)|>9$. Hence $|j-i|\le15$ is necessary. For $R_{72}$ with itself, $208\cdot3>446$ leaves only differences 1 and 2. Keep $j>i$ on a single ray. For different rays, each signed difference has a unique representative with the smaller index zero. All other solutions follow by increasing both indices equally.

Here are **all seven** positive families from two moving rays. In every row $k\ge0$ is arbitrary.

| Left | Right | $F$ | Lag if on a common path |
|:---|:---|---:|:---|
| $R_{46}[k]$ | $R_{47}[k]$ | 2 | $-44$ |
| $R_{46}[k]$ | $R_{47}[k+1]$ | 2 | Separate |
| $R_{46}[k+1]$ | $R_{57}[k]$ | 104 | 0 |
| $R_{47}[k+1]$ | $R_{57}[k]$ | 2 | 44 |
| $R_{47}[k+2]$ | $R_{57}[k]$ | 2 | Separate |
| $R_{55}[k+6]$ | $R_{62}[k]$ | 1 | Separate |
| $R_{55}[k+7]$ | $R_{62}[k]$ | 4 | Separate |

These cases are disjoint by the partition of starting cells and exhaust every unordered pair. Each product or diagonal row represents infinitely many pairs. There are also zero-frequency products with a touched ray and a prefix seed for both path relations. Counting the individual rows for all remaining values gives the theorem in Section 1. The bounds above justify every truncation.

## 5. Exactly which starts synchronize?

Equality of the five-integer record is an equivalence relation. There are exactly **ten infinite equivalence classes**. Each consists of one constant set and the prefix cells with its record. The ten records are distinct.

| Constant set | $U$ | $R_{13}$ | $R_{14}$ | $R_{27}$ | $R_{28}$ | $R_{60}$ | $R_{61}$ | $R_{70}$ | $R_{75}$ | $R_{89}$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Extra prefix cells | 9 | 35 | 17 | 16 | 5 | 10 | 5 | 14 | 11 | 22 |

The only moving-ray synchronization with a prefix seed is $R_{46}[0]$ with `P1807`. Together with the synchronized diagonal in Section 4, this gives an especially simple infinite list of **two-member classes**. For every $k\ge0$ take

$$
(-58-2k,-35-2k)\quad\text{and}\quad(-57-2k,-33-2k).
$$

Their permanent agreement starts **exactly** at $12675+104k$ at $(-52-2k,-37-2k)$ facing west. The second ant enters its highway 100 moves earlier. If the poses agreed permanently any earlier, the first ant would already satisfy its translation identity one move before its certified first onset, a contradiction.

All other moving-ray members are singletons. Grouping the remaining prefix cells by record gives the complete size distribution.

| Number of seeds in a class | Number of classes |
|:---|:---|
| 1 or 2, each | Infinitely many |
| 3 | 11 |
| 4 | 6 |
| 5 | 4 |
| 7, 8 or 12, each | 2 |
| 21 or 22, each | 1 |
| Infinite | 10 |
| Any other size | 0 |

Permanent agreement can start well before either highway. The seeds $(1,-5)$ and $(3,-6)$ are read at times 3,094 and 249 respectively. At time 3,152 the poses differ. At 3,153 both are at $(3,-4)$ facing west. Direct replay verifies uninterrupted agreement from there through the common onset 5,332. Their identical record $(2,-2,1,24,3845)$ proves agreement forever after that.

## 6. Verification and limits

From the unpacked `One-Black-Reunions` directory, run the following commands with Python 3.9 or later, standard library only. Keep assertions enabled.

~~~sh
python3 -B replay.py
python3 -B classify.py 3 1 2 4
~~~

- `ray_certificate.py` verifies the finite conditions in the appendix. `records.py` replays the prefix starts, certifies each infinite tail, normalizes all positions and words, and checks every row of `seeds.csv` and `words.csv`. Onset times are witnesses whose validity is checked.
- `classify.py` constructs the finite multiplicity tables and exhausts the pair cases. It checks the three result tables against fresh output. Use `--generate` only to regenerate those output files.
- `extras.py` counts the synchronization classes and verifies the examples. A second calculation varies the clocks directly throughout the proven bounds and checks every multiplicity. It also compares the four words with the Lean inputs.
- `Ant-One-Black-Explorer.html` is a self-contained calculator. `python3 -B build_explorer.py` rebuilds it. If Node.js is available, `node test_explorer.js` checks the presets, controls, the 159 high-frequency pairs and very deep indices. The explorer is separate from the proof.
- `python3 -B audit.py` is an optional cross-check requiring a C++17 compiler. A separate array-based simulator finds its own highway onsets and headings. It checks the blank run and 2,256 touched seeds through the first 40 blank highway periods. Grouping simultaneous poses at a common late time and the next 103 times agrees with the classification on all 2,543,640 pairs, of which 59,383 have positive frequency. This finite check is corroboration. Section 4 proves completeness.
- `Lean` contains the optional formal component for the four highway words. The geometry, time semantics and divergence modules come from the earlier [family 124 reunion work](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/03256bdc138fcf2e4b3663bf14c387c0964fff99/Ant-Reunions). `Seventeen.lean` treats the sharp bound for arbitrary normalized anchors and clocks. `Tails.lean` combines these facts into a single eventual-gap theorem for any two traces with the certified highway forms. `lean.log` records the kernel axiom checks, with previously built dependencies identified. Run `python3 -B check_lean.py` with Lean 4.37.1 to compile the sources in isolation.

The whole-plane theorem combines the written induction, finite exact computations and highway geometry. The reduction from actual boards and the complete pair enumeration have not been formalized in Lean. This report concerns eventual equal-time poses for two single-black-square starts in a common frame. It makes no claim about the total number of early transient encounters or arbitrary multi-square boards.

The appendix is in `ray-proof.md` in the package and follows here in the standalone report.
