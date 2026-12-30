# A sharp 667-move merger in Langton’s ant

**Payden Miller · Independent researcher · 29 December 2026**

Payden Miller initiated this project. OpenAI Codex developed the argument, wrote the programs and ran the checks. This is a computer-assisted proof. Lean 4.37.1 verifies the mathematical implications specified in §7. Independent review of the new results is pending.

## Findings

Two infinite families outside the known delay formula join the paths inside it. After aligning the two highway onsets, **the ants first agree permanently in position and heading exactly 667 moves before onset**. One move earlier, they occupy the same square facing opposite directions. One turns left and the other right. They leave that square different colors, then trace exactly the same path forever. The shared path never visits that square again.

There are precisely **five additional exterior boards** in the stated congruence class that eventually join an interior path under any clock shift. One of those five joins across different starting rows. This is the only cross-row case with an interior partner. The proof allows arbitrary shifts of time and keeps the spatial coordinates fixed throughout.

## 1. Boards and clocks

At time zero put the ant at the origin facing north. East and north are positive. Turn right on white or left on black, flip the cell and move one unit. A **pose** comprises the cell and incoming heading immediately before a read. Time counts completed moves. Start with the eleven black cells

```text
(-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
(-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)
```

and one more black cell $q=(4L-1,-4(L+H)-24)$. All other cells start white. We work throughout with positive integers $L\equiv 2\pmod 4$ and odd $H$. Call $L+H$ the row parameter.

The **interior** consists of boards $(l,h)$ with $l\ge30$ and $h\ge29$. Every other board in this congruence class is **exterior**, written $(b,e)$. Write $P$ for the interior pose and $Q$ for the exterior pose. Permanent agreement with signed lag $\delta$ starting at interior time $U$ means $P(t)=Q(t-\delta)$ for every integer $t\ge U$, with both clocks nonnegative. Earlier isolated coincidences are allowed.

The **onset** is the earliest time from which the pose always repeats 104 moves later with one fixed diagonal translation $(\pm2,\pm2)$ and unchanged heading. For $n=L+H$, the first read of the added mark occurs at

$$
C(L,H)=256n^2+3064n+32L+8729.
$$

The interior onset is

$$
A=C(l,h)+3602l+3774h+149006.
$$

The two proof packages included in this archive establish these facts and the interior path stated in §3. Their proofs are rerunnable offline.

## 2. The 667-move theorem

Choose either row of the table, with integer $u\ge0$. Let $n=b+e$ and choose **any** interior partner $l=30+4a$, $a\ge0$, $h=n-l\ge29$. Set the exterior onset $B=C(b,e)+D$.

| Exterior board $(b,e)$ | Delay $D$ after first contact | Signed lag $\delta=A-B$ |
|---|---:|---:|
| $(34+4u,27)$ | $3208b+277000$ | $534b-140l-26096$ |
| $(58+4u,21)$ | $3736b+423228$ | $6b-140l-194968$ |

**Theorem 1.** For every integer $s\ge0$,

$$
P(A-667+s)=Q(B-667+s).
$$

The following poses locate the start exactly. The reverse index $r$ denotes the number of moves before the corresponding onset.

| $r$ | Interior at $A-r$ | Exterior at $B-r$ |
|---:|---|---|
| 669 | $(-12,-4n-30)$ | $(-14,-4n-30)$ |
| 668 | $(-13,-4n-30)$ west | $(-13,-4n-30)$ east |
| **667** | **$(-13,-4n-31)$ south** | **$(-13,-4n-31)$ south** |
| 0 | $(-11,-4n-38)$ west | $(-11,-4n-38)$ west |

There is only one possible lag. Permanent agreement in poses begins at $A-667$ and $B-667$. Agreement in positions alone begins at $A-668$ and $B-668$. These conclusions compare the actual walks, including the whole infinite future.

### Example from the earlier 92-move discrepancy

Take $(l,h)=(62,31)$ and $(b,e)=(66,27)$. The marks are $(247,-396)$ and $(263,-396)$. The interior delay expression evaluated outside its region misses the true exterior delay by 92 moves. That error measures something different from the 468-move clock difference of the two actual walks.

| Event | Interior clock | Exterior clock |
|---|---:|---:|
| First read of mark | 2,509,809 | 2,509,937 |
| Same square, opposite headings | 2,998,465 | 2,997,997 |
| Permanent agreement at $(-13,-403)$ facing south | **2,998,466** | **2,997,998** |
| Earliest highway onset | 2,999,133 | 2,998,665 |

## 3. Proof of Theorem 1

### The common interior path

Normalize a pose by adding $4n$ to its vertical coordinate and leaving its horizontal coordinate and heading unchanged. Write this operation as $N_n$. Equation (1) of `Ant-Merging-Paths/README.md`, verified by that package, gives a single list $W$ such that

$$
N_n P(A-r)=W(r)\qquad (r\le38l+1604).
$$

In particular this holds through $r=668$ since $38l+1604\ge2744$. The list is specified in `Ant-Merging-Paths/Trace.hpp`. Its anchor is $W(0)=(-11,-38,\mathrm{west})$. The earlier proof covers the interior by 1,421 direct cases and 109 families enlarged by certified strip insertions. Its assertion about the whole trace is essential here. Agreement of onset times or drift vectors alone would be insufficient.

### The finite exterior window

For each required representative, the new check compares the actual exterior pose with $W$ at **all 772 indices** $-104\le r\le667$. At index 668 it checks equality of the cell and the specific opposite headings. Hence the exact finite assertion is

$$
\begin{aligned}
N_nQ(B-r)&=W(r) &&(-104\le r\le667),\\
N_nQ(B-668)&=(-13,-30,\mathrm{east}),\\
W(668)&=(-13,-30,\mathrm{west}),\\
W(667)&=(-13,-31,\mathrm{south}).
\end{aligned}
$$

For $e=27$ we check $b=34,38,\ldots,70$ directly. For $e=21$ we check $b=58,62,\ldots,74$ directly. These 10 and 5 boards cover every case below the infinite progressions. We also check 37 further members through $b=146$ directly, overlapping those progressions. `Finite667.csv` records these results along with the additional cases for §5.

Each finite walk starts from move zero with all twelve marks. The checker locates a permanent highway, works backward to the final failed 104-move comparison and checks the claimed delay and the full window. The board bounds are enforced by assertions. The following test proves permanence. Let $U,V$ be the colorings immediately before and after a 104-move block whose endpoint pose translates the starting pose by $d$. At every read site $z$ of the block, check

$$
U(z+jd)=V(z+(j+1)d)\qquad (j=0,1,2,\ldots).
$$

The finite board contains all visited and initially black cells, so each ray ends in a white tail. The $j=0$ equalities reproduce the block translated by $d$, including repeated reads. The new flips have precisely the translated parities of the original flips. For $j\ge0$, applying those parities to the equality at $j+1$ gives the same test for the next block. Induction proves the infinite translation law. The last failed comparison excludes any earlier onset with that drift. Two permanent drifts of the same period must agree on the common tail.

### Why the infinite progressions preserve 668 prior moves

Use the exterior certificates of `Ant-30-29/README.md`, §§5–8. Let $k\ge0$ enlarge a base $(b_0,e)$ to $(b_0+4k,e)$. Let $t$ denote onset counted from contact on the base walk, and let $F$ be the first index of the final uninterrupted run of one ordinary translation label. The strengthened checker gives these records.

| Base | $t$ | Added moves per $k$ | $t-F$ | Terminal index | Clearance | Strips |
|---|---:|---:|---:|---:|---:|---:|
| $(74,27)$ | 514,392 | 12,832 | 3,750 | 517,632 | 60 | 14 |
| $(78,21)$ | 714,636 | 14,944 | 3,714 | 717,824 | 59 | 14 |

Here are the ingredients of the transfer, including the additional obligation for this theorem.

1. **Start and colors.** The first-read proof gives the contact pose for every $k$. Each ordinary site $p$ has an image $p+kv$. A strip site has images $p+kv+iD$ for $0\le i\le mk$, where $D$ is its copy displacement and $m$ its multiplicity. The check for preceding visits uses the baseline turn words. An affine comparison $z+\alpha k+\beta i$ keeps its weakly positive sign when $z,\alpha,\alpha+m\beta$ are nonnegative, and keeps its negative sign when $z<0$ and both slopes are nonpositive. The checker resolves membership of every relevant visit and thereby the initial color at each required image.
2. **No collisions and correct order.** The certificate separates distinct images by projections, residue classes along a strip or direct comparison of ordinary translation rays. For each group of crossings through one strip the ordered near and far lists of directed edges agree after translating one width. To insert a copy, follow the retained path to the next crossing, consume the corresponding record from both lists and continue in the neighboring copy. The records fix the arrival heading and preserve local visit order. Repeating the insertion leaves each image with the same ordered local reads and incoming headings as its original. Induction on the reads now gives the enlarged ant trajectory.
3. **Permanence.** In the direction of decreasing $y$, the final block is beyond every contact-black site and every differently labelled read by at least the stated clearance. The final ordinary translation is $(0,-16k)$. No other image can move farther south per increment, and the contact support bound $4n+32$ grows by 16. Thus every forward ray of the final block lies in the region where its two surrounding colorings are exact translations. The infinite test transfers. The failed comparison at $t-1$ transfers as well.
4. **The extra 667 moves.** The earlier onset check needed a single ordinary label from $t-1$ to the terminal index. Here we recompute $F$ and explicitly check that **every** index from $t-668$ through the terminal index has the final ordinary label. The table gives $t-F\ge668$ on both progressions. No read in this suffix is copied and no additional crossing is inserted there. All added moves occur before the suffix. Its ordered poses translate rigidly by $(0,-16k)$, with their clocks measured from contact advanced by $k$ times the listed increment.

The delays are therefore $514392+12832k$ and $714636+14944k$, giving the two formulas in §2. The enlarged row parameter is $n+4k$. The resulting normalization adds $16k$ to the vertical coordinate, canceling the translation exactly. This proves the finite window on every enlarged board. The argument uses no extrapolation from the 37 overlapping examples.

### Infinite continuation, sharpness and uniqueness

Both paths translate by $(-2,-2)$ every 104 moves from their own onsets. A matched full period gives equality at all later aligned times by induction. The opposite headings at $r=668$ rule out any earlier start of uninterrupted pose agreement. The two cells at 669 follow by subtracting the incoming unit vectors at 668.

The west-facing ant must turn left on black to move south. The east-facing ant must turn right on white. Their flips leave different colors at the departure square. At a first later visit those colors would still differ and identical incoming headings would give opposite turns, contradicting permanent agreement. This proves the no-return assertion and shows that the boards retain a difference forever.

If two different time shifts worked, the horizontal coordinate of one path would be eventually periodic with positive period $p$ equal to their absolute difference. Repeating that period 104 times forces the same coordinate after $104p$ moves, while the highway moves it by $-2p$. This is impossible. The proof also applies to agreement of positions alone. Subtracting the two onset formulas gives the unique lag in §2. This completes Theorem 1.

## 4. Every lag congruent to four modulo eight

**Theorem 2.** The set of signed lags in Theorem 1 is exactly $8\mathbb Z+4$. Every such lag occurs on arbitrarily large rows on the $e=21$ line alone. In particular the two walks can be only four moves apart on their clocks, in either order, but they can never synchronize.

**Proof.** In each formula of §2, $l\equiv b\equiv2\pmod4$ gives $\delta\equiv4\pmod8$. Conversely write the desired signed lag as $8z+4$ for an integer $z$. For any integer $s\ge |z|$, take

$$
l=38-4z+12s,\qquad b=33382-92z+280s,\qquad e=21,\qquad h=b+21-l.
$$

The congruences hold, $l\ge30$, $b\ge58$, and $b-l=33344-88z+268s\ge8$, so $h\ge29$. Substitution gives $6b-140l-194968=8z+4$. Taking $s$ arbitrarily large proves the assertion. These are formula-based constructions, with no need to simulate the very large clocks.

## 5. Which other exterior boards can join an interior path?

**Theorem 3.** Across the entire congruence class of §1, the only exterior boards that can ever agree permanently with an interior path up to a time shift are the two families of Theorem 1 and the five boards below. An exterior board in Theorem 1 joins exactly the interior boards with $l+h=b+e$. Each exception joins **every** interior board on the indicated row $m=l+h$ and no other interior board.

The offsets are relative to each walk’s own onset, with positive values denoting moves **after** onset. For an exception let $B=C(b,e)+D$. If the two offsets are $i,j$, the first permanent match occurs at times $A+i$ and $B+j$. The unique signed lag is $A+i-B-j$.

| Exterior $(b,e)$ | Its row $b+e$ | Interior row $m$ | $D$ | $i$ | $j$ | First permanent pose |
|---|---:|---:|---:|---:|---:|---|
| **$(22,37)$** | **59** | **85** | 819,160 | 0 | 4,860 | $(-11,-378)$ west |
| $(38,21)$ | 59 | 59 | 598,600 | 108 | 0 | $(-15,-276)$ west |
| $(38,23)$ | 61 | 61 | 409,068 | 4 | 0 | $(-13,-282)$ west |
| $(50,21)$ | 71 | 71 | 634,896 | 104 | 0 | $(-13,-324)$ west |
| $(54,21)$ | 75 | 75 | 624,080 | 4 | 0 | $(-13,-338)$ west |

For example, $(22,37)$ places its mark at $(87,-260)$, while $(30,55)$ places it at $(119,-364)$. They agree forever beginning at respective times 1,905,365 and 2,584,365. The latter time is the onset of $(30,55)$. All seven interior boards on row 85 share that path. Within this congruence class, the whole row-85 merger class has nine boards, including $(58,27)$ and $(22,37)$.

### An invariant that allows arbitrary time shifts

Eventual agreement forces the same 104-move translation by comparing two late aligned poses separated by 104 moves. Hence only exterior boards drifting southwest can join the interior. For any such highway let

$$
J=\sum_{a=0}^{103}\bigl(x(t+a)-y(t+a)\bigr)
$$

for $t$ at or after its onset. This quantity is independent of $t$. Sliding the window forward one step removes the same number it adds, since both coordinates decrease by two over 104 moves. Eventual agreement therefore forces equal $J$ even when the two onset poses occur at different phases. Translating a whole block by $(u,v)$ changes $J$ by $104(u-v)$.

The first 104 forward poses of $W$ give sum 2814 in normalized coordinates, recomputed in `Window.hpp`. Undoing the normalization gives **$J=2814+416m$** on every interior row $m$. Thus an exterior path has only one possible interior row,

$$
m=(J-2814)/416.
$$

This must be an odd integer at least 59. Equality of $J$ is used only as a necessary condition. Every retained case gets a full pose comparison.

### Exhaustion of the exterior

Sections 7–8 of `Ant-30-29/README.md` and its replay cover the exterior with 987 direct boards in $L\le146$, $H\le161$, and 32 overlapping arithmetic progressions for all larger parameters. The first filter leaves 133 direct boards and four progression representatives with southwest drift. The new checks recompute their walks and the invariant. In `Finite667.csv` and `Rays667.csv`, `sum` is $J-416(b+e)$, `reference` is 2814, and `diff` is their difference. Consequently the candidate $m$ is $b+e+\mathrm{diff}/416$.

For each progression the entire first highway period translates by the terminal velocity times $k$. The original certificate checks the constant ordinary label from one move before onset onwards. The invariant therefore gives the following identities for **every** $k\ge0$.

| Progression | Per-increment translation | Forced interior row $m$ | Consequence |
|---|---|---:|---|
| $(74+4k,25)$ | $(-16,-16)$ | $-25$ | Too small |
| $(78+4k,21)$ | $(0,-16)$ | $99+4k$ | Theorem 1 |
| $(74+4k,27)$ | $(0,-16)$ | $101+4k$ | Theorem 1 |
| $(26,95+8k)$ | $(0,-32)$ | $120+8k$ | Even |

Of the 133 direct boards, 52 are in Theorem 1. Of the other 81, 76 fail the row test. The remaining five are precisely the table of exceptions. This search includes exterior rows below 59, since an exterior board might conceivably meet a different row.

### Verifying the five survivors

`Other.cpp` uses an independent implementation of the ant rule in `PairCheck.cpp`. It starts each survivor and its interior partner $(30,m-30)$ from move zero. It certifies both highways by the forward-ray test and verifies exact onset by scanning back to the last failure. It compares full pose blocks under all possible time shifts. For each phase $a\in\{0,\ldots,103\}$ a putative offset is $a+104q$. The horizontal displacement $-2q$ forces at most one integer $q$. The checker then compares all 104 poses. Extending the certified block periodically backwards is used solely to solve for the phase. It compares the actual walks at the claimed beginning and immediately before it.

Each solution has one offset zero and the other strictly positive. The block agreement extends forever. It cannot reach one move earlier, since then the walk at offset zero would already satisfy the 104-move translation one move before its earliest onset. All interior partners on row $m$ have identical paths relative to onset there, so the same comparison and sharpness hold for every such partner. The uniqueness argument in §3 excludes any other lag.

In particular the lower endpoints of Theorem 1 are sharp. At $(30,27)$ the row is 57, with no interior partner. On $e=21$ the comparable predecessors have $b=38,42,46,50,54$. Two drift southeast and three are listed exceptions with different merger times. Theorem 3 classifies all pairs having at least one interior board when combined with the earlier interior theorem. It leaves open the classification of paths that never meet the interior.

## 6. Reproduction and independent checks

Open `Ant-667-Viewer.html` in a browser to inspect the junction on both 667 families and two exceptions. It runs the walks directly from move zero, shows their actual cell colors before each read, and allows stepping from 12 moves before the merger to 875 moves after it. The viewer illustrates the result. The replay below verifies it independently of the viewer.

Unpack `Ant-667.zip` and enter `Ant-667`. Use Python 3.9 or later, a C++17 compiler and optionally Lean 4.37.1 with Std. No network, external data or third-party libraries are needed. Keep assertions enabled. Set `CXX` and `LEAN` to the respective executable names or absolute paths as needed.

```sh
python3 -B replay.py --lean
```

This checks the manifest, all parameter partitions, both earlier proofs, the new trajectory records and the Lean reports. Rebuilding the earlier proofs accounts for most of the runtime.

| Command | Scope |
|---|---|
| `python3 -B replay.py` | Full computational proof without Lean |
| `python3 -B replay.py --new-only --lean` | Rerun new trajectory checks and Lean while accepting earlier trajectory results |
| `python3 -B replay.py --records` | Check stored data, file hashes and arithmetic only |
| `python3 -B predict.py 62 31 66 27` | Inspect the 92-move example from §2 |
| `python3 -B predict.py 30 55 22 37` | Inspect the cross-row case from §5 |
| `python3 -B predict.py --lag -4 --index 2` | Construct an example of Theorem 2 |

`instrument.py` reads the unmodified prior C++ files and inserts the extra observations from `Window.hpp` into temporary copies. The edits select southwest cases, replace the output records and add assertions. The original trajectory, color, separation and permanence tests are retained. To inspect the exact augmented source, use `python3 -B instrument.py Exterior` or `python3 -B instrument.py Outside`. The two earlier packages are included unchanged and can also be run individually. The local verification log is in `replay-log.txt`.

For an optional extra check, `node viewer-check.cjs` tests the viewer logic over all 3,552 frames with drawing calls stubbed out. It separately simulates all 18 pairings in the exception table from move zero, including the seven cross-row pairs, verifies the mismatch one move earlier and compares 876 poses and read colors from the merger onwards. This finite check is independent of the proof of infinite continuation.

`Rays667.csv` gives the final ordinary run length before onset in `available`. In `Finite667.csv` this field gives the recorded history back to first contact. `equal` counts matched window poses on the two target families. Zero elsewhere means that this window comparison was skipped. Headings 0, 1, 2 and 3 denote north, east, south and west.

`PairCheck.cpp` uses vector headings, starts with all twelve marks and reads no stored trace or strip data. The separate replay covers all 95 pairings at the 15 short starts, 20 larger positive pairings and 15 boundary controls. The file `PairCheck.csv` records all 130 results. `Other.csv` records the five exceptional comparisons. These separate implementations provide checks within this project. They do not constitute external peer review.

## 7. Formal verification and provenance

The archive includes the earlier `Merge.lean` and ten new theorem reports. The formal results use only standard Lean foundations. The audit files record `propext`, `Classical.choice` and `Quot.sound`.

| File and declarations | Scope |
|---|---|
| `Merger667.lean` · `clocks`, `spectrum` | Onset arithmetic and the exact infinite lag spectrum |
| `liftWindow`, `propagate` | Translation of the finite window and propagation by the two highway laws |
| `uniqueLag`, `exact667` | Uniqueness, the precise first permanent match and its predecessor from the trajectory hypotheses |
| `HighwayIndex.lean` · `phase`, `translate`, `invariant`, `uniqueRow` | Independence of the window start, translation of its sum, invariance under eventual agreement and the forced row |

Lean uses the 104 indices $-103$ through 0 for the initial highway period. The C++ check also compares index $-104$. The implication from the ant rules to the trajectory hypotheses, the concrete sum 2814, the parameter enumeration and the individual exceptional comparisons rely on the mathematical and executable certificates. The full dynamics have not been formalized in Lean.

The [earlier threshold proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/42cfa7e265d4ce496cc93ca6660495abd1797ee7/Ant-30-29) records the roles of Bartosz Naskręcki’s agent and Oliver Boersma’s strip search with Claude. The `Ant-Merging-Paths` package supplies the common interior trace. Those earlier results and the new proofs have separate verification obligations. Code is distributed under the included MIT license.
