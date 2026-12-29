# Family 124 of Langton’s ant · 97 more infinite progressions

Payden Miller · Independent researcher · 29 December 2026

Payden Miller initiated the investigation. OpenAI Codex developed and ran this extension. This is a computer-assisted proof using exact finite calculations and induction. Independent review is pending. This result has no Lean formalization in the package.

## Result

Start at the origin facing north. On white, turn right. On black, turn left. Then flip the square and move one step. East and north are positive. At time $t$, the ant has finished $t$ moves and is about to read the square under it. A pose consists of position and heading. The eleven fixed black squares are

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
    (-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)

Add one more black square $q$. All other squares start white.

**Theorem.** For every $L\ge34$ with $L\equiv2\pmod4$ and every odd $H\ge33$, set $n=L+H$ and $q=(4L-1,-4n-24)$. The first read of $q$ occurs at time $C$. The earliest time from which every pose repeats 104 moves later with displacement $d=(-2,-2)$ is $C+T$, where

$$
\begin{aligned}
C&=256n^2+3064n+32L+8729,\\
T&=3602L+3774H+149006.
\end{aligned}
$$

At $C+T$ the ant stands at **$(-11,-4n-38)$ facing west**. It misses infinitely many squares, since its visits lie in a finite prefix and 104 forward rays. This covers the entire specified residue class within the family domain $L,H\ge32$. It makes no claim of optimal bounds outside that domain.

For example, at $(L,H)=(34,33)$ the extra square is $(135,-292)$. The ant reaches it at move 1,364,289, travels another 396,016 moves, and begins its permanent highway at $(-11,-306)$ on move **1,760,305**.

## A consequence of moving the mark eight squares

Combine the theorem with the [earlier family 124 theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/d1d49ab4aa6528bc9ac6e010366dc789dd5da144/Ant-124-Thresholds). For every odd $n\ge83$, compare two starts, each with just one extra mark.

| Start | $(L,H)$ | Added mark | Moves from contact to highway | Onset pose |
|---|---|---|---:|---|
| A | $(44,n-44)$ | $(175,-4n-24)$ | $5586n+394171$ | $(-4n-39,123)$ north |
| B | $(46,n-46)$ | $(183,-4n-24)$ | $3774n+141094$ | $(-11,-4n-38)$ west |

Both heights meet their respective bounds and are odd. The first line uses the earlier delay $4622L+5586H+436587$. The second uses the present theorem. The ant first reads B’s mark 64 moves later. Subtracting the two total onset times gives

$$
(C_A+T_A)-(C_B+T_B)=1812n+253013.
$$

Thus moving one starting mark eight squares east can advance the onset by an **unbounded number of moves**, even though both highways have the same period and southwest displacement. The amount depends on how far south the pair is placed.

At $n=83$, a separate Python implementation tracked both twelve-mark boards from move zero and tested the infinite tail condition below.

| Added mark | First read | Highway onset | Position | Heading |
|---|---:|---:|---|---|
| $(175,-356)$ | 2,028,033 | 2,885,842 | $(-371,123)$ | North |
| $(183,-356)$ | 2,028,097 | 2,482,433 | $(-11,-370)$ | West |

The difference is **403,409 moves**. The calculation for this pair appears in `example.py` and `example.txt`. The general comparison uses the earlier theorem as an input. The proof of the new theorem below stands on its own with the included baseline checks.

## Effect on the open progressions

The starting point is the [inventory at commit d1d49ab](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/d1d49ab4aa6528bc9ac6e010366dc789dd5da144/Ant-124-Thresholds). A source row can have several outstanding infinite progressions. Removing the last one closes that row relative to the earlier inventory.

| Inventory | Before | Removed | Remaining |
|---|---:|---:|---:|
| Family 124 progressions | 621 | 97 | 524 |
| Family 124 open rows | 180 | 8 | 172 |
| All open progressions | 46,510 | 97 | 46,413 |
| All open rows | 8,408 | 8 | 8,400 |

The 97 progressions belong to 72 rows. **6807, 6811, 6815, 6819, 6917, 6919, 6921 and 6923** close completely. The other 64 affected rows retain at least one open progression. These counts carry forward previous exclusions. This project checks the changes against the pinned files and does not reprove every earlier exclusion.

For a progression with anchor $(x,y)$ and step $(u,v)$, the inverse formulas are

$$
L=(x+1)/4,\quad H=(-x-y-25)/4,\quad
\Delta L=u/4,\quad\Delta H=-(u+v)/4.
$$

The script `inventory.py` checks the starting values, congruences, directions and source-row membership. It independently regenerates the following two lists and requires set equality. Here $k$ is any nonnegative integer.

* **50 progressions with increasing height.** For $0\le r\le24$ the row is $6723+4r$. Take $L=34+4r$ and $H=n_0-L+4k$ for each $n_0$ in $\{171,173\}$. Exactly 484 terms across these progressions have $H<127$. The direct cases cover all of them. Every later term falls in a fixed-$L$ strip proof.
* **47 progressions with increasing length.** For $0\le r\le46$ the row is $6831+2r$. Take $L=146+4k$ and $H=33+2r$. The fixed-$H$ proofs start at $k=0$.

The four priority rows have $L=146+4k$. Their exact delay grows by 14,408 moves each time $k$ increases by one. The first-read time must be added separately.

| Source row | Fixed $H$ | Delay at $k=0$ |
|---:|---:|---:|
| 6917 | 119 | 1,124,004 |
| 6919 | 121 | 1,131,552 |
| 6921 | 123 | 1,139,100 |
| 6923 | 125 | 1,146,648 |

## Proof

### 1. When the extra mark first matters

The included `baseline/TurnWords.md` and `baseline/FirstReads.md` prove the eleven-mark path and identify first visits by solving the possible earlier visits in its affine templates. The repeated word in row 11 at offset 10 has position

$$
(-1,-24)+n(0,-4)+c(4,0).
$$

Set the copy index $c=L$. The call `first(11,0,10,1,1,32,1,0)` in `replay.py` verifies the first visit uniformly for $L=32+i$, $H=32+j$, with $i,j\ge0$. The prefix takes 6,076 moves. Double lap $s$ takes $2840+512s$, so the time before lap $n$ is $6076+256n^2+2584n$. Its rows 0 through 10 take $2643+480n$ more. Add $32L+10$ to obtain $C$. Since no earlier read touches the added mark, inserting it immediately before the read at $C$ gives the exact twelve-mark state then.

### 2. Partition and verification plan

Within the theorem’s domain, use the following disjoint cases. In the first three rows take $L=l+4i$ and $H=h+4j$ for nonnegative $i,j$. A frozen index is zero. Keeping only the varying parameters active removes unnecessary cuts near the edges.

| Range | Base pairs $(l,h)$ | Active indices | Count |
|---|---|---|---:|
| $L\ge146,\ H\ge127$ | $(146,127)$ and $(146,129)$ | $i,j$ | 2 |
| $L<146,\ H\ge127$ | $l=34,38,\ldots,142$ and $h=127,129$ | $j$ | 56 |
| $L\ge146,\ H<127$ | $l=146$ and $h=33,35,\ldots,125$ | $i$ | 47 |
| $L<146,\ H<127$ | Every allowed pair | Neither | 1,316 |

The two starting heights 127 and 129 cover both odd classes modulo four. The verifier compares the sets of cases to the table, including the seams.

`Finite.cpp` follows the unmodified path once, checks the first visit with a visited-site mask, copies the full board at contact and simulates each branch. For every pair it checks the predicted pose, permanence and the failure one step earlier using section 6. The 1,453 distinct pairs include the finite corner, terms $k=0,10$ of every progression and nine additional large pairs. Of the 194 progression samples, 66 lie in the finite corner, giving 137 additional checks altogether.

`Strips.cpp` handles the three infinite regions. Its function `setup` replays the eleven-mark walk from time zero and saves the needed odd double-lap states from 161 through 411. The function `sample` restores one, follows the partial lap and adds the extra mark. Sections 3–6 give the induction behind the 105 finite certificates.

### 3. Inserting strips without merging sites

For a representative take the footprint to be all black sites at contact together with every position through the terminal pose of the recorded walk. The function `tag` assigns each footprint point $z$ two integer vectors $A,B$ and, if copied, one strip type and direction $D$. Its images are

$$
z+16iA+8jB+kwD.
$$

Ordinary sites have $k=0$. Type 0 uses $w=16$ and $0\le k\le i$. Type 1 uses $w=8$ and $0\le k\le j$. A site cannot belong to both. Frozen variables contribute zero.

The primary coordinate is vertical, even though `tag` calls its local primary variable `x`. On each side of zero in absolute vertical coordinate the active intervals are

* for $i$, the 16 positions beginning at $4h+2l$,
* for $j$, the eight positions beginning at $h$ and the eight beginning at $3h$.

The secondary coordinate is horizontal. The piecewise choices for horizontal shifts and diagonal copies are given in `tag`, using tolerance 90. The function is evaluated only on the representative. The following checks justify its output for all enlargements.

The function `separate` verifies that the positive primary intervals are disjoint. At every site the signed primary shifts count the intervals already passed. Inside an active interval the primary copy direction is the sign of that coordinate. Outside, any copying is purely secondary. Thus an enlarged primary coordinate uniquely determines the old primary coordinate. In a copied interval, subtract earlier expansions and the interval start, then divide by the width. The quotient gives the copy index and the remainder gives the original offset.

At each original primary coordinate, sort the sites by secondary coordinate. For consecutive unlike tags, compare the largest allowed secondary shift of the earlier site to the smallest of the later one, separately for each variable. For a shared primary copy index, compare the two shifts at the same endpoint, checking both endpoints. For independent secondary copies use the worst endpoints. Linearity then preserves the strict order of the original sites across these boundaries. Within equal-tag runs, sites shift together except for purely secondary copies. Those sites occupy a single recorded interval of the specified width and have distinct residues modulo the width. Different copies of one site differ by a nonzero vector. This proves injectivity on the entire footprint.

### 4. Proving the contact board for every enlargement

Represent each finite black set by the sum of $X^xY^y$ over its sites, in the rational function field $\mathbb F_2(X,Y)$. A flip adds one monomial. A translation multiplies by one monomial. The encoding is injective since Laurent monomials are linearly independent over $\mathbb F_2$.

Hold one index fixed and vary the other, called $t$. For a letter in a repeated word of double lap $s$, its contribution to all flips of that lap is

$$
U V^s\sum_{c=0}^{a+bs-1}J^c
= U V^s\frac{1+J^{a+bs}}{1+J}.
$$

Here $U,V,J$ encode the initial position, displacement per lap and displacement per copy. The copy moves four units on one axis, so $J\ne1$. The two lap ratios $V$ and $VJ^b$ have exponent components in $\{-4,0,4\}$, as checked for each template. Fixed words have just one ratio per letter. Summing either ratio over $s=0,\ldots,n-1$ gives a constant and an exponential in $t$. A unit ratio contributes $n\bmod2$, constant here because $n=l+h+4i+4j$.

The prefix and the original eleven marks are constant. Completed rows of the partial lap have the same two endpoint forms without the outer sum. Row 11 ends after $L$ copies and ten letters. Its start varies by $(0,-4)$ per unit of $n$ and its copy displacement is $(4,0)$. Its two endpoints, the additional letters and the extra mark all have displacement components in $\{-16,0,16\}$ per unit of $t$.

For the proposed board, an ordinary site contributes one exponential. A strip copied in $t$ contributes a geometric sum with $t+1$ terms and a nontrivial ratio. A strip copied in the other index gives a fixed number of terms. The checks in `separate` bound each component at **both** ends of the copy range. For $i$ the components of $A$ and, when relevant, $A+D$ lie between $-1$ and $1$. For $j$ the components of $B$ and, when relevant, $B+D$ lie between $-2$ and $2$.

Consequently both true and proposed boards satisfy the following common monic recurrence, where $E$ advances $t$ by one and the operator acts on the encoded sequence.

$$
P_{w,b}(E)=(E-1)\prod_{u=-b}^{b}\prod_{v=-b}^{b}
(E-X^{wu}Y^{wv}).
$$

Every exponential is killed by its corresponding factor. The extra factor at 1 is harmless. For $i$ use $(w,b)=(16,1)$, of order 10. For $j$ use $(8,2)$, of order 26. Since the recurrence is monic, equality on the first 10 or 26 indices forces equality at every later index. For two active indices, first extend in $i$ at every sampled $j$, then extend in $j$ at each $i$.

The function `prior` consumes each predicted black site once on an exactly replayed board and checks that none remain. The base agrees by construction. There are $2(10)(26)+56(26)+47(10)=2446$ board instances including the bases. The contact position is affine and the heading is fixed by the turn-word template. Matching the full black set and the injectivity of section 3 supply the correct initial color for every copied or translated visit, including visits to initially white sites.

### 5. Splicing the walk

Within a constant tag, translate each step rigidly. The function `pump` checks every step whose endpoints have different tags. Exactly one endpoint must be inside a strip. The ordinary endpoint must have the near shift of that strip or the far shift differing by its direction in the corresponding coefficient. The edge must cross the indicated boundary, one unit in the signed coordinate normal to it. The other parameter’s shift must agree.

Group consecutive crossing events referring to the same strip tag, keeping the intervening paths. The first and last positions of the walk are ordinary. Each group begins and ends on ordinary sites, and a constant ordinary tag between two crossings of the group fixes which side it occupies. For that group, record each crossing by departure position and step direction. Translate the far records back one width along the strip direction. The two lists must agree **in order**, including orientation.

To insert a copy, cut one instance of the group at its far boundary and a translated instance at its near boundary. Retain the near side of the first and the far side of the second. The interface records coincide. Starting on the prescribed side, follow each successive retained segment to its next crossing. Consume the matching record on both sides and continue on the other side. After $r$ crossings both lists have consumed exactly the first $r$ records. The next direction fixes the side and gives the arrival heading. At the end, the last retained segment reaches the prescribed endpoint. This consumes all retained segments in their local order and leaves no detached component. The external crossing lists remain unchanged up to translation, so insertion can be repeated.

Different groups keep their order, including when they revisit a site. Each image of a site therefore has the original ordered local visit history and incoming headings. With no identifications of sites and the correct initial colors, induction on reads gives the actual turns, flips and steps. Each type 0 read adds $i$ moves, and each type 1 read adds $j$ moves.

### 6. Permanence and the exact first move

For a 104-move block let $U,V$ be the boards immediately before and after it. Require the ending pose to equal the starting pose translated by $d=(-2,-2)$, including equal heading. For every block read at $z$ require

$$
U(z+md)=V(z+(m+1)d)\qquad(m\ge0).
$$

The union of these forward rays contains its translate by $d$. The next block thus sees the same initial colors on its translated reads, makes the same flips and ends with the same condition on the translated rays. Induction proves permanence. For finite boards the comparison stops once both ray positions have passed all possible support. The finite simulation bounds are checked during the walks.

For an infinite case `travel` checks the criterion on a representative and walks 50 further blocks. The last block also satisfies it by induction. Let $y_*$ be the largest vertical coordinate of a read in that last block. The tests in `pump` and `certify` require that no contact-black site has $y\le y_*$ and that every recorded walk site there has the final ordinary displacement $(0,-16i-16j)$. The endpoint bounds of section 4 ensure no other site can move farther down. Thus in the half-plane $y\le y_*-16i-16j$ the enlarged boards immediately before and after the final block are exact translations of their representative counterparts. All forward rays remain inside it. This transfers the infinite criterion.

Finally, `certify` works backward from the certified block, comparing the pose at each move with that 104 moves later. It reaches the last failed comparison, at delay $T-1$ for the representative. The entire suffix including the failure has the same final ordinary tag. The number of reads in active strips before onset is 14,408 for type 0 and 15,096 for type 1. The enlarged onset delay is consequently

$$
3602l+3774h+149006+14408i+15096j=3602L+3774H+149006.
$$

The pose translates to $(-11,-4n-38)$ facing west. The failure immediately before it also translates, ruling out every earlier start of this permanent relation. The direct cases check the same failure and the forward criterion at the predicted onset. Together with the partition, this completes the proof.

## Reproduction and provenance

Extract the archive, enter the `Ant-97` directory and use Python 3.9 or later with assertions enabled and a C++17 compiler named `c++` or specified by `CXX`. No network access or third-party Python packages are required.

    python3 -B replay.py

The full run checks file integrity, repeats the baseline arguments, builds both C++ programs in a temporary directory, compares their outputs with the saved records, runs the two Python examples and regenerates the inventory changes in memory. The last line should read `PASS`. A faster check of file integrity, case sets and accounting alone is available with `python3 -B replay.py --records`. That option skips simulations and baseline proof calculations.

* `Strips.csv` gives the 105 representatives, inserted move counts, poses, stopping points and board counts. `Finite.csv` gives the 1,453 direct checks. Heading codes 0, 1, 2 and 3 mean north, east, south and west.
* `remaining.csv`, `status-new.csv` and `tails-new.csv` are inputs with their SHA-256 digests pinned in `replay.py`. The source row is the one-based data row of `remaining.csv`.
* `resolved.csv` gives each of the 97 progressions, its finite prefix length, first strip pair, delay and increment, and whether the source row closes. `status-after-97.csv` and `tails-after-97.csv` give the resulting inventory. Use the fields `status` and `unbounded_subprogressions` for current counts. The fields `open_mask` and `finite_points` retain their historical values.
* The strip construction adapts [mode 3 of Extra.cpp](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/0e9b19f183463631fa918e6558894a25510a0cf6/Family-124/Ant-Review/Sweep/Extra.cpp). The baseline materials and code licenses are included. `SHA256SUMS` covers all other files in the archive.
