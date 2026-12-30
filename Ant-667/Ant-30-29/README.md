# Exactly when the highway delay formula holds in family 124

Payden Miller · Independent researcher · 29 December 2026

**The thresholds are sharp.** For positive $L\equiv2\pmod4$ and positive odd $H$, the predicted delay is correct **if and only if** $L\ge30$ and $H\ge29$. The closest miss outside this region is 92 moves at $(66,27)$. The proof also gives the actual onset time, pose and drift everywhere outside the region.

Payden Miller initiated the research. OpenAI Codex developed and ran this computer-assisted proof. Bartosz Naskręcki’s agent [reported the pattern in a finite test](https://github.com/nasqret/langton/issues/1#issuecomment-8198862020). The positive argument extends [Ant-97](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/e195dc338e582cc5f0192451c20207c521313e26/Ant-97). The exterior construction uses candidate strips obtained from [Oliver Boersma’s search with Claude](https://github.com/oliverboersma/langtons-ant-4x4/tree/88174d49d1708a71b88eaecfc7da3272fc332890/twelve). A separate verifier checks them from the ant rules. This proof has not been formalized in Lean or independently reviewed.

## The theorem

Start at the origin facing north. On white, turn right. On black, turn left. Then flip the square and move one step. East and north are positive. At time $t$, the ant has finished $t$ moves and is about to read the square under it. A pose consists of position and heading. The eleven fixed black squares are

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
    (-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)

Add one more black square $q$. All other squares start white.

For the rest of this note, $L,H$ are positive integers, $L\equiv 2\pmod4$ and $H$ is odd. Put

$$
n=L+H,\qquad q=(4L-1,-4n-24).
$$

The first read of $q$ is at time $C$. Define the highway onset $A$ to be the earliest time from which **every** pose repeats 104 moves later translated by a fixed $d=(\pm2,\pm2)$ with unchanged heading. Write $T=A-C$ for the actual delay in moves. We prove that $A$ always exists and that

$$
\begin{aligned}
C&=256n^2+3064n+32L+8729,\\
F(L,H)&=3602L+3774H+149006,\\
T&=F(L,H)
\quad\Longleftrightarrow\quad L\ge30\ \text{and}\ H\ge29.
\end{aligned}
$$

In the stated region the onset pose is $(-11,-4n-38)$ facing west and $d=(-2,-2)$. Outside it, the formula fails even if one compares only the delay and allows any diagonal drift. This does not classify other congruence classes of marks.

| $(L,H)$ | First read $C$ | Predicted delay $F$ | Actual delay $T$ | First highway move $A$ | Drift |
|---|---:|---:|---:|---:|---|
| (30,29) | 1,081,601 | 366,512 | 366,512 | 1,448,113 | Southwest |
| (26,29) | 952,481 | 352,104 | 302,600 | 1,255,081 | Northeast |
| (30,27) | 1,016,081 | 358,964 | 373,240 | 1,389,321 | Southwest |
| (66,27) | 2,509,937 | 488,636 | 488,728 | 2,998,665 | Southwest |

The second and third rows exclude lowering either bound individually. At $(66,27)$ the onset pose and drift agree with the proposed pattern, but the ant reaches the onset 92 moves late. This is why the proof checks the earliest permanent repetition.

### Proof strategy

We divide the parameter plane into the proposed region and its exterior. Within the region a finite rectangle and 109 strip certificates give the formula. The four certificates added to the previous set are $(30,127),(30,129)$ with height varying and $(146,29),(146,31)$ with length varying. The direct rectangle gains 105 cases. The proof below rechecks the complete region, including earlier cases.

The exterior is contained in seven lines of constant length and fourteen lines of constant height. We give exact onset laws on 32 infinite progressions there and check all leftover points directly. On every progression the error has a fixed nonzero sign and increases in absolute value. This proves necessity without extrapolating from a sample.

## Proof

### 1. When the extra mark first matters

The included `baseline/TurnWords.md` and `baseline/FirstReads.md` prove the eleven-mark path and identify first visits by solving the possible earlier visits in its affine templates. The repeated word in row 11 at offset 10 has position

$$
(-1,-24)+n(0,-4)+c(4,0).
$$

Set the copy index $c=L$. The call `first(11,0,10,1,1,30,1,0)` in `replay.py`, with the starting double lap reset to 59, verifies the first visit uniformly for $L=30+i$, $H=29+j$, with $i,j\ge0$. The prefix takes 6,076 moves. Double lap $s$ takes $2840+512s$, so the time before lap $n$ is $6076+256n^2+2584n$. Its rows 0 through 10 take $2643+480n$ more. Add $32L+10$ to obtain $C$. Since no earlier read touches the added mark, inserting it immediately before the read at $C$ gives the exact twelve-mark state then.

### 2. Partition of the proposed region

Within $L\ge30,H\ge29$, use the following disjoint cases. In the first three rows take $L=l+4i$ and $H=h+4j$ for nonnegative $i,j$. A frozen index is zero. Keeping only the varying parameters active removes unnecessary cuts near the edges.

| Range | Base pairs $(l,h)$ | Active indices | Count |
|---|---|---|---:|
| $L\ge146,\ H\ge127$ | $(146,127)$ and $(146,129)$ | $i,j$ | 2 |
| $L<146,\ H\ge127$ | $l=30,34,\ldots,142$ and $h=127,129$ | $j$ | 58 |
| $L\ge146,\ H<127$ | $l=146$ and $h=29,31,\ldots,125$ | $i$ | 49 |
| $L<146,\ H<127$ | Every allowed pair | Neither | 1,421 |

The two starting heights 127 and 129 cover both odd classes modulo four. The verifier compares the sets of cases to the table, including the seams.

`Finite.cpp` follows the unmodified path once, checks the first visit with a visited-site mask, copies the full board at contact and simulates each branch. For every pair it checks the predicted pose, permanence and the failure one step earlier using section 6. Its 1,454 distinct pairs cover the entire finite rectangle plus 33 further checks on and beyond the seams. `boundary.py` is a second, set-based implementation for the new corner and the two adjacent failures. It starts all three walks at time zero with the extra square already black.

`Strips.cpp` handles the three infinite regions. Its function `setup` replays the eleven-mark walk from time zero and saves the needed odd double-lap states from 157 through 411. The function `sample` restores one, follows the partial lap and adds the extra mark. Sections 3–6 give the induction behind the 109 finite certificates.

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

The function `prior` consumes each predicted black site once on an exactly replayed board and checks that none remain. The base agrees by construction. There are $2(10)(26)+58(26)+49(10)=2518$ board instances including the bases. The contact position is affine and the heading is fixed by the turn-word template. Matching the full black set and the injectivity of section 3 supply the correct initial color for every copied or translated visit, including visits to initially white sites.

### 5. Splicing the walk

Within a constant tag, translate each step rigidly. The function `pump` checks every step whose endpoints have different tags. Exactly one endpoint must be inside a strip. The ordinary endpoint must have the near shift of that strip or the far shift differing by its direction in the corresponding coefficient. The edge must cross the indicated boundary, one unit in the signed coordinate normal to it. The other parameter’s shift must agree.

Group consecutive crossing events referring to the same strip tag, keeping the intervening paths. The first and last positions of the walk are ordinary. Each group is delimited just outside its first entry and final exit. Between groups the walk is translated rigidly. Each group begins and ends on ordinary sites, and a constant ordinary tag between two crossings of the group fixes which side it occupies. For that group, record each crossing by departure position and step direction. Translate the far records back one width along the strip direction. The two lists must agree **in order**, including orientation.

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

The pose translates to $(-11,-4n-38)$ facing west. The failure immediately before it also translates, ruling out every earlier start of this permanent relation. The direct cases check the same failure and the forward criterion at the predicted onset. Together with the partition, this proves sufficiency.


### 7. Exhausting the exterior

The complement of the region in our congruence class consists of all points with $L\in\{2,6,10,14,18,22,26\}$ or $H\in\{1,3,\ldots,27\}$. In the box $L\le146$, $H\le161$, this gives $7\cdot81+30\cdot14=987$ distinct pairs. For each, `Outside.cpp` starts with all 12 marks, reads from time zero, finds the first contact and checks the infinite highway criterion of section 6. It scans backward from a certified block to the last failed pose comparison. The output `Outside.csv` includes the actual delay, position, heading and drift. All first reads agree with $C$. The preceding comparison fails after contact for every case.

Outside that box there is exactly one small coordinate. The following table summarizes `Exterior.csv`. A pair $(z,w)$ in the right column denotes the moving coordinate $z+wk$ for every integer $k\ge0$. Only the required congruence class is used. In particular the two step-2 rows for fixed $H$ certify extra values as well.

| Fixed coordinate | Starts and steps of the other coordinate |
|---|---|
| $L=2$ | $(97,2)$ |
| $L=6$ | $(93,2)$ |
| $L=10$ | $(89,6)$, $(91,6)$, $(93,6)$ |
| $L=14$ | $(103,2)$ |
| $L=18$ | $(81,4)$, $(83,4)$ |
| $L=22$ | $(77,8)$, $(79,8)$, $(83,8)$, $(97,8)$ |
| $L=26$ | $(77,8)$, $(91,16)$, $(95,8)$, $(97,16)$, $(99,16)$, $(137,16)$ |
| $H=1$ | $(98,2)$ |
| $H=3$ | $(96,2)$ |
| $H=5$ | $(94,4)$ |
| $H=7$ | $(94,4)$ |
| $H=9$ | $(90,4)$ |
| $H=11$ | $(106,4)$ |
| $H=13$ | $(86,4)$ |
| $H=15$ | $(86,4)$ |
| $H=17$ | $(82,4)$ |
| $H=19$ | $(82,4)$ |
| $H=21$ | $(78,4)$ |
| $H=23$ | $(78,4)$ |
| $H=25$ | $(74,4)$ |
| $H=27$ | $(74,4)$ |

For a fixed $L$ begin at $H=163$ with stride two. For fixed $H$ begin at $L=150$ with stride four. All relevant progressions have already begun at these points. On each line, `negative` in `replay.py` checks exactly one membership for each required residue over the least common multiple of the listed steps and the required stride. Beyond the starting values, adding that common multiple preserves every membership test. This proves disjoint coverage beyond the box. Where a progression also enters the box the two methods agree on all 473 overlapping pairs in the class.

### 8. The exterior certificates

For each line in `Exterior.csv` put $(L,H)=(l,h)+k(a,b)$ with $(a,b)$ given by `dL,dH`. The table asserts that the delay is $t+ks$, the onset position is $(x,y)+k(s_x,s_y)$, and the heading and 104-move drift are fixed. We describe how `Exterior.cpp` checks these claims, treating `cuts.txt` only as a list of guesses.

**Contact.** For every progression, `first` in `replay.py` sets the starting double lap to $l+h$, the lap increment to $a+b$ and the copy increment to $a$. The test for row 11, letter 10, proves first contact at $C$ for every $k$ and a fixed incoming east heading. The representative is simulated directly from time zero. Its contact square is initially white and inserted just before it is read. The mark moves by $(4a,-4a-4b)$ per increment of $k$.

**Images and crossings.** Put $w=4(a+b)$. The verifier assigns each distinct site of the walk from contact through a terminal pose either an ordinary translation $p+kv$, or one strip with images

$$
p+kv+iD,\qquad 0\le i\le mk.
$$

Here $m$ is a positive integer and $D$ is the strip width times an axial or diagonal unit vector. The certificate specifies the strip as an interval of that width in one signed coordinate, further restricted by an open band in the other coordinate or a diagonal projection. The strip direction advances the signed coordinate by one per unit. No walk site may lie in two strips. Every repeated visit uses the same label.

The starting point is ordinary with the mark’s shift. The walk may change labels only at an ordinary-to-strip or strip-to-ordinary crossing. At the near end the ordinary shift must equal $v$, at the far end $v+mD$. The direction vector advances one unit in the signed coordinate and its width multiple is the displacement between copies. The checker matches the two oriented crossing lists by subtracting $D$ at the far end, including the departure position and direction of each step. The group argument of section 5 inserts $mk$ copies. The number of extra steps per unit of $k$ is the sum of $m$ over all strip reads before onset.

**No collisions.** The check `separate` uses the following exhaustive alternatives.

* Two ordinary sites with the same velocity retain their difference. With different velocities $v,v'$, follow $p+k(v-v')$ until it leaves the finite square containing all representative sites. The checker excludes every site of the other group along that ray.
* For a strip, the pair consisting of the determinant with its primitive direction and a nonzero-direction coordinate modulo the width identifies a coset of $\mathbb Z D$. Distinct sites within that strip must have distinct keys. Copies of a single site differ by nonzero multiples of $D$.
* For two different groups with at least one strip, try each signed coordinate and the four signed diagonal projections. A strict gap persists if the least projected velocity on the upper side is at least the greatest on the lower side. It suffices to test the endpoints $v,v+mD$ of each velocity segment. The check may separate whole groups at once or individual sites from the second group. In the remaining cases both the relative base velocity and the first group’s copy increment must be integer multiples of the second strip’s $D$. The residue key of the first site must then be absent from the second strip. The verifier rejects any undecided pair.

**Colors at contact.** Unlike section 4, the exterior proof checks only sites the enlarged path needs. The displacements are multiples of four in each coordinate. For each representative site the possible visits of the original eleven-mark walk are therefore given by a fixed list of turn-word templates. The prefix and fixed initial marks are unchanged at a stationary site. For a moving site, one coordinate stays beyond their bounding square, as checked at both extreme velocities. The additional mark is accounted for by the starting shift and injectivity.

For clarity, after dividing out the coordinate residues, a template has normal coordinate $p+fr$ and tangent coordinate $q+gr+uc$, with $f=\pm1$. From the image’s normal and tangent coordinates $X,Y$ compute $r=f(X-p)$ and $d=Y-q-gr$. A variable word requires $c=ud$ with $0\le c<A+Br$ where $u=\pm1$. A fixed word requires $d=0$. In either case $0\le r\le n$ is required. For rows before 11 this is enough to precede the contact. In row 11 one needs $r<n$, or within lap $n$ a variable copy before $L$, or copy $L$ with letter index less than 10.

Every comparison is a sign test of an affine form $z+\alpha k+\beta i$. It stays nonnegative if $z,\alpha,\alpha+m\beta$ are all nonnegative. It stays negative if $z<0$ and both slopes are nonpositive. Equality to zero uses both weak comparisons. The checker either excludes a template uniformly, or proves it contributes throughout. An unresolved predicate is allowed only if another test settles the outcome regardless of that predicate. Thus the number of earlier visits, hence the color, is unchanged on every required image. `template.py` regenerates the templates from the baseline words.

**Permanence and earliest onset.** The last 104 steps pass the forward-ray test. For the contact board every black square is inside radius $4n+32$. Indeed, at the two extreme copy indices of every word the constant parts have absolute value at most 32 and the lap slopes have absolute value at most four, as verified in `first`. Intermediate copies lie between the endpoints, and the bound also includes the prefix and the extra mark.

The verifier finds a signed coordinate increasing under the highway drift for which the terminal ordinary velocity has projection $w$. In this coordinate every read of the final block lies strictly beyond both the contact bound and all recorded sites whose label differs from the terminal one. The smallest verified gap is 49. No site image can move faster than $w$ in that coordinate, and the contact bound increases by exactly $w$ per step of $k$. Beyond the translated boundary the two boards surrounding the final block are therefore translated exactly, including every forward ray. This transfers permanence.

As in section 6, the entire suffix beginning one move before the earliest successful comparison has the final ordinary label. This transfers both the success and the preceding failure. A different eventual drift cannot give an earlier onset since any two permanent drifts at period 104 must agree on the common tail. Consequently the table yields the exact delay, position and heading for every progression member.

### 9. Necessity and the smallest error

For each exterior progression the error in the delay is

$$
T-F = [t-F(l,h)] + k[s-3602a-3774b].
$$

In all 32 rows the bracketed integers have **the same strict sign**, and the absolute value of the first is at least 3,060. For example, for $L=74+4k$ and $H=27$ the error is $-3060-1576k$. The delay never agrees even though the drift and onset pose match the pattern.

The finite table has minimum absolute error 92, attained only at $(66,27)$. Together with the exterior cover this proves the claimed global minimum and the reverse implication. The first-read formula is the same on both sides, so the same error bound holds for the total onset time. At the closest miss the predicted onset is 2,998,573 and the actual onset is 2,998,665.

## Replay and use

Extract the ZIP, enter `Ant-30-29` and use Python 3.9 or later with assertions enabled and a C++17 compiler available as `c++` or specified by `CXX`. No network access or third-party libraries are needed.

    python3 -B replay.py
    python3 -B predict.py 30 29
    python3 -B predict.py 66 27

The full replay checks file hashes, recomputes the baseline and template data, compiles the four C++ checkers in temporary storage and compares their records with the supplied files. It also verifies the arithmetic partitions, the sign and minimum-error claims, three boundary walks in Python and one additional direct simulation beyond the finite box on each of the 32 exterior progressions. The faster `python3 -B replay.py --records` checks stored results and arithmetic only. The predictor uses integer arithmetic and the supplied tables. It is not a verifier.

* `Finite.csv` and `Strips.csv` describe the proposed region. The latter’s `boards` field counts the contact boards for that representative.
* `Outside.csv` and `Exterior.csv` describe its complement. The latter gives the parameters, increments, delay and increment, drift, onset pose, position increment, forward clearance, stopping time after contact and number of candidate strips. Heading codes 0, 1, 2 and 3 mean north, east, south and west.
* In `cuts.txt` each header contains the extra mark’s coordinates, $w$, type (1 for increasing $H$, 2 for increasing $L$), post-contact stopping time and strip count. Each following row gives the axis, sign, transverse slope, two open bounds, interval start, width, two components of the unit copy direction, two components of the near velocity, and multiplicity. The transverse value is the other coordinate minus the slope times the selected coordinate, evaluated before applying the axis sign.
* `stress.csv` and `boundary.txt` contain the additional cross-checks. `baseline/` includes the earlier turn-word argument, programs and receipts. Historical notes there refer to other parts of the project. All inputs needed here are included.

## Attribution and limits

The prior methods are from Payden Miller’s Langton’s ant project with OpenAI Codex. The idea to test the smaller limits comes from the December 29 GitHub report by Naskręcki’s agent. For the exterior, 32 entries from Boersma’s family list at commit `88174d49d1708a71b88eaecfc7da3272fc332890` supplied search parameters. We instrumented his `far.cpp` locally to export proposed strip locations, shifts and multiplicities, retaining only positive multiplicities. The proof uses these numerical witnesses, with a new verifier. It requires neither the search implementation nor an assumption that its output is sound. The thresholds describe this particular exact onset law. They do not settle minimum seed size for plane coverage.
