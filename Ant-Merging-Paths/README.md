# Exactly when two Langton’s ants merge onto the same path

**Payden Miller · Independent researcher · 29 December 2026**

Payden Miller initiated the research. OpenAI Codex developed the argument, wrote the code and ran the checks. This is a computer-assisted proof with a partial Lean 4.37.1 formalization. Independent review of this result is pending.

## Result

Moving a single starting square 16 spaces east can make the ant reach that square 128 moves later and enter the same highway 560 moves earlier. There is a precise point before the highway at which the two paths become identical after shifting the clocks. We prove the exact point for every admissible eastward move of $16d$ spaces, and classify which pairs in the specified region have a common future up to a shift in time.

A **pose** is the ant’s position and incoming heading just before a read. The time is the number of moves already completed. From the origin facing north, turn right on white and left on black, flip the square and move one step. East and north are positive. The eleven fixed black squares are

```text
(-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
(-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)
```

Set $L=30+4a$ with $a$ a nonnegative integer and take odd $H\ge29$. Write $n=L+H$. The twelfth black square is $q=(4L-1,-4n-24)$. Every other square starts white. Denote the pose at time $t$ by $P_{L,H}(t)$.

An onset is the earliest time from which every pose repeats 104 moves later with the same heading and one fixed diagonal translation $(\pm2,\pm2)$. Use the clocks

$$
\begin{aligned}
C(L,H)&=256n^2+3064n+32L+8729,\\
A(L,H)&=C(L,H)+3602L+3774H+149006,\\
M(L)&=38L+1604.
\end{aligned}
$$

Here $C$ is the first read of $q$ and $A$ is the onset with translation $(-2,-2)$. Sections 1–6 below and the accompanying programs recheck these facts from the [previous threshold proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/42cfa7e265d4ce496cc93ca6660495abd1797ee7/Ant-30-29). Only its positive region is needed.

### Theorem 1 · Sharp merger time

Take any integer $d\ge1$ such that $H-4d\ge29$. Compare the western start $(L,H)$ with the eastern start $(L+4d,H-4d)$. The marks are on the same row. With $A=A(L,H)$ and $U=A-M(L)$, the first common pose of the permanent agreement is

$$
P_{L,H}(U)=P_{L+4d,H-4d}(U-560d)
=(-4L-53,-4n-22,\mathrm{east}).
$$

For **every** integer $s\ge0$,

$$
P_{L,H}(U+s)=P_{L+4d,H-4d}(U-560d+s).
$$

One step earlier both ants are at $(-4L-54,-4n-22)$. The western ant faces south and the eastern ant faces north. Thus this is the earliest uninterrupted agreement of poses for that shift. If one compares only positions, agreement begins one step earlier, since the opposite incoming headings put the two ants at distinct sites two steps before the pose merger.

The eastern first read is $128d$ moves later. Its onset is $560d$ moves earlier. The merger is exactly $M(L)$ moves before **each** onset on its own clock.

### Theorem 2 · Classification and multiplicity

Within the specified region, two walks eventually agree in absolute position and heading after a constant integer shift of time **if and only if** they have the same $n$. The shift is unique and equals the difference of their onset times.

Consequently each odd $n\ge59$ gives a class of exactly

$$
1+\left\lfloor (n-59)/4\right\rfloor
$$

distinct twelve-square boards in this region. For any $m\ge1$, choose $n=59+4(m-1)$ and $L=30,34,\ldots,30+4(m-1)$. All $m$ paths coincide from 2,744 moves before their respective onsets. Successive clocks differ by 560 moves. There is no spatial translation in the comparison.

### A concrete pair

For $(L,H,d)=(30,33,1)$ the two marks are $(119,-276)$ and $(135,-276)$.

| Event | Western clock | Eastern clock |
|---|---:|---:|
| First read of the added mark | 1,218,785 | 1,218,913 |
| Same site, opposite headings | 1,597,648 | 1,597,088 |
| First permanent agreement of poses | 1,597,649 | 1,597,089 |
| Highway onset | 1,600,393 | 1,599,833 |

Both reach $(-173,-274)$ facing east at the merger. The preceding site $(-174,-274)$ was black for the western ant, which turned left, and white for the eastern ant, which turned right. Those flips leave different colors. An aligned return to that site would force different turns, so the two ants never visit that site again after the merger. This argument works for every pair. Their boards remain distinct even though all subsequent poses, reads and turns coincide with the indicated shift.

## Proof in brief

Time measured **backward** from onset exposes a common sequence of poses. In coordinates $(x,y+4n)$, let $r$ count moves before onset, so negative $r$ lies in the highway. The central lemma proved below gives a universal list $W(r)$ with the following properties.

* Each walk follows $W(r)$ for every $r\le M(L)$.
* At $r=M(L)+1$ it occupies the position in $W$ but faces south instead of north.
* For every $r\ge1374$, $W(r+76)$ is $W(r)$ translated eight units west with heading unchanged. This part describes the template, and each walk uses only its specified portion.

The finite calculations identify the list. The proof for arbitrary $L,H$ checks how the ant visits a widening strip, including two short excursions at its boundaries. Sections 7–9 contain the new argument. Section 10 derives the two theorems. Replay instructions and the limits of formal verification follow the proof.

## Proof from the ant rules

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

Each case separately determines its active indices. The two starting heights 127 and 129 cover both odd classes modulo four. The verifier compares the sets of cases to the table, including the seams.

`Finite.cpp` follows the unmodified path once, checks the first visit with a visited-site mask, copies the full board at contact and simulates each branch. For every pair it checks the predicted pose, permanence and the failure one step earlier using section 6. Its 1,551 distinct pairs include all 1,421 cases in the finite rectangle, all 109 strip representatives, and 21 more checks on and beyond the seams.

`Strips.cpp` handles the three infinite regions. Its function `setup` replays the eleven-mark walk from time zero and saves the needed odd double-lap states from 157 through 411. The function `sample` restores one, follows the partial lap and adds the extra mark. Sections 3–6 give the induction behind the 109 finite certificates.

### 3. Inserting strips without merging sites

For a representative take the footprint to be all black sites at contact together with every position through the terminal pose of the recorded walk. The function `tag` assigns each footprint point $z$ two integer vectors $A,B$ (local notation for shifts in sections 3–4) and, if copied, one strip type and direction $D$. Its images are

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

Group consecutive crossing events referring to the same strip tag, keeping the intervening paths. The first and last positions of the walk are ordinary. Each group is delimited just outside its first entry and final exit. Between groups the walk is translated rigidly. The extra cut in section 8 splits the crossing lists at an ordinary site and checks both parts separately. Each group begins and ends on ordinary sites, and a constant ordinary tag between two crossings of the group fixes which side it occupies. For that group, record each crossing by departure position and step direction. Translate the far records back one width along the strip direction. The two lists must agree **in order**, including orientation.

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

### 7. A single list of poses before and after onset

Normalize the position by adding $4n$ to its vertical coordinate. Let $r=A-t$. Denote by $\tau_{u,v}$ translation by $(u,v)$ with unchanged heading. We construct a list $W$ independent of the board parameters. Its origin is $W(0)=(-11,-38,\mathrm{west})$.

The witness `Trace.hpp` gives the incoming headings for $-104\le r\le1449$ in increasing order of $r$. The heading at $r$ is the direction of the step **into** the corresponding site. Thus if $e_r$ is that unit vector and $z_r$ the position, then $z_{r+1}=z_r-e_r$. This reconstructs the entire finite list from $z_0$. The last 76 headings, starting at $r=1374$, give a displacement of $(-8,0)$ in reverse order. The code checks that displacement and defines the extension by

$$
W(r+76)=\tau_{-8,0}W(r) \qquad (r\ge1374).
$$

In the other direction take $W(r-104)=\tau_{-2,-2}W(r)$ for $r\le0$. The overlapping endpoint agrees by the direct and strip checks. The list is a proposed witness. The walk is simulated using cell colors, without reading these headings to choose the next step.

Define $V_L(r)$ for $r\le M(L)+1$ to be $W(r)$ except that the heading at the largest index is replaced by south. Our claim is

$$
P_{L,H}(A-r)=\tau_{0,-4n}V_L(r)
\quad\text{for every }r\le M(L)+1. \tag{1}
$$

For every direct case `Finite.cpp` compares every pose for $-104\le r\le M(L)+1$ to the claimed list. It checks both the forward-ray criterion and the preceding failure of translation. This proves (1) down to arbitrarily negative $r$. It also checks each of the 109 base walks separately. In `Strips.cpp`, `suffix` repeats the comparisons on all base walks and checks the tags of those poses. We now justify the extension from the bases to the infinite regions.

### 8. The prefix ends at a controlled site

At a representative $(l,h)$, cut the walk just before the read with reverse index $M(l)+1$. Its forward time from first contact is $F(l,h)-M(l)-1$, where $F=A-C$. The cut site is ordinary. In `pump(split)` we require the two ordered crossing lists to balance at this cut even if the same strip tag occurs on both sides. Thus section 5 applies to the prefix separately. The read at the cut belongs to the suffix only.

The prefix contains 14,256 reads of type 0 when $i$ is active and 15,096 of type 1 when $j$ is active. Its enlargement ends at the image of the cut with unchanged incoming heading. The new time from contact is

$$
F(l,h)-M(l)-1+14256i+15096j = F(L,H)-M(L)-1.
$$

The equality uses $L=l+4i$, $H=h+4j$ and $M(l+4i)=M(l)+152i$. All prefix visits to a suffix site have been made in the required order at each image, by sections 3–5. Thus its color before the first suffix visit is known even when that site has already been read many times.

For $i$ frozen, the whole suffix has the ordinary translation $(0,-16j)$, so normalization removes the shift. For active $i$ we have $l=146$, $M(l)=7152$. Vertical shifts are exactly $-16(i+j)$ throughout the suffix. The only remaining change is horizontal.

### 9. Enlarging the shared approach

The following table is checked in `suffix` on every representative with active $i$, for all indices from $-104$ through 7153. The ordinary tag check through the terminal pose in `certify` extends the first row through the rest of the recorded future. Each copy index $k$ means a horizontal translation of $-16k$. The copied strip has width 16, direction west and signed level 292.

| Kind of site | Representative reverse indices $r$ | Allowed $k$ |
|---|---|---|
| Near ordinary | $r\le3872$ or $3875\le r\le3876$ | $0$ |
| Copied strip | $3873$–$3874$, $3877$–$4024$, $4027$–$4028$ | $0,\ldots,i$ |
| Far ordinary | $4025$–$4026$ or $4029$–$7153$ | $i$ |

There are $2+148+2=152$ strip reads. They do not form a contiguous interval. Assign each occurrence in the table to the enlarged reverse index

$$
u=r+152k. \tag{2}
$$

**Every index appears exactly once.** Indices through 3872 stay fixed, and those from $4029+152i$ on come from the translated far interval, ending at $7153+152i=M(L)+1$. In the intervening range write $u=3873+152a+b$ with $0\le b<152$. There are $i+1$ full blocks $a=0,\ldots,i$ and the first four positions of block $i+1$.

* In a full block, $b=0,1$ and $4\le b<152$ use $r=3873+b,\ k=a$.
* For $b=2,3$ the first block uses the near sites $r=3875,3876$. Every subsequent block, including the partial one, uses $r=4025+b,\ k=a-1$.
* The two remaining positions $b=0,1$ of the partial block use the far sites $r=4025,4026$ with $k=i$.

These disjoint rules invert (2), including $i=0$. If the recorded walk ends at a finite negative reverse index, the restriction at that end simply drops some fixed near positions. The map preserves the order of all visits to each image, since one tag and one copy index apply to every visit there. Injectivity in section 3 rules out interference from another site.

**Every step has the required pose and turn.** Whenever $k>0$, both $r$ and $r-1$ exceed 1374. Two 76-step repeats translate a pose 16 units west. Hence

$$
V_L(r+152k)=\tau_{-16k,0}V_{146}(r),\qquad
W(r+152k-1)=\tau_{-16k,0}W(r-1).
$$

The exceptional south heading is preserved because the largest old index maps to the largest new index and no other occurrence does. For $k=0$ the same identities follow directly, including $i=0$. The second identity concerns the destination of the forward step. It continues to hold at a seam where the next visit is assigned to a different copy. For the final recorded pose we need only the first identity.

Together these facts give a walk starting at the prefix endpoint with the required heading. At each image, the color after the prefix agrees with the old one and the sequence of suffix visits has the same order. Induction in forward time therefore gives the same input color, turn and step at each corresponding occurrence. The list is the actual walk. At and beyond the highway the final ordinary translation and the forward-ray argument in section 6 give permanence. This proves (1) for all allowed parameters.

### 10. Exact merger, unique shift and the converse

The two starts in Theorem 1 have the same $n$. Write $A'$ for the eastern onset. Direct subtraction gives

$$
C'-C=128d,\qquad A'-A=128d+(3602-3774)4d=-560d.
$$

Moreover $M(L+4d)=M(L)+152d$. Thus for every $r\le M(L)$ both normalized lists equal $W(r)$, and the same vertical correction returns them to identical physical positions. The western time $A-r$ corresponds to the eastern time $A-r-560d$.

For $L=30+4a$ we have $M(L)=2744+152a$. The trace gives $W(2744)=(-173,-22,\mathrm{east})$ and $W(2745)=(-174,-22,\mathrm{north})$. Translating these two poses west by $16a$ gives the coordinates in the theorem. The first walk has the exceptional south heading at $M(L)+1$ while the other still follows $W$. This proves sharpness even if isolated matches occurred earlier.

For the converse let $A_1,A_2$ be the onsets and $n_1,n_2$ the row parameters. Suppose the first pose at time $t$ equals the second at time $t-\lambda$ for all large $t$. Put $b=A_1-A_2-\lambda$. For all sufficiently negative $r=A_1-t$, the horizontal coordinate function $x$ of $W$ then satisfies $x(r)=x(r-b)$. If $b$ is negative, shift the argument to obtain the same eventual equality with $|b|$. Iterating 104 times gives $x(r)=x(r-104|b|)$. But highway translation gives $x(r-104|b|)=x(r)-2|b|$. Thus $b=0$. Equal vertical coordinates now force $n_1=n_2$ by (1). Conversely, equal $n$ gives eventual agreement with this lag by (1).

Counting $L=30+4a$ with $L\le n-29$ proves the stated size of each class. This is a classification within the specified congruences and thresholds only. It does not assert that other starting configurations cannot join these paths.


## Reproduction

Unpack the archive, enter `Ant-Merging-Paths` and use Python 3.9 or later with a C++17 compiler. No network, external libraries or earlier project files are needed. Set `CXX` to a compiler executable if necessary. To reproduce all trajectory checks and the saved Lean audit, use Lean 4.37.1 with Std, setting `LEAN` to the executable if it is absent from the search path.

```sh
python3 -B replay.py --lean
```

The command checks file hashes and the parameter partition, regenerates the baseline results, verifies the first-contact hypotheses, builds the three C++ programs with assertions enabled in temporary storage, compares all three regenerated tables with the originals, and runs Lean with warnings treated as errors. It requires eight dependency reports listing only `propext`, `Classical.choice` and `Quot.sound`.

* `python3 -B replay.py` runs the computational proof without the Lean audit.
* `python3 -B replay.py --records` checks stored results and arithmetic only. This skips trajectory verification.
* `python3 -B predict.py 30 33 1` evaluates the formulas for the example. The arguments are $L,H,d$, and $d$ defaults to one.

`Pairs.cpp` is a separate finite cross-check. It starts each pair with all twelve squares already present and uses vector headings. It aligns the two clocks, records the last unequal pose and the last failure of the highway relation, and continues for twelve highway periods after the predicted onset. The twelve examples in `Pairs.csv` include $(30,365,84)$ with a separation of 1,344 squares and a time shift of 47,040 moves. The infinite argument rests on the ordering, color, translation and coverage proofs above.

### What Lean checks

`Merge.lean` formalizes the following mathematical implications. Times are integers, and one may extend a physical walk arbitrarily to negative times. All observations used by (1) occur after first contact.

| Declaration in namespace `Merge` | Content |
|---|---|
| `bounds`, `cover`, `unique`, `order` | Equation (2) has the specified range, covers it exactly once and preserves visit order for fixed $k$. |
| `copyPose` | A periodic template gives the translated current pose and the correct next pose, including the exceptional heading at the cut. |
| `clocks` | The first-read, onset and span expressions have the claimed differences. |
| `exactMerge` | From (1), the 76-step translation and two anchor poses, the first permanent agreement has the stated time, location and heading, with the preceding mismatch. |
| `classification` | From (1) and the horizontal highway drift, eventual pose agreement after a time shift is equivalent to equal $n$ and the unique stated shift. |

The predicate `follows` in Lean is equation (1). The passage from the ant rules to `follows` uses the mathematical proof and the Python and C++ checks. Lean does not run those checkers or formalize the complete dynamics here. The two clock functions are arithmetic expressions in Lean. Interpreting them as first contact and earliest highway onset uses sections 1–6. No assumptions about the exterior of the threshold region or its 32 progressions enter this proof.

### Provenance

Sections 1–6 and the underlying positive certificates are adapted from the [family 124 threshold package](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/42cfa7e265d4ce496cc93ca6660495abd1797ee7/Ant-30-29). The baseline directory retains its original notes, which refer to other projects. All files required here are included. The smaller thresholds were suggested by a finite test from [Bartosz Naskręcki’s agent](https://github.com/nasqret/langton/issues/1#issuecomment-8198862020). Its [subsequent checks](https://github.com/nasqret/langton/issues/1#issuecomment-8204006042) concern the earlier theorem. This merger theorem has separate proof obligations and awaits its own independent review.
