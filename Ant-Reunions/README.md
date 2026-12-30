# Fourteen meetings in 104 moves

## The exact reunion counts for Langton’s ant family 124

**Payden Miller · Independent researcher**  
December 30, 2026 · Payden Miller initiated the research. OpenAI Codex developed the argument, wrote the code and ran the checks. Independent review is pending.

At move **10,582,673**, two ants on separate boards are at $(-15,-794)$ facing east. Both turn south. One move later they are together at $(-15,-795)$. Then they part. The same two matches happen every 104 moves, two squares farther west and south each time. No adjustment of their clocks will ever make their entire future paths agree.

This is the **only unordered pair in family 124** with infinitely many simultaneous pose matches and no permanent agreement under any fixed time shift. The boards are $(86,103)$ and $(166,21)$. They illustrate one of the two conclusions of this note. The other is a sharp frequency bound.

### The theorem

For two distinct admissible boards, let $F$ count times of equal **position and incoming heading at the same absolute move number** in any sufficiently late block of 104 consecutive times. Each integer time counts separately, including consecutive matches. No spatial translation or clock adjustment is allowed when measuring $F$.

1. The count stabilizes. Its exact set of values is $\{0,1,2,3,4,8,9,14\}$. Every value occurs for infinitely many unordered pairs.
2. **The sharp maximum is 14**. The corresponding limiting frequency is $14/104=7/52$, about $13.46\%$. The two rows below give all maximizing pairs, up to exchange, for every integer $s\ge0$.
3. Every positive count comes from one interior and one exterior board, both moving southwest. Except for the pair in the opening example, every such pair eventually follows one common path with a fixed time shift.

| Interior $(L,H)$ | Exterior $(L,H)$ | Interior clock minus exterior clock at aligned poses |
| --- | --- | ---: |
| $(30+12s,\ 33185+268s)$ | $(33194+280s,\ 21)$ | $-4$ |
| $(38+12s,\ 33365+268s)$ | $(33382+280s,\ 21)$ | $+4$ |

The two maximizing families are exactly the minimizers from the [four-move clock gap theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/007f9f0a973d37d15db5fa9b32522b81868c4032/Ant-Clock-Gap). A small lag alone does not give this conclusion. Two different paths could, in principle, meet more frequently. Aligning the four highway shapes without checking whether actual boards produce those alignments permits as many as 17 matches, apart from identical alignments.

In the first row at $s=0$, the two highway onsets are moves **282,655,751,305** and **282,655,751,309**. Relative to the later onset the matching offsets are

$$
8,\ 17,\ 23,\ 31,\ 37,\ 41,\ 49,\ 53,\ 59,\ 64,\ 68,\ 74,\ 84,\ 92.
$$

The first is at $(-13,-132900)$ facing east. The ants occupy a common square at 28 of the 104 times in this example. At 14 of those times their headings agree too. The large clocks come from exact extension formulas. The opening example was also simulated directly from move zero.

## 1. Scope and prior input

Take $L,H>0$ with $L\equiv2\pmod 4$ and $H$ odd. Write $n=L+H$. Start at $(0,0)$ facing north, with positive $y$ northward. Start with the eleven black squares

$$
(-3,-2),\ (-4,-2),\ (-5,-1),\ (-3,1),\ (-9,-6),\ (-8,-7),
$$

$$
(-7,-8),\ (-6,-7),\ (-6,-6),\ (4,1),\ (0,6)
$$

and the twelfth square $(4L-1,-4n-24)$ black. All other squares start white. Turn right on white and left on black, flip the current square, and advance one unit. Time $t$ counts completed moves. Each board evolves independently. An equal pose does not force the next turns to agree since the two board colors there can differ.

The **interior** is $L\ge30,\ H\ge29$. All remaining admissible boards are **exterior**. The [published classification](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/f6f1c6e74155415e8e7437e95e2b81d556c2f075/Ant-Classification), using the earlier [extension theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-30-29), supplies these inputs.

- Every run eventually follows a 104-move translating highway with drift $(u,v)$, where $u,v\in\{-2,2\}$. There is one canonical incoming heading word $W$ per drift, obtained by taking the least rotation under $E<N<S<W$.
- The canonical anchor has coordinates $(p,B)$ with $p\in\{0,1\}$, and formal clock $G$. If the canonical rotation begins at offset $i$ from highway onset $A$, at $(x,y)$, put $p=x\bmod 2$, $r=(x-p)/u$, $B=y-rv$ and $G=A+i-104r$. This clock can precede onset. The key $(u,v,p,B)$ agrees for two runs exactly when a fixed clock shift makes the paths agree forever from some point onward.
- The interior has drift $(-2,-2)$, $p=0$, and
  $$
  B_I(n)=-31-4n,\qquad G_I(n,L)=256n^2+6838n+157085-140L.
  $$
- The exterior consists of 987 points inside $L\le146,\ H\le161$, then 32 disjoint arithmetic progressions after trimming overlaps and imposing admissibility. Along each, $u,v,p$ are fixed, $B$ is affine, and $G$ is quadratic in the index. The archived tables give every coefficient.

This is a computer-assisted result conditional on those previous trajectory results. The new proof works entirely with their canonical highway records.

## 2. From positions to a finite counting problem

Write $P_0=(0,0)$ and $P_i=P_{i-1}+\operatorname{step}(W_i)$ for $1\le i<104$. The displacement from phase $i-1$ into phase $i$ uses the incoming heading **at phase $i$**. For any time after onset, write $t-G=104q+i$ with $0\le i<104$. The position and heading are

$$
(p,B)+q(u,v)+P_i,\qquad W_i.
$$

Different drifts permit at most one match per residue of absolute time modulo 104, since the relative displacement changes by a fixed nonzero vector from block to block. Their eventual count is zero. For equal drifts the relative pose repeats every 104 moves, starting at the later onset. The count is then the same for every window of length 104.

For equal drift write $\alpha=p_2-p_1$, $d=B_2-B_1$, $\delta=G_2-G_1$. Enumerate all phase pairs $i,j$ of matching heading. The number $m=q_2-q_1$ must satisfy

$$
m=\frac{P_i^x-P_j^x-\alpha}{u},\qquad
d=P_i^y-P_j^y-mv,\qquad
\delta=i-j-104m.
$$

For each $\alpha=-1,0,1$, discard a nonintegral $m$ and count the resulting triples $(\alpha,d,\delta)$ with multiplicity. For fixed $\delta$ and $i$, the second phase $j$ is unique, so this counts times exactly. Conversely the displayed equations give a match every period once both runs are on their highways. Each drift gives 1,169 distinct supported triples. The identity triple gives 104 matches.

**Necessary bounds for even one match** are $|d|\le9$ and $|\delta|\le446$. The complete finite check comes from the four words alone. Lean separately compares the poses directly at every phase and proves that the count covers arbitrary windows.

Two interior rows have $d$ a multiple of 8. The bounds allow only the same row or rows two apart. The latter have clock separation at least

$$
G_I(n+2,n+2-29)-G_I(n,30)=884n+22680\ge74836.
$$

On one row distinct admissible $L$ differ by at least four and the gap is at least 560. Thus **two distinct interior boards have zero eventual matches**.

## 3. Every positive mixed pair

Order a mixed pair with interior board $(l,n-l)$ first and exterior board $(b,e)$ second. Use $g=G_I-G_E=-\delta$, keeping $d=B_E-B_I$.

The following list is exhaustive. Outside it $F=0$.

| Interior | Exterior | $d$ | $g$ | $F$ |
| --- | --- | ---: | ---: | ---: |
| $(34,51)$ | $(58,27)$ | 0 | 116 | 1 |
| $(50,39)$ | $(62,27)$ | 0 | 12 | 9 |
| $(86,103)$ | $(166,21)$ | 8 | 176 | 2 |
| $(l,b+21-l)$ | $(b,21)$, $b\ge150$ | 0 | $6b-140l-194968$ | By the table below |

On the last line use only admissible interior and exterior parameters. The following table gives the count for every lag there. An omitted lag gives zero.

| $F$ | Absolute clock gap $\lvert g\rvert$ |
| ---: | --- |
| 14 | 4 |
| 9 | 12 |
| 8 | 92 |
| 4 | 100, 124 |
| 3 | 20, 68, 76, 84, 132 |
| 2 | 28, 44, 60, 108, 140, 252 |
| 1 | 116, 244 |

### Proof of the list

Only the southwest exterior records need checking. For any such record and each integer $-9\le d\le9$, the only possible interior row is $n=(d-31-B_E)/4$. Test odd integral $n\ge59$ and $l=30,34,\ldots\le n-29$. Among the finite exterior records, only the first two rows of the mixed table and $(38,47)$ with $(58,27)$ survive both bounds. For the latter, $g=-444$ and the direct phase comparison gives zero.

The four southwest progressions all have $p=0$. Index them by $k\ge0$. The progression starting at $(150,25)$ has $B_E=69$, too far from every interior anchor. For the others substitute $n=(d-31-B_E)/4$ in the clock formula and bound $g$ by using $30\le l\le n-29$. The full list of possible differences and bounds follows.

| Exterior board | $d$ | Bound or exact value for $g$ |
| --- | ---: | --- |
| $(26,167+8k)$ | $-4$ | $\le-360408-12440k$ |
| same | $4$ | $\le-150124-4248k$ |
| $(150+4k,27)$ | $-8$ | $\le-144096-1960k$ |
| same | $0$ | $\ge33284+1576k$ |
| same | $8$ | $\ge228952+5672k$ |
| $(150+4k,21)$ | $-8$ | $\le-386024-4072k$ |
| same | $0$ | $-198268+24k-560a$ |
| same | $8$ | $-8464+4120k-560a$ |

Here $l=30+4a$. Only the final two rows survive. For $d=8$, the bounds $-24424+3560k\le g\le-8464+4120k$ force $2\le k\le6$. The seven possible triples $(k,l,g)$ are

$$
(2,30,-224),\ (3,58,-24),\ (4,86,176),\ (4,90,-384),
$$

$$
(5,114,376),\ (5,118,-184),\ (6,146,16).
$$

The geometric counts are $0,0,2,0,0,0,0$. The surviving pair has unequal anchor heights, hence no fixed time shift ever makes the paths agree permanently.

For $d=0$, the row is $n=b+21$ and $g\equiv4\pmod8$. Evaluating the phase comparison at $\alpha=0$, $d=0$, $\delta=-g$ gives the absolute-gap table. Interchanging paths reverses the sign of $g$ and preserves the count. Every lag $g\equiv4\pmod8$ occurs infinitely often. In fact the required equation is

$$
3k-70a=(g-4)/8+24784.
$$

If the right side is $z$, take $k=70w-23z$ and $a=3w-z$. For any integer $w\ge |z|$, one has $0\le a\le k$, sufficient for admissibility. Increasing $w$ gives infinitely many distinct pairs. This also realizes zero, for example at $g=36$.

The maximum requires $g=\pm4$. Solving $6b=199168+560a+g$ forces $a\equiv0\pmod3$ at $g=-4$ and $a\equiv2\pmod3$ at $g=4$. Substituting $a=3s$ or $3s+2$ gives exactly the two maximizing families at the beginning of the note.

## 4. Why two exterior boards cannot contribute

A clock or position comparison must allow unequal anchors. Restricting to pairs known to merge would miss the phenomenon in the opening example. Here is the exhaustive argument.

### A finite point versus any exterior board

The 987 finite clocks are at most 10,826,561. Each of the 32 progressions has increasing clock and the smallest clock at index 16 is 10,830,021. Thus the first 16 terms of each progression suffice when at least one board is a finite point. Among those comparisons, exactly four pairs of equal drift pass both bounds. They are the first four rows of the last table below.

### Two progression indices, with no upper limit

On one progression the clock rises by at least 178,780 per term. For distinct progressions, 137 of 496 pairs have equal drift. Reject a pair if the two affine anchor heights start more than nine apart and the separation cannot decrease under independent increases of the indices. This leaves 47 pairs.

For a progression write $G(k)=G_0+tk+Ak^2$ with $A=256(\Delta L+\Delta H)^2$. Put $D=192$, $s=16D(\Delta L+\Delta H)$, $x=D^2t/(2s)$ and $c=D^2G_0-x^2$. The tables check $x,s$ are positive integers and

$$
D^2 G(k)=(x+sk)^2+c.
$$

For the two progressions write $X=x_1+s_1k$, $Y=x_2+s_2j$, $m=\gcd(s_1,s_2)$ and $h=(x_1-x_2)\bmod m$. Then $r=X-Y\equiv h\pmod m$ and

$$
D^2(G_1-G_2)=r(X+Y)+c_1-c_2.
$$

Since $X+Y\ge x_1+x_2$, the clock bound forces $r$ into the integer interval

$$
-\max\left(0,\left\lfloor\frac{446D^2+c_1-c_2}{x_1+x_2}\right\rfloor\right)
\le r\le
\max\left(0,\left\lfloor\frac{446D^2+c_2-c_1}{x_1+x_2}\right\rfloor\right).
$$

For every one of the 47 pairs the width is less than $m$ and $h\ne0$. Only seven intervals contain an integer congruent to $h$. For each such $r$, $Y=X-r$ makes the clock difference **linear** in $k$,

$$
D^2\delta=c_2-c_1+r^2-2r(x_1+s_1k).
$$

These are all seven cases, with progression numbers starting at one in the order of the archived table. The indices $k,j$ start at zero after trimming.

| Progressions | $r$ | Index relation | $\delta=G_2-G_1$ |
| --- | ---: | --- | --- |
| 3, 25 | 1120 | $3k-j=0$ | $28102-1120k$ |
| 7, 17 | $-2976$ | $k-j=1$ | $-56132+1984k$ |
| 14, 25 | 1120 | $3k-j=2$ | $29562-1120k$ |
| 22, 25 | 1120 | $3k-j=1$ | $28902-1120k$ |
| 24, 26 | 5349 | $k-2j=2$ | $127744-7132k$ |
| 24, 31 | 5349 | $k-2j=1$ | $127744-7132k$ |
| 27, 28 | $-1863$ | $k-2j=7$ | $-50752+1242k$ |

Four index pairs have $|\delta|\le446$. One fails the anchor-height bound, leaving three pairs. Together with the four finite cases, the only remaining tests are

| First board | Second board | Drift | $(\alpha,d,\delta)$ | Matches |
| --- | --- | --- | --- | ---: |
| $(34,19)$ | $(14,41)$ | SE | $(1,-7,-342)$ | 0 |
| $(6,53)$ | $(54,5)$ | SE | $(0,8,-136)$ | 0 |
| $(66,21)$ | $(26,63)$ | SW | $(0,-4,-84)$ | 0 |
| $(82,15)$ | $(82,17)$ | NW | $(0,0,-284)$ | 0 |
| $(10,317)$ | $(14,313)$ | SE | $(1,-7,102)$ | 0 |
| $(10,319)$ | $(14,315)$ | SE | $(1,-7,442)$ | 0 |
| $(10,321)$ | $(14,317)$ | SE | $(1,-7,-218)$ | 0 |

Every count is zero by the phase test of §2. This eliminates all exterior pairs and proves the theorem. $\square$

## 5. Reproduce the proof

Extract the ZIP. In its Ant-Reunions directory run the following command with Python 3.9 or newer, Node.js and Lean 4.37.1 available.

~~~sh
python3 -B replay.py
~~~

The package works offline once the tools are installed and uses standard libraries. If necessary set the environment variable LEAN to the absolute path of the Lean executable. The build uses a fresh temporary directory. The included replay.log records the checks. Open [Ant-Reunions.html](Ant-Reunions.html) locally to step through five examples, or run the short arithmetic cross-check alone with the following command.

~~~sh
python3 -B audit_reunion.py
~~~

| Component | Role |
| --- | --- |
| Geometry.lean, Semantics.lean, Divergence.lean | Exact pose comparison, arbitrary 104-time windows, and separation of unequal drifts |
| Neighbors.lean, Progressions.lean | Exterior proof by ordered finite comparisons and the two possible signs of $X-Y$ |
| Interior.lean, Cross.lean | Row bounds, the four southwest progressions, and mixed finite cases |
| Meetings.lean, Spectrum.lean, Bridge.lean | Combine all cases, prove the sharp bound and equality families, realize every frequency infinitely often, and prove uniqueness of the nonmerging exception |
| Ant-Clock-Gap directory | Earlier records, proofs, classifier, witness data and replay tools. The new Lean build imports Exterior.lean, Tables.lean and Mixed.lean from here. |
| exterior_check.py, audit_reunion.py | Independent finite enumeration, integer interval method, mixed cases, canonical words and viewer inputs |
| examples.py, check-explorer.js | Compare the original unrotated onset formulas with direct simulations on six boards and test all five examples at 104 offsets each |

The Lean proof checks the new implications in the canonical highway model by kernel reduction. The main theorems use only the standard axioms propext, Classical.choice and Quot.sound. In particular, Reunion.eventual_sharp_bound addresses a moving window in absolute time. Reunion.only_maximizers and Reunion.all_maximizers prove the two directions of the equality classification. Reunion.all_counts gives examples with arbitrarily large exterior parameter. Reunion.unique_exception and Reunion.exception_witness settle the unequal-key case.

**Scope of verification.** The replay checks the 989 earlier finite witnesses and reconstructs the input coefficients from the archived CSVs. The underlying proof that all actual ants in family 124 reach these canonical highways uses the earlier computer-assisted extension theorems. The new Lean development starts at those records. It does not formalize that entire reduction or rerun every preceding strip proof. No claim is made for other starting families or for matches during arbitrary initial transients.

