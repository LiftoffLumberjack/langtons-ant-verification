# Four moves apart forever

## No exact synchronization in Langton’s ant family 124

**Payden Miller · Independent researcher**  
December 30, 2026 · Research initiated by Payden Miller. OpenAI Codex developed the argument, wrote the software and ran the checks.

Two ants begin at the origin, facing north. Their boards differ only in where the twelfth black square is placed. One walks for **282,655,750,638** moves, the other for **282,655,750,642**. They reach the same square, facing south, and from those two moments onward every move agrees. Those four moves are the smallest possible gap anywhere in this family.

**Theorem.** Let two distinct admissible boards in family 124 have permanently matching paths after a fixed shift of their clocks. Then the absolute clock difference is at least four moves. Exactly two infinite families of unordered pairs attain four. In particular, the paths never agree at all sufficiently late equal times.

This is a computer-assisted proof using the published family 124 classification. Lean 4.37.1 checks the new arithmetic, including the finite exterior table and all unbounded progression indices. The reduction from the ant dynamics to the clock formulas uses earlier results outside the new Lean proof. Independent review is pending.

| Type of distinct pair | Least absolute shift | All cases of equality |
| --- | ---: | --- |
| Interior and exterior | 4 | The two families in §3 |
| Both exterior | 284 | (82, 15) and (82, 17) only |
| Both interior | 560 | Same sum L + H and the L values differ by 4 |

## 1. What counts as agreement

For positive integers $L\equiv2\pmod4$ and odd $H>0$ put $n=L+H$. A board has the eleven fixed black squares

$$
(-3,-2),\ (-4,-2),\ (-5,-1),\ (-3,1),\ (-9,-6),\ (-8,-7),
$$

$$
(-7,-8),\ (-6,-7),\ (-6,-6),\ (4,1),\ (0,6)
$$

and the extra black square $(4L-1,-4n-24)$. All other squares start white. North increases $y$. The ant turns right on white and left on black, flips the square, then moves one unit. Time counts completed moves. A pose is the absolute position and incoming heading before the next turn.

The **interior** has $L\ge30$ and $H\ge29$. The remaining admissible boards are **exterior**. The word “family” below always means this restricted parameter domain.

Let $P_i(t)$ be the pose on board $i$. For nonnegative integers $a,b$, suppose

$$
P_1(a+j)=P_2(b+j)\quad\text{for every integer } j\ge0.
$$

The signed lag is $\delta=a-b$. We allow no spatial translation. The theorem concerns permanent agreement. It permits temporary meetings, and it does not require the boards to have the same past. It also rules out permanent position agreement alone at equal times, since consecutive positions determine the incoming heading one move later.

### The input from the previous classification

We use the [complete merger classification at f6f1c6e](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/f6f1c6e74155415e8e7437e95e2b81d556c2f075/Ant-Classification), including the [30/29 extension theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-30-29) and [the mixed merger theorem](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/393ce5286150222d47a6e0ace5e668c401a68929/Ant-667). Here is the part needed for the proof.

Each run reaches a translating 104-move highway with drift $(u,v)$, where $|u|=|v|=2$. Its onset is $A=C+T$, where $T$ is the delay after first contact and

$$
C=256n^2+3064n+32L+8729.
$$

Of the 104 rotations of the incoming heading word, take the least in the order E, N, S, W. It is unique and depends, after rotation, only on the drift. Let its starting offset from onset be $i$ and its starting square $(x,y)$. Put

$$
p=x\bmod 2,\qquad q=(x-p)/u,\qquad B=y-vq,
$$

$$
K=(u,v,p,B),\qquad G=A+i-104q.
$$

The path extended periodically in both time directions passes through $(p,B)$ at formal time $G$. The actual run need not have been there at that time.

The previous classification says precisely that two runs can match permanently after shifting their clocks if and only if their keys $K$ are equal. Moreover **the only possible signed lag is $G_1-G_2$**. Indeed, at any sufficiently late aligned occurrence of the least rotation, subtracting whole drift vectors back to horizontal coordinate 0 or 1 gives the same anchor and requires the same number of periods on both sides. Conversely a common anchor and word determine identical future poses at equal offsets from $G$. It therefore suffices to separate the anchor clocks of distinct boards with a common key. Equality of the offsets $G-A$ alone would not synchronize them.

## 2. Two interior boards

The interior key is $(-2,-2,0,-31-4n)$ and the anchor clock is

$$
G=256n^2+6838n+157085-140L.
$$

Equal keys force equal $n$. The lag is $140(L_2-L_1)$, a nonzero multiple of 560. Equality in magnitude occurs precisely for adjacent admissible $L$ values on that row. The pair $(30,33),(34,29)$ realizes this minimum.

## 3. One interior and one exterior board

Order the pair with interior board $(l,n-l)$ first and exterior board $(b,e)$ second. The mixed merger theorem gives two infinite lines with $n=b+e$, and five exceptions. The two line formulas are

$$
\begin{aligned}
e=27,\ b\ge34 &: \quad \delta=534b-140l-26096,\\
e=21,\ b\ge58 &: \quad \delta=6b-140l-194968.
\end{aligned}
$$

Both lags are 4 modulo 8. For the exceptions let $l=30+4a$. Including the offsets between highway onsets and the first match, the lag is $\delta_0-560a$ with the data below.

| Exterior board | Interior row n | δ₀ | Range of a |
| --- | ---: | ---: | ---: |
| (22, 37) | 85 | 679,000 | 0–6 |
| (38, 21) | 59 | −232,236 | 0 |
| (38, 23) | 61 | −35,260 | 0 |
| (50, 21) | 71 | −223,632 | 0–3 |
| (54, 21) | 75 | −197,948 | 0–4 |

None has magnitude at most four. For $e=27$, the bounds $30\le l\le b-2$ and $|\delta|\le4$ force $b=58$ or $62$ after imposing the congruence. The possible lags are then respectively 116 or 12 modulo 560, excluding both signs of four.

For $e=21$, putting $l=30+4a$ gives $6b=199168+560a+\delta$. Divisibility by three forces $a\equiv0\pmod3$ for $\delta=-4$, and $a\equiv2\pmod3$ for $\delta=4$. Substitution yields every solution. For an arbitrary integer $s\ge0$, the two families are

| Signed lag | Interior (L, H) | Exterior (L, H) |
| ---: | --- | --- |
| −4 | (30 + 12s, 33185 + 268s) | (33194 + 280s, 21) |
| +4 | (38 + 12s, 33365 + 268s) | (33382 + 280s, 21) |

Every displayed pair satisfies both the row and domain conditions. In each case the earlier theorem puts the first match 667 moves before both onsets. At $s=0$ in the first line, the common pose is $(−13,−132891)$ facing south at the two clocks in the opening example. These large clock readings follow from exact formulas.

The earlier mixed theorem already guaranteed that four was attainable. The question left for the global minimum is whether two exterior boards can do better or tie.

## 4. Two exterior boards

The exterior classification partitions the domain into 987 individual boards in $L\le146$, $H\le161$ and 32 disjoint infinite arithmetic progressions after removing overlaps. Index each remaining progression from $k=0$. Along it the first three key components are constant, the anchor height is $B_0+wk$, and

$$
G(k)=G_0+tk+ak^2,\qquad a=256(dL+dH)^2.
$$

Here $dL,dH$ are the increments after imposing admissibility. The contact formula gives the quadratic term. The remaining terms are affine since the word and drift are fixed, the onset translates by a fixed vector, and the horizontal increment is even. The coefficient calculation in `audit.py` uses the CSV inputs and verifies the resulting polynomial against the published classifier.

### Individual boards and the beginning of each progression

All 32 quadratics increase. The smallest first difference at zero is 178,780, so different indices on the same progression cannot attain a gap of 284 or less. The largest individual-board clock is 10,826,561. The smallest clock at index 16 is 10,830,021. Consequently every individual-board comparison beyond index 15 has gap at least 3,460.

Take the 987 boards together with indices 0 through 15 on each progression. Among these 1,499 starts there are 34,684 unordered pairs with equal keys. Exact comparison gives a unique smallest gap of 284. The next gap is 684. The minimizing records are

| Board | Key | G |
| --- | --- | ---: |
| (82, 15) | (−2, 2, 1, −6) | 3,174,625 |
| (82, 17) | (−2, 2, 1, −6) | 3,174,341 |

Their first permanent match is at moves **3,196,768** and **3,196,484** at $(−424,420)$ facing north. The anchor clocks are a convenient comparison tool, distinct from these first-match times.

### Distinct progressions, with both indices unbounded

Of the 496 unordered pairs, reject unequal drift or parity, disjoint ranges of anchor heights, and incompatible residues of the two height sequences modulo the gcd of their steps. For two constant heights require equality. This leaves 15 candidates. Even if a candidate has no common key at some indices, the bound below covers those indices too.

Complete the square after multiplying by $D^2$, with $D=192$. For each of the 32 records set

$$
s=16D(dL+dH),\qquad x=\frac{D^2t}{2s},\qquad c=D^2G_0-x^2.
$$

The table checks that $s,x$ are positive integers and that

$$
D^2G(k)=(x+sk)^2+c.
$$

Consider two progressions $i,j$ at arbitrary nonnegative indices $k,r$. Write $X=x_i+s_i k$, $Y=x_j+s_j r$, $m=\gcd(s_i,s_j)$ and $d=(x_i-x_j)\bmod m$. Every candidate has $0<d<m$. Thus $X=Y$ is impossible. If $X>Y$, then $X-Y\ge d$ and

$$
D^2(G_i(k)-G_j(r))\ge d(x_i+x_j)+c_i-c_j.
$$

If $Y>X$, then $Y-X\ge m-d$ and

$$
D^2(G_j(r)-G_i(k))\ge (m-d)(x_i+x_j)+c_j-c_i.
$$

All 30 directional bounds are positive. After division by $D^2$ the smallest is $65923/3$, so distinct candidate progressions are separated by at least 21,975 integer moves. The weakest bound comes from the progressions beginning at $(10,163)$ and $(150,19)$ with $m=6144$ and $d=3790$. The complete rational bounds are in `bounds.csv`. This argument has no cutoff on either index.

Combining the finite and unbounded cases proves the sharp exterior bound of 284 with its unique minimizing pair. Together with §§2–3 it proves the theorem. **∎**

## 5. Verification and scope

Extract `Ant-Clock-Gap.zip` and run the following command inside its `Ant-Clock-Gap` directory, with Python 3.9 or newer, Node.js and Lean 4.37.1 available. The package uses the standard libraries only. Set the environment variable `LEAN` to an absolute path if using a standalone toolchain.

```sh
python3 -B replay.py
```

The replay checks the published finite ant computations, reconstructs the new arithmetic tables from the two CSVs, compares all coefficients with the earlier classifier, and compiles five Lean files in an empty temporary directory. It prints the proof dependencies. For the arithmetic checks alone run `python3 -B audit.py`.

| File | What it verifies |
| --- | --- |
| `Mixed.lean` | Interior and mixed lag formulas, lower bounds and both directions of the four-move equality criterion |
| `Exterior.lean` | General gap inequalities for infinite progressions and the reduction to finite checks |
| `Tables.lean` | Exact integer data for 987 points and 32 progressions, reconstructed by `audit.py` |
| `Ordered.lean` | A membership-preserving sort and a proof that adjacent comparisons suffice for every finite pair |
| `Result.lean` | Kernel evaluation of certificates, the sharp exterior theorem, `Gap.no_sync`, `Gap.only_four` and `Gap.realize_four` |

The finite comparison is checked in two ways. Python directly enumerates equal-key pairs. Lean orders the points by an integer function of their key and then by clock. A collision of the integer labels could only require extra checks. Lean proves that the ordered list retains every input and that adjacent inequalities imply the all-pairs bound. It checks the certificates by kernel reduction without a native decision oracle. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

**Scope of the formal result.** The predicate `Gap.Classified` describes the three possible forms of a lag for distinct boards in the clock model. Lean proves the arithmetic implication and the equality cases. The correspondence between this model and actual ant runs uses the earlier computer-assisted merger and extension proofs. The packaged replay includes the six files from the classification commit and the earlier `Exterior.csv` and `Other.csv` tables. It does not rerun all earlier strip proofs or formalize the full trajectory reduction in Lean. No conclusion is claimed for other Langton’s ant families.
