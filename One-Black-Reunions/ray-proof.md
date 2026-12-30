# A direct certificate for the unbounded single-square starts

The goal is to reduce all possible positions of the one black square to ordinary finite walks and 22 families. The reduction uses the classical Langton rule, starting at $(0,0)$ facing north, with north increasing $y$. A pose at time $t$ is the position and incoming heading after $t$ completed moves. The square under that pose is read at time $t$.

The one-black highway theorem was proved previously, including [Hao Ke’s formal proof](https://github.com/kehao95/langtons-ant-core). The argument below certifies the particular absolute times, positions and incoming headings used in the reunion calculation. It uses its own checks from move zero and a symmetric-difference argument for the unbounded part. Run the following command to regenerate the records from the stated witnesses.

~~~sh
python3 -B ray_certificate.py > rays.csv
~~~

Each row gives a seed square $z$, first contact time, onset time, onset position, highway drift and 104 incoming headings at the start of the period. The last three columns give the increments of onset time and onset position for each unit increase in a nonnegative integer $k$. The black square in that row is $z+kd$, with $d=(-2,-2)$. The first contact time increases by $104k$. The drift and word stay fixed.

## Two read-set facts

Write $U+a$ for a set of cells translated by $a$, and $U\triangle V$ for symmetric difference. A walk toggles just the cells it reads an odd number of times.

1. A walk starting on board $U$ reads a set $S$ over some finite or infinite interval. If $U\triangle V$ misses $S$, then starting at the same pose on $V$ gives exactly that walk over this interval. Induct on the number of steps. The same cells are read, the same turns occur, and identical flips preserve the discrepancy. This works equally after translating the pose and board.
2. A proposed 104-step period has read set $P$, nonzero drift $w$ and unchanged heading. Let $U,V$ be the black cells at its start and end. Check for every $p\in P$ and integer $j\ge0$ that
   $$
   [p+jw\in U]=[p+(j+1)w\in V].
   $$
   These comparisons stop once the $x$-coordinate has passed all black cells and moves farther away. In the frame moving by $w$, both initial boards agree on $S=\bigcup_{j\ge0}(P+jw)$. The second block thus reproduces the first. The flips agree on $S$, and $S+w\subseteq S$, so the same premise holds after shifting the frame again. This proves translation forever. Failure of the translation identity for the pose one move earlier certifies the first onset of this period.

## Which squares matter?

The blank run enters the highway at time 9,977 with drift $d$. Set $T=12,057$, exactly 20 periods later. Let $H$ be the 1,816 distinct cells read at times $0\le t<T$. From times $T$ through $T+103$ the run reads 22 new cells $z$, with distinct labels $(x\bmod 2,x-y)$. This label identifies a line of integer translates by $d$. All cells of $H$ on such a line have $x$ strictly larger than the corresponding head's $x$.

Each of the 104 reads has the form $z-jd$ for one head and $j=0,1,2$. The three multiplicities are 47, 48 and 9. When $j>0$, all cells $z-id$ with $1\le i\le j$ lie in $H$. In period $r$ that read is $z+(r-j)d$. Thus the unbounded new cells are exactly the 22 disjoint rays. If $T+t$ is the first read of $z$, then the first read of $z+kd$ occurs at $T+t+104k$. A board with its black cell anywhere else outside $H$ and the rays follows the blank walk forever. The 1,816 cells of $H$ are the finite part, handled separately.

## A discrepancy independent of depth

Let $B$ be the blank run’s black set at $T$ and $B'$ the corresponding set at $T+104$. Define

$$
\Delta = B'\triangle(B+d).
$$

It has 796 cells, minimum $x+y=-25$ and minimum $x=-21$. The same discrepancy holds between the blank boards at any two times exactly one period apart from $T$ onward. Indeed their next flips differ by translation $d$ and cancel in this comparison.

Fix a ray. Write $C_k$ for the board just before its first contact at depth $k$. The run up to that time is the blank run, with the extra cell still black. Those extra cells are themselves translates, so

$$
C_{k+1}=(C_k+d)\triangle\Delta.
$$

This relation persists between the two runs as long as their reads translate by $d$ and the translated reads miss $\Delta$.

## The 21 ordinary rays

Run the ant from the single head square at $k=0$ and certify the final translating highway by the read-set test. On each of these rays all reads from first contact to the end of that highway's first period satisfy $x+y\le-22$, with one qualification. For the head with contact $T+29$, transient reads exceeding that bound have $x\le-20$. Every final period satisfies the sum bound, with drift of nonpositive coordinate sum. Hence these bounds cover the entire infinite walk after contact.

Every positive translate by $d$ of those reads lies below the minimum $x+y$ of $\Delta$ or to the left of its minimum $x$. By the discrepancy identity and induction, at depth $k$ the entire walk after contact translates by $kd$. Its onset is $104k$ moves later.

## The exceptional ray

Take $z=(-57,-38)$, with contact at $T+72=12,129$. On the base walk mark time $s=63,175$ at $(-18,-67)$ facing east. The following block of 104 moves ends at $(-16,-65)$ facing east, a displacement of $-d$. From contact through this block, the largest $x+y$ read is $-41$. Thus the same discrepancy argument translates the path through this block for every depth.

Let $Q_k$ be the board at $s+104k$ for depth $k$, let $Q=Q_0$, and let $R$ be the base block's set of odd flips. Write $P$ for its full read set, including evenly read cells. We have $Q_{k+1}=(Q_k+d)\triangle\Delta$. Consequently $Q_{k+1}\triangle Q_k$ is $Q_1\triangle Q_0$ translated by $kd$. Define

$$
E = Q_1\triangle Q_0\triangle(R+d)
   = \Delta\triangle((Q\triangle R)+d)\triangle Q.
$$

After the marked block at depth $k+1$, the pose equals the marked starting pose at depth $k$ and the board equals $Q_k\triangle(E+kd)$.

Let $S$ be all reads at or after $s$ in the depth-zero walk. The script checks

$$
(E+jd)\cap S=\varnothing\qquad(j\ge0).
$$

Indeed $E$ has 2,438 cells with maximum $x+y=-41$. From $s$ to the final highway, the minimum read sum is $-85$. Only $0\le j\le11$ require explicit comparison. The final highway has minimum sum 7 and drift $(-2,2)$.

By induction, from its marked starting pose the walk of depth $k$ reads $P+kd,P+(k-1)d,\ldots,P+d$ in those successive blocks, then follows the base suffix $S$ exactly. For the induction step the new discrepancy $E+kd$ misses $S$. It also misses each $P+id$ for $1\le i\le k$, since after translating both sets back by $id$ this follows from $P\subseteq S$ and the test with $j=k-i$. The first read-set fact now proves the induction. Thus each extra depth adds 104 moves before contact and another 104 moves in reverse. The final highway starts at time $73,229+208k$, always at $(-15,26)$ facing east, with the same heading word.

These calculations establish the infinite rows without inferring any extension from finite sampling.
