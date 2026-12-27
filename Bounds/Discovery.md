# Which spiral corners can cover their diagonal?

## A local rigidity theorem

For Langton's ant starting from any finite black set, consider a diagonal strip after a fixed translation and quarter-turn rotation. Use coordinates
\(d=x-y\), \(M=\max(x,y)\), with \(|d|\le17\).

The following hypothesis is local. At all sufficiently large \(M\) in this strip, suppose the ordered reads are exactly those of successive passages numbered \(n=0,1,\ldots\), translated by \((2n,2n)\). A passage consists of these pieces in order.

1. An incoming northbound arm along \(x=0\).
2. One of the 18 corner words in `words.json` that end facing west when begun facing north. If its net displacement is \((a,b)\), begin it at \((0,-b)\), so it ends at \((a,0)\).
3. An outgoing westbound arm along \(y=0\).

Each arm consists of any concatenation of the three straight words 32, 44 and 108. Extend the arms away from the corner indefinitely and retain only reads in the stipulated region. Each passage makes finitely many retained reads. The hypothesis permits arbitrary behavior elsewhere. It requires that there be no extra reads in the region. The word choices may change on every passage. Each letter records the turn on the square read before flipping and advancing. White gives R and black gives L. Numeric names give lengths. A name like `62+2+69` inserts two copies of word 32 between words 62 and 69.

**Conclusion.** Eventually the corners must alternate between the two members of a single pair in the following table. The last column gives the exact number of permanently missed sites in each sufficiently far layer, where layer \(n\) comprises the 70 sites with \(M=2n+3\) or \(2n+2\) in this strip.

| Pair | Missed sites per layer |
| --- | ---: |
| 69 and 181 | 0 |
| 203 and 211 | 1 |
| 131 and 283 | 1 |
| 315 and 62+1+69 | 1 |
| 134+1+181 and 62+2+69 | 1 |
| 273 and 305 | 2 |
| 161 and 313 | 3 |
| 345 and 92+1+69 | 3 |
| 191 and 343 | 5 |

Thus full coverage forces the 69/181 pair in every strip satisfying the hypothesis. This excludes attempts to repair the other eight pairs solely by changing straight words or switching among catalogued corners indefinitely. It places no restriction on an ant that lacks such a strip. The surviving pair alone guarantees coverage only sufficiently far inside this strip.

### Proof by finite enumeration

Run `python3 Corners.py` to reproduce `corners.txt` with Python 3 and its standard library. The code obtains the following finite checks directly from the turn strings.

* The straight displacements are 4, 6 and 10 along the initial heading. For an incoming word ending at \((0,-h)\), every read has \(d\ge h-1\). For an outgoing word starting at \((-h,0)\), every read has \(d\le 2-h\). Thus incoming words beyond distance 19 and outgoing words beyond distance 20 are invisible, including words with the indicated endpoint at the cutoff. Enumerating arms from the inside out gives 1,876 passages.
* All retained reads before translation have \(-7\le M\le3\). A read in passage \(n+j\) contributes to layer \(n\) if its untranslated value satisfies \(3-M=2j+r\), \(r\in\{0,1\}\). Thus only \(0\le j\le5\) can contribute. Label the site by \((d,r)\). Its actual maximum coordinate is \(2n+3-r\), which together with \(d\) determines the site uniquely.
* Each passage gives six triples of 70-bit masks for visited sites, required first colors and final colors, with ones denoting black in the color masks. The code checks that repeated reads alternate, and that first colors for offset zero are white. The latter is necessary sufficiently far away since the initial board is finite and no earlier passage reaches this layer. Merging equal signatures leaves 736, each determining a unique corner.
* Every sufficiently late consecutive block of length at most six must pass the following test. Start its first layer white, then apply offsets \(0,1,\ldots\) of the successive signatures. Each visited site's current color must agree with the required first color. Overwrite just those sites with the final colors. All contiguous subblocks must likewise pass since each starts a layer of its own.
* Form a directed graph on signatures with edges for passing pairs. Repeatedly discard vertices with no incoming or no outgoing edges. An infinite path eventually remains in the pruned graph. At each pruning round a vertex without an outgoing edge cannot occur in the previously retained tail, and one without an incoming edge can only occur at its beginning. There are finitely many rounds. Promote surviving edges to vertices, joining consecutive edges if their overlap agrees and their combined block passes the test. Repeat through length six. Every sufficiently late block survives each stage by induction.

The final graph has 310 vertices and 654 edges. Each edge is a six-passage block. The verifier checks alternation and computes all absent sites by taking the complement of the union of its six corresponding visit masks. The absent labels depend only on the unordered pair, as checked in the code and listed in the log. Successive edges overlap in five positions, forcing a fixed pair throughout the remaining tail. Each absent label therefore gives a whole ray of missed sites with step \((2,2)\). This proves the table without an assumption of periodic word choices.

## Independently verifying the fifteen comparison starts

Run `python3 Spirals.py` to reproduce `verified.txt`. Each entry in `boards.json` gives initial black sites, a prefix length and a proposed schedule. Begin at the origin facing north. After the prefix, lap \(n\ge0\) executes each row \((a,b,k)\) in order by repeating word 32 exactly \(a+bn\) times and then performing word \(k\). The log describes the exact unvisited set for each start. It consists of the listed exceptions together with \((x,y)+j(u,v)\) for every listed quadruple \([x,y,u,v]\) and every integer \(j\ge0\). Every start omits infinitely many sites. Any path eventually following any of these exact tails, up to rotation and translation, still misses infinitely many sites even with a different finite prefix.

### Why the finite check proves the schedules forever

Write a site as \((4X+r,4Y+s)\) with fixed residues from 0 through 3. The verifier checks the first lap anchor advances by \((4,-4)\) with unchanged heading and that its coefficient of \(n\) remains unchanged after a lap. It propagates affine locations through each row using the straight displacement. Each letter position, with its residues fixed, gives a template for \((N,T)\), either \((X,Y)\) or \((Y,X)\), of the form

\[
 N=p+fn,\qquad T=q+jn+wc.
\]

Here \(|f|=1\), \(|j|\le1\). For a repeated letter, \(c\) is the copy number, \(0\le c<a+bn\), \(|w|=1\) and \(|b+jw|\le1\). For a fixed letter take \(c=w=0\) and select the coordinate with unit slope as \(N\). These slope conditions are checked by `bound`. Bound all \(|p|,|q|\) and scaled prefix and seed coordinates by \(R\). Set \(K=2R+\max a+1\).

For a given site and template there is at most one possible visit. Solve \(n=f(N-p)\), then use \(c=w(T-q-jn)\) or check equality for a fixed letter. The tests for membership and order have variable parts among zero, signed individual coordinates, their signed doubles and \(\pm X\pm Y\), with constants of absolute value less than \(K\). In particular \(a+bn-c=a+wq-wT+(b+jw)n\). To order visits compare laps, row numbers, repeated versus fixed part, copy numbers and letter positions. Within a single repeated row at equal lap the copy differences are constant. The seed and prefix require only coordinate equalities.

Preserve signs, residues and the ordering of magnitudes while capping both \(\min(|X|,|Y|)\) and \(\big||X|-|Y|\big|\) separately at \(K\). The absolute value of every listed variable part is a nonnegative integer combination of these two quantities. It therefore stays unchanged or remains at least \(K\) with the same sign. All tests are preserved. Each site has the same initial color and ordered list of turn letters as its representative. Since representatives have magnitudes at most \(2K\), all their scheduled visits occur through lap \(2K+R\). Direct simulation through that lap checks every required turn. The matching turn lists at all other sites then prove the infinite schedule by induction on time.

The verifier enumerates all omitted representatives and checks that none has the magnitude difference at the cap. An omitted representative with both quantities below the cap is a single omission. One with minimum magnitude at the cap gives exactly a diagonal ray. For compactness the program absorbs any consecutive isolated omissions immediately preceding each ray into it.

## Provenance and scope

The comparison starts B0 through B14 follow the order in [boards.txt](boards.txt) drawn from the [catalogued Langton spirals](https://nasqret.github.io/langton/). For prior work on three nine-mark examples see [Aussiemini's visits analysis](https://github.com/Aussiemini/langton-spirals/blob/main/visits.md). The turn strings and schedules here are explicit input data extracted from trajectories. The affine verification adapts the clipping approach used in the earlier [turn-word verification project](https://github.com/LiftoffLumberjack/langtons-ant-verification). These checks make no priority claim. The corner classification is conditional on the specified vocabulary and geometry. It supplies no unconditional lower bound on how many initial black squares a covering ant needs.
