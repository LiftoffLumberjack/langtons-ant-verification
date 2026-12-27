# Compact initial patterns, with the ant anywhere

The grid is infinite. At each step the ant reads the cell under it, turns right on white or left on black, flips the cell and moves forward. Time zero is the initial read.

**Result.** Every nonempty subset of a translated 3 × 3 square, and every four-element subset of a translated 5 × 5 square, eventually yields a permanent diagonal highway of period 104. Here 5 × 5 means five consecutive columns and five consecutive rows, so the two coordinate spans are at most four. The ant can start at any lattice site in any cardinal direction, inside or outside the square. Its distance from the patch is unrestricted. The empty board also escapes. Each such trajectory misses infinitely many sites, including entire diagonal lines, because one of the two diagonal coordinates has finite range.

In particular, a four-mark complete cover must contain two marks separated by at least five in one coordinate. This leaves four-mark sets of larger diameter open. The computer-assisted argument below checks whole infinite translates, including trajectories that turn around and cross an earlier trail. It uses no external classification of boards with one, two or three marks.

[Oliver Boersma’s earlier work](https://github.com/oliverboersma/langtons-ant-4x4) includes all configurations where the ant and every initial mark fit together in a 5 × 5 square. Here the 5 × 5 restriction applies to the four marks alone. The checks below use ordinary C++ and Python, without a formal proof assistant.

## Normalization and a finite list of translations

Translate and rotate so that the ant starts at the origin facing north and positive coordinates point east and north. Enumerate each allowed shape once by requiring its minimum x and minimum y to be zero. The two minima need not occur at the same cell. Give each shape one possible distinguished cell at a time. Translation can then put that cell on a proposed first encounter.

Consider the blank walk. A set of marks never hit by this walk cannot change it. Otherwise the first encounter is on the blank trajectory at a fresh site. Translating a distinguished cell there fixes the whole patch. Reject exactly those candidates whose marks include any previously read site. This procedure enumerates the placements having that first encounter without duplication. The checker starts each perturbed trajectory from the blank walk's state just before the first encounter. This works because none of those marks was read before that instant.

The blank trajectory enters a verified period at $F=9977$. Write $P=104$, $d=(-2,-2)$, $U(x,y)=-x-y$, $V(x,y)=x-y$. Blank reads at matching phases in successive periods are translated by $d$, hence $U$ increases by four and $V$ is fixed.

Choose a probe period $M$ starting at $A=F+104M$. Test directly all placements first hit before $A$ and take one representative per family from $[A,A+104)$. The entire preceding blank walk through that representative is available to the checker. Suppose a possible placement first encountered $j$ periods later is translated by $-jd$ to the probe period. An earlier mark hit between $F$ and the representative time would translate forward into a hit before the actual first encounter, which is impossible. A hit before $F$ is also impossible. In fact, for every phase the verifier checks that the representative position's $U$ minus twice the maximum coordinate reach of a pointed shape is strictly greater than the largest $U$ attained before $F$. Thus all marks in the shifted patch clear the nonperiodic part. The representative is accepted. This argument requires no bound on $j$.

## Proof of the highway test

At the end time $t$ of a candidate 104-step block the checker compares the initial and final headings and tests the displacement $w=(2s,2r)$ with $s,r$ equal to signs. A preliminary test using three displacements can only reject candidates. The proof uses a separate comparison of the color sets $B_0,B_1$ before and after the last block. If $L$ is its list of reads, the required identity is

$$
 B_0(z)=B_1(z+w)\quad\text{for all }z\in \bigcup_{p\in L}(p+\mathbb Nw),
$$

where colors are represented by bits. This suffices because the next block sees the identical initial colors on its translated read sites and makes the identical translated flips. The union of rays shifted by $w$ is contained in itself. The comparison therefore repeats for the next pair of blocks on the translated rays. Induction gives perpetual translation.

The function `match` recovers $B_0$ using the flip parity of the last block in a spare bit. For each fixed $sx_1-rx_2$ and parity of $x_1$, the integer points form a single line of step $w$. Begin at the read with least $sx_1+rx_2$ on that line. The radius includes every initial mark and every earlier read. Once a ray exits that bounding square, all its later points lie outside and both colors are white. The blank highway uses the same comparison at its prescribed onset. The simulation limit, array edges and failure to find a certificate are all failure conditions. No finite timeout is treated as evidence for escape.

## Proving a whole family, even with return trips

Suppose a representative has a certified highway. For an integer $k>0$ a cut separates $U<k$ and $U\ge k$. Its crossing list records every crossing in order, including the changes of $U,V$ and the departure value of $V$. Each change equals plus or minus one. The value $4V+2[\Delta U>0]+[\Delta V>0]$ encodes this information injectively even when $V$ is negative. It specifies the two endpoints relative to the cut and the arrival heading.

Seek identical lists on cuts $k$ and $k+4r$, with $r$ positive. Require the origin to be strictly below both cuts and **all initial marks** at or beyond the upper cut. The terminal highway block must lie wholly below the lower cut with nonpositive $U$ drift, or wholly on the high side of the upper cut with nonnegative $U$ drift. When necessary the checker appends translated copies of the already certified block before testing this. Thus the lists include every crossing of the infinite walk.

Keep the portion $U<k+4r$ unchanged and put a copy of the portion $U\ge k$ translated by $rd$ on the high side of the join. The initially white band is duplicated. Only the patch moves. Replay the original segments on each side in order, switching at crossings. The identical lists supply the other side with precisely the expected entry site and heading. Its past flips have occurred in exactly the old order. Induction over crossings gives the actual new path, followed by the unchanged or translated infinite terminal segment. The lower cut's crossing list remains unchanged and still matches the new join. Repeating the operation proves the same highway conclusion for every further translation by $rd$.

If no suitable cuts are found at first, the first placement is still certified separately. The program then tries the next placement in the family, recomputing the entire walk from time zero. A width $4r$ closes one residue class of shifts modulo $r$. The `delay` recursion treats any other residues separately, requiring the new stride to be a multiple of the parent stride. An unsuccessful cut search in a residue class advances one stride after certifying the current single placement. Only successful, terminating checks count.

All three family runs found unit stride in every case. The residue-class fallback for larger strides was never needed. In the 5 × 5 run, 15,495 of 150,748 representative families needed a later cut. The program made 109,515 additional direct checks, the farthest 64 extra periods from its representative.

## Reproduction

Use Clang or GCC with C++17. Running `python3 -B Check.py` repeats the independent census. Running `python3 -B Check.py --full` also compiles the verifier and compares all seven outputs. The latter can take tens of minutes on one processor. During development individual ranges were checked separately. The final program combines those ranges, suppresses empty deferral summaries, and checks the size and radius of the initial blank read set. Timings reported on standard error are diagnostic.

[cluster.json](cluster.json) stores all seven outputs by range. The first parameter is square side length, the second is the mark count (zero means every nonempty mask), the third is $M$. Mode 1 covers contacts before $A$, mode 2 the infinite families, mode 3 the range $[F,A)$ and mode 4 contacts before $F$ on shapes of exact coordinate diameter four. Commands below use the same split as the computation.

```sh
c++ -O3 -std=c++17 Cluster.cpp -o cluster
./cluster 3 0 28 1
./cluster 3 0 28 2
./cluster 4 4 60 1
./cluster 4 4 60 2
./cluster 5 4 20 4
./cluster 5 4 20 3
./cluster 5 4 20 2
python3 -B Census.py
```

Each mode certifies a different range. No single mode in this list establishes the 5 × 5 result alone. The first 4 × 4 run includes all 4 × 4 placements before $F$. That is why mode 4 for the 5 × 5 case needs only shapes spanning exactly four in at least one coordinate. The 4 × 4 portions after $F$ overlap the 5 × 5 tests. The combined 5 × 5 count uses 1,558,627 early compact placements, 6,499,641 early wider placements, 2,966,736 from $F$ to the probe period, and 150,748 infinite families.

The independent Python census uses a different enumeration. For each shape $S$ and blank read set $Q_t$ before time $t$, the set of translations encountering a mark before $t$ is the union of $Q_t-p$ for $p\in S$. The script uses large integer bit sets and differences of union sizes to check every placement count. Its outputs are in Census.txt. It does not test the subsequent highways.

The C++ checker reuses arrays, toggling the recorded reads in reverse to undo each trial. The protected outer three rows and columns are never read by the simulated ant. The largest radius admitted by a certificate is 1,020 on a 2,048-square array centered at index 1,024 on each axis. A one-step ray lookahead changes either coordinate by at most two, so its address cannot wrap. The edge flag uses bit two and does not affect the color comparison. A period's transverse coordinate changes by at most 103 between the first and any other read, fitting the 211-entry temporary table. The 1,500,000-move array includes the final arrival. The probe parameter is at most 200, and each additional shift at most 260. For these admitted parameters all initial offsets used by the simulation are within the coordinate range. A failed size or certificate check terminates the program. Move counts accumulated across placements use 64-bit integers. The reported maximum time concerns the finite representatives and extra simulated placements only. A uniform bound on onset independent of patch distance is not claimed.
