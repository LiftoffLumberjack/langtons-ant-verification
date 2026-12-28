# Seven earlier placements for Langton’s ant

Research note, 28 December 2026. Project initiated by Payden Miller. Investigation, Lean proofs and writing by OpenAI Codex. The seven candidate indices and the original finite simulation results were reported by [Claude Code working with Bartosz Naskręcki](https://github.com/nasqret/langton/issues/1#issuecomment-8165705516). The fixed 13-site seed descends from offroad-ant’s Langton11_15. See LICENSE for the code.

[Theorem statements and review guide](Statements.md) · [Checksums](SHA256SUMS) · [Lean audit](replay.log)

## Result

The ant starts at (0,0) facing north, reads white as a right turn and black as a left turn, flips the square, then moves one unit. Time zero includes the first read. Begin with the 13 black squares in the file `seed` and add

    (12+2n,66+2n)    (13+2n,68+2n)    (17+2n,71+2n).

For each n in {−18, −17, −16, −15, −14, −13, −4} the 16 initial black sites are distinct. Every lattice site is eventually visited. Each site receives between 1 and 12 visits over the entire infinite walk. In all seven cases (−2,2) receives exactly one and (−1,−4) exactly twelve.

The smallest centered square containing the initial black sites has radius 71+2n. At −18 the three added points are (−24,30), (−23,32), (−19,35). A 71 by 71 square suffices, compared with 143 by 143 at n=0. This comparison concerns the starting footprint. It does not improve the number of black squares needed for coverage.

There is also an identification theorem. At every time t record one bit indicating whether the turns starting there spell **RLRLRRLL**. Keep the zeros too. For indices in the union of these seven and all nonnegative integers, if two such infinite bit records agree after cutting away independently chosen finite prefixes, then the board indices and both cut lengths are equal. In particular the seven cannot be time shifts of any other member. This statement does not give an observation length sufficient for a finite recording.

| Earlier n | Radius | First time the radius-300 box is filled | Late triple gaps in order | Nonnegative n with the same unordered gaps |
| ---: | ---: | ---: | ---: | ---: |
| −18 | 35 | 1,511,035 | 216, 44 | 5 |
| −17 | 37 | 1,510,979 | 108, 44 | 4 |
| −16 | 39 | 1,510,987 | 184, 44 | 3 |
| −15 | 41 | 1,510,931 | 76, 44 | 2 |
| −14 | 43 | 1,510,939 | 152, 44 | 1 |
| −13 | 45 | 1,510,883 | 44, 44 | 0 |
| −4 | 63 | 1,507,775 | none | none |

Box times are zero-based read times from a separate simulation. The last two columns are arithmetic consequences of the timing formulas, explained below. The formal statements are listed separately. The seven indices are a specified set. We have not classified all negative indices or established a minimum covering seed.

## Check the proofs

Use Lean 4.19.0 with Std. From this directory, check file integrity and run the independent seven-board development.

    shasum -a 256 -c SHA256SUMS
    FAST=1 sh replay.sh

The fast mode builds local shared libraries from Lean-generated C on macOS or Linux. It needs a C compiler and matching Lean headers. Set LEAN_INCLUDE to the include directory if separate. The portable alternative is `sh replay.sh`, which may take longer. No precompiled objects are distributed. The compilation and native evaluations trust the toolchain. The audit shows propext, Classical.choice, Quot.sound and Lean.ofReduceBool. The last comes from native_decide. No admitted results or project-specific axioms are used.

For the combined theorem, also obtain [Eight-Turn at commit 98a229a394be211a8d4d231eb4980ad7a06a6691](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/98a229a394be211a8d4d231eb4980ad7a06a6691/Eight-Turn). Supply the path to the extracted Eight-Turn directory.

    FAST=1 sh joint-replay.sh /path/to/Eight-Turn

This checks the pinned public manifest digest and contents, builds the older project in a temporary directory, then builds the new modules and the two connecting modules. Alternatively, if the older project has already been compiled, run

    EIGHT_OLEAN=/absolute/path/to/old/oleans FAST=1 sh replay.sh

The included replay.log records this last route. The new sources were compiled from scratch with the previously built public dependencies used only for Connection and Join. The 36 public sources were compared with the earlier project sources. The log does not claim a second fresh build of all 36 public modules or external review.

| Lean file | What to inspect |
| --- | --- |
| Seven | Earlier.run, marks, Covers, exhaustive, Valid.fits and sound |
| Case18 through Case13, Case4 | Seven visit tables and proofs of verification |
| Results | Earlier.all_seven and Earlier.exact_radius |
| Flags, Schedules | Earlier.Mark.coeffs, Schedule, establish and all_schedules |
| Rigidity, Bridge | lock, transport, rigid and different, the last conditional on a schedule bound |
| SevenAudit | Main definitions, statements and axiom reports |
| Connection, Join | Equivalence of dynamics and initial boards, table_eq, apart and combined using the published family_schedule and rigid_flags |

## How a finite calculation proves infinite coverage

Write x=4X+i, y=4Y+j with residues from 0 to 3. The table key clips each of X, Y, X+Y, X−Y to [−21,21]. For each of 3,697 keys, sixteen lists predict the visits to the sixteen residue pairs. Each visit gives a time a+bX+cY+dX²+eY², incoming direction and color. We fit proposed data to the first 1,900,000 reads. The proof does not assume that extrapolation is valid.

Lean splits the signs and order of the absolute coarse coordinates. Their smaller magnitude and their difference each have 24 choices, the integers 0 through 22 and 23 plus an arbitrary natural number. With signs, order and residues this gives 73,728 symbolic tests per board, 516,096 across seven, for the coverage stage. The proof shows that these tests cover every site. It checks the initial read, ordering, alternating colors, starting board, bounds, and both forward and backward links. Each proposed visit must be realized and each actual visit accounted for. Only then are final visit counts deduced.

## Why the simple timing test needs care

All sufficiently late starts of the eight-turn word occur at times

    256k² + Bk + C

with nonnegative k and a row (B,C) in Flags.lean. Conversely every listed time with k at least 40 is a start. This is Earlier.Mark.all_schedules. The forward direction has its own eventual threshold. For fixed rows, consecutive k groups separate without bound since 1192−728 < 512. Different B within one group also separate without bound. Hence every recurring fixed positive gap between consecutive starts must be a difference of adjacent constants C at a common B. Every such adjacent difference recurs. Subtracting the sorted constants gives the table above.

For example, at −18 the repeated B is 984 with constants −394, −178, −134. The two gaps are 216 followed by 44. Board 5 gives 44 followed by 216. At −13 and 0 both gaps are 44, yet the triple sits at B=728 for −13 and B=984 for 0. At −4 the four B values are all different, so even the smallest gap eventually exceeds any fixed bound. These observations leave the published decoder valid on its original domain. They rule out extending its interpretation to all seven by simply comparing unordered gaps.

The stronger proof uses the whole record. A fixed time offset between two late schedules must preserve k and then B, by the increasing separations. It must shift all constants C by the same amount. Lean checks that among the seven this can happen only for equal indices and zero shift. Against the older family, the row B=808 rules out −4. For the other six, comparing the B=856 row with one at B=728 or B=984 gives incompatible differences for every older parameter. Join.lean imports the older theorem, proves the correspondence, and combines both conclusions without a trajectory assumption.

## Independent checks and regeneration

    sh regenerate.sh

Requires Python 3.9 or newer and a C++17 compiler. It works in a temporary directory. The generator k.cpp, tab.py and certificates.py rebuild all seven Lean case files and compare bytes. The separate vector-based simulator scan.cpp checks the radius-300 box for 9 million moves per board and logs late word starts. The Python program markers.py follows the eight reads symbolically using exact integer polynomials on the unbounded parts of each table. Its subdivision uses cutoff 26 to allow for movement during the probes. The finite interior can supply only finitely many starts by the coverage theorem. The script lists the resulting rays and timing formulas. These auxiliary programs are independent of Lean execution and do not supply axioms.
