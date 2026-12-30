# At most seventeen meetings or permanent agreement

**A formal reunion theorem for Langton’s ant**  
Payden Miller, independent researcher · 30 December 2026

Miller initiated and directed this research. OpenAI Codex developed the additional mathematics, wrote the Lean formalization and performed the local checks. The project uses Bartosz Naskręcki’s AntSurgery library and Aether-254’s single-square certificate. Their contributions are identified below.

## Statement

Start two independent Langton ants at the origin facing north on separate boards. Each board is white except for at most one black square, anywhere in the plane. At each step turn right on white or left on black, flip the current square and move one unit. Compare the two walks after the same number of completed moves.

Count a meeting when both the square and the incoming heading agree. Count consecutive matches separately. Let \(M(t)\) be the number of meetings at times \(t,t+1,\ldots,t+103\).

**Reunion theorem.** There exist natural numbers \(T,n\) such that every \(t\ge T\) satisfies \(M(t)=n\). Either \(n\le17\), or \(n=104\) and the two ants agree at every time from \(T\) onward. All 19 values \(0,1,\ldots,17,104\) occur even when both boards have exactly one black square and those squares are different.

Permanent synchronization occurs exactly when arbitrarily late windows contain at least 18 meetings. An isolated early block with at least 18 matches is insufficient. The pair at (3, 1) and (2, 4) agrees 67 times in the first 104 observations, from time 0 through time 103, yet its eventual count is 17. Lean verifies both counts. Synchronization concerns the position and heading. The two grids may retain different colors.

| Selected pair of black cells | Eventual matches per 104 moves | What Lean proves |
|---|---:|---|
| (0, 2) and (1, −3) | 0 | No sufficiently late meeting |
| (3, 1) and (2, 4) | 17 | The bound is attained without synchronization |
| (7, −2) and (10, 2) | 104 | Their poses eventually agree forever |

**Common routes.** Suppose the first ant at time \(t+L\) agrees with the second at time \(t\) for every sufficiently large \(t\), with a fixed integer lag \(L\). Their equal-time count is at most nine, exactly 14, or 104. It is 14 exactly when \(|L|\) is four or eight, and 104 exactly when \(L=0\). In particular, no change of clock can merge the routes of the 17-meeting pair.

**Finite groups.** The same eventual gap holds when one counts times at which all members of any nonempty finite group have the same pose. A simultaneous meeting entails a meeting of each pair. If even one pair fails to synchronize, that pair bounds the late joint count by 17. To show that the joint count stabilizes, compare two adjacent windows. The equality of their counts says that the outgoing and incoming meeting indicators agree. This makes every late pair indicator 104-periodic. Their finite conjunction is then 104-periodic as well.

All 19 pairs are in `examples.csv`. The source files state their coordinates as literals in the individual theorems.

## Proof

1. **From a board to its colors.** Aether-254 proves that a finite list of 1,693 nodes satisfies `AntSurgery.Certified 1`. The theorem `Certified.highway` of AntSurgery then covers every board of the stated size. The conclusion identifies the entire future sequence of read colors with the one that begins at step 9,977 on the blank board.
2. **From colors to absolute poses.** The theorem `AntSurgery.follow` reconstructs the displacements and headings from any phase of that sequence. In our convention, the incoming heading at phase zero of each canonical route word is east. For the initial reference headings north, east, south and west the offsets into the four words are 95, 2, 37 and 30, respectively. Lean checks all 416 first-period poses. Both representations advance by the same displacement after 104 steps. Induction gives agreement for all future times.
3. **Keep a common clock.** For a displacement \((u,v)\) with components \(\pm2\), a formal anchor \((x,y)\) at clock \(G\) can be replaced by \((x\bmod2,y-qv)\) at clock \(G-104q\), with \(q=\lfloor x/2\rfloor\) when \(u=2\) and its negative when \(u=-2\). This preserves the original position and heading at each absolute time. The Lean code uses Euclidean division by \(u\).
4. **Compare the two tails.** Unequal drifts eventually separate. For equal drifts, simultaneous matches repeat modulo 104. At a fixed relative phase, each equal-heading comparison demands one specific displacement between the anchors. Its multiplicity counts matches. Lean checks that multiplicity above 17 forces zero phase difference and zero effective translation. The two tails then agree at all future times. This treats every sliding window.
5. **Prove attainability.** For each example Lean starts at move zero, checks every move and the full finite grid at each checkpoint, verifies the absolute position at a specified move, and proves the infinite continuation using the highway criterion. It then computes the exact count for all sufficiently late windows. These proofs do not import the global one-square certificate. The lower bound therefore has an independent formal route.

## Lean entry points

| Declaration in namespace `Reunion` | Scope |
|---|---|
| `alignment`, `actual_tail` | Color streams to canonical poses |
| `highway_gap` | Any two worlds that reach standard highways |
| `from_certificate` | Any valid AntSurgery certificate for a bound K and two boards of at most K squares |
| `at_most_one`, `one_square_reunion` | Closed theorem including the single-square case, with no highway hypothesis |
| `full_iff`, `threshold` | Exact synchronization criteria |
| `sharp`, `all_examples` | Explicit sharp pair and all 19 attainable counts |
| `exact_spectrum`, `forbidden` | Both directions of the classification and the exclusion of 18 through 103 |
| `early`, `sharp_separate` | The 67 early matches and impossibility of merging the 17-meeting pair by shifting time |
| `one_square_lag` | Equal-time counts and their restrictions for a common route |
| `slide`, `finite_gap`, `finite_reunion` | The sliding-window identity and the extension to any nonempty finite group |

This formalization covers the exact two-ant frequency spectrum and the finite-group gap. The separate enumerations by starting coordinate, including the multiplicities of the 17-meeting pairs and the earlier triple and quartet census, are outside these statements.

## Kernel verification

The full proof chain has been checked locally in Lean 4.37.1. The 46 audited declarations include the upstream highway theorem, the exact two-ant spectrum, the finite-group theorem and each concrete example. The only axioms in the audit are `propext`, `Classical.choice` and `Quot.sound`. There are no compiler-backed decision axioms or proof placeholders in their dependencies.

This version replaces the 1,715 compiler-assisted decisions from the earlier local build. It preserves the one-square certificate and its conclusion while changing how Lean verifies the long computations.

- For the 1,670 finite walks, Python proposes intermediate states every 256 steps, with a short final segment. The Lean kernel checks the ant's position, heading and full encoded grid at each boundary. A composition lemma joins the segments, and the existing finite-grid correctness theorem transfers the result to the unbounded board.
- For the 22 infinite families, Lean also checks the sliding history and the two counters used to establish the relevant zone conditions. A second composition lemma joins these 128-step sections. The original argument extends the results to every member of each family.
- Python generates candidate data and manages compilation. The correctness argument depends on the Lean proofs. The independent Python cross-check is optional.

## Reproduce the audit

Use Python 3.9 or later and Lean 4.37.1. Run from the extracted `Ant-Reunion-Kernel` directory. Set `LEAN` to the full path of the executable if it is unavailable on your path.

| Command | What it does |
|---|---|
| `python3 check.py` | Generates the checkpoints, builds the full 306-module dependency graph with one worker and audits all 46 declarations. Allow several hours. |
| `python3 check.py --resume --jobs 2` | Reuses matching completed modules from your own run. Limits concurrency to two Lean processes. |
| `python3 check.py --prepare` | Checks source hashes and regenerates the Lean sources without executing the proofs. |
| `python3 check.py --examples` | Checks the examples and the general argument offline, leaving the one-square certificate as an explicit hypothesis. |
| `python3 crosscheck.py` | Replays the 19 examples independently in Python. |

The full build downloads [Aether-254’s pinned source archive](https://codeload.github.com/Aether-254/langtonsant/zip/a817e64c094b00a4a09d7b55290e222dbdd87295) on first use. To supply it locally, add `--cert1 PATH` pointing to that ZIP or the folder containing `Certified1.lean`. The input and generated sources have separate SHA-256 manifests. The working directory is `.replay`. The archive contains the generators, the reunion proof sources and the verification logs. It omits compiled modules and retrieves the third-party certificate separately.

The verification directory records the staged local build. The replay script regenerates the same sources from the pinned inputs. The raw axiom output is in `FinalAudit.log`. The count of extra compiler dependencies appears in `summary.txt`.

## Sources and credits

- [Bartosz Naskręcki’s AntSurgery library](https://github.com/nasqret/langton/tree/0a37a898f5466a4765eba05ff05c2693b3605791/few-squares/lean) supplies the original movement rules, standard highway and certificate framework. The 29 required modules and MIT notice are included.
- [Aether-254’s one-square certificate](https://github.com/Aether-254/langtonsant/tree/a817e64c094b00a4a09d7b55290e222dbdd87295/research/ant-surgery-k1) supplies the universal one-square highway theorem. See also the [upstream verification discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8232813071). That discussion concerns the earlier one-square input only.
- [Our earlier reunion geometry](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/ccd38700c1cfc8d0965215c8cdf88df587f34a26/One-Black-Reunions/Lean) supplies the periodic path comparison. The present proof connects that calculation to the actual board dynamics and establishes the exact set of frequencies.

