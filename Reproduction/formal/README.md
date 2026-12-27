# Complete coverage and one-cell steering in Langton’s ant

A standalone Lean 4 formalization of results about Langton’s ant. OpenAI Codex developed and wrote the proof. Payden Miller initiated the project. Preprint v1.2, 26 December 2026. The seed is credited to “Not a chance” and a friend in [B. Naskręcki’s catalogue](https://nasqret.github.io/langton/). This formalization makes no claim of priority.

## Reproduce the check

Use Lean **4.19.0**. The file imports only Std, which comes with Lean. No project build, Mathlib, Python, network connection or separate data file is required once that Lean release is installed. Unpack the archive and run the following from its directory.

    lean --version
    lean EverySquare.lean

On macOS or Linux, the following wrapper checks the toolchain, the core proof and all 21 dependency reports. It then compiles Solution.lean, checks its 17 dependency reports and compares the 88 rows from SurveyRows.lean to witnesses.csv. It accepts an absolute path to the compiler as its optional argument.

    sh verify.sh

Elan users can select the pinned release with the included lean-toolchain file. If needed, obtain Lean from [the official v4.19.0 release](https://github.com/leanprover/lean4/releases/tag/v4.19.0). The checks can take several minutes with little output. Success means exit status 0. The included verification.txt records the compiler output for comparison. Run the check yourself rather than relying on the saved log.

## Reading the paper alongside Lean

EverySquare.lean retains its original working title. Its proof is self-contained. Solution.lean is a thin layer that restates the mathematical results in the language of the paper, using the same proof. It groups the results as follows.

| Theorem or section | Declarations in the Paper namespace |
| --- | --- |
| 1 | coverage |
| 2 | go_northeast, go_northwest, go_southeast, go_southwest |
| 3 | rejoin_1 through rejoin_8, in the order of Table 2 |
| 4 and its corollary | omissions, atMostTwelve |
| 5 | initialCount |
| 6, existence of 88 distinct additions preserving coverage | boxWitnesses |

The two sets of dependency reports are in verification.txt and solution-dependencies.txt. SurveyRows.lean exports the checked coordinates, first contacts and durations. The parent folder’s check_rows.py matches them to the two computational tables. That matching step is an external data check. The 17 restatements use the original proofs and do not constitute independent replication. The local formalization.yaml follows the v0.4 reporting template and identifies the proof code as [MIT-licensed](LICENSE). There is no Diderot certificate.

## Check the statement first

Read Ant.turn, Ant.step, Ant.run and Ant.marks. Those definitions are what Lean uses. A white cell is false, a black cell is true, and positive y points north. The ant begins at (0,0) facing north. On white it turns right and on black it turns left. It flips the cell and moves one step. The incoming position at time t is the site of the next read after t completed moves. A state’s hits count records reads strictly before that time. State equality up to first contact refers to position, direction and counters. The two initial boards already differ at the extra mark.

The 15 distinct initially black cells are

    (1,3)   (1,1)   (2,0)   (3,-1)  (4,-1)
    (2,-2)  (4,-2)  (5,-2)  (-1,-3) (2,-3)
    (3,-3)  (1,-4)  (2,-4)  (1,-6)  (0,-8)

All other cells begin white. The lattice uses unbounded signed integers. All theorems below are in namespace Ant. Search the source for their names.

| Theorem | What it checks |
| --- | --- |
| one_more | For any bound N, the original 15 marks cover the whole lattice. A 16th mark outside the radius-N square can preserve the trajectory through time N while reducing the visited set to density zero. |
| fifteen, every_square, exact_visits | The initial marks are distinct. The origin receives exactly 13 reads. Every other site receives from 1 through 12. Each count eventually stabilizes. |
| northeast, northwest, southeast, southwest | For each of four infinite families, the first contact has an explicit quadratic time. The changed walk settles into a translated 104-step pattern 174 moves later. |
| Control.optimal, Control.sparse | No positive period can start earlier. Every eventual period is at least 104. Horizontal displacement by two in either direction implies zero density of visited sites in centered boxes. |
| example_12_17, extra_4_9 | Two concrete northeast examples. |
| detour_1 through detour_8, Joined.tailEq, Joined.covers | Each family preserves full coverage. After two explicit rejoining times the positions, directions and colors on future reads match. |
| table88, covered88 | 88 distinct added marks in the radius-50 box preserve coverage. The four time shifts are +16 for 45 cases, +12 for 21, −28 for 21, and +4 for one. |
| exactly_missed | For every natural k, some finite starting board misses exactly k distinct sites. |
| twelve | A finite start covers the whole plane with at most 12 reads per site. |
| exactly_black | For every m ≥ 15, some board with exactly m black cells covers the whole plane. The proofs prescribe the initial count m and the missed count k separately. |

## The four escape schedules

For each integer k ≥ 0, the added cell is the base plus k times the step. Its first contact occurs at T = 256k² + Ak + B. The displacement applies every 104 moves from T + 174 onward.

| Direction | Base | Step | A | B | Displacement |
| --- | --- | --- | ---: | ---: | --- |
| NE | (8,13) | (4,4) | 1944 | 3283 | (2,2) |
| NW | (−14,6) | (−4,4) | 2008 | 3480 | (−2,2) |
| SE | (13,−7) | (4,−4) | 1624 | 2130 | (2,−2) |
| SW | (−5,−16) | (−4,−4) | 1816 | 2797 | (−2,−2) |

For example, setting k = 1 in the NE row gives (12,17). The two runs first read that site at 5,483 and turn in opposite directions. The periodic read sequence starts at 5,657. A translated repeat compares positions, incoming directions and read colors. It does not require the entire infinite board to translate.

## How a finite check proves an infinite claim

1. A proposed chart lists visits for each site, with time, direction and read color. Valid.fits proves by induction on time that if the local rules hold, the chart agrees with the actual walk. A predecessor check excludes spurious visits. A successor check prevents the trajectory from stopping. The color lists start with the seed color and alternate.
2. The chart uses residue classes modulo four and quadratic polynomials in coarse coordinates. The theorem exhaustive covers the plane with 10,368 parameterized cases, which can overlap at boundaries. Each unbounded parameter ranges over all nonnegative values. Polynomial identities and inequalities certify each case. The generator’s sampled grid supplies only candidate formulas. The proof of validity does not extrapolate from that grid.
3. Each escape proof checks the incoming state and color at first contact. It verifies a finite initial segment, then uses translation and separation to prove all later reads. The negative check at offsets 173 and 277 and the tests of shorter periods certify the onset and minimum period.
4. A detour can change colors on sites that will never be read again. Joined checks agreement where needed and positive visit counts for all discarded sites. A separate finite-list model verifies restart, reversal, translation and rotation for the existence results.

## Trust and limitations

The proof contains no unfinished steps or user-declared axioms. Its concrete calculations use Lean’s native_decide. The dependency reports include Lean.ofReduceBool, so acceptance relies on the compiler and evaluation machinery as well as the kernel. The other reported dependencies are propext, Classical.choice and Quot.sound. Treat this as a computer-assisted proof with that trust boundary. A kernel-only recheck of the numerical certificates would require further work.

ZeroDensity concerns the proportion of lattice sites visited by **one** altered walk. The paper’s separate 3/32 lower bound concerns the proportion of possible added marks that cause escape. That lower bound, the full classification of the other 10,098 survey placements, and simultaneous composition of multiple detours are outside this formalization. The source does not establish minimality of 15, novelty or outside review.

## Optional provenance checks

The generation directory contains the Python sources that produced candidate certificates. Run the following with Python 3.9 or newer to regenerate all four embedded blocks in a temporary directory and compare them with the source.

    python3 generation/check_data.py

A separate negative control changes the mark (1,3) to (1,4) while retaining the original chart. Run it with the following command. It asks Lean to verify that the altered seed fails the original chart test. This says nothing about whether the altered walk eventually covers the plane via a different chart.

    python3 negative_control.py
