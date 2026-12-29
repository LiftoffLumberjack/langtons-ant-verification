# Which diagonal placements make Langton’s ant cover the plane?

**Proof and reproducibility package · 28 December 2026 · Lean 4.19.0**

[Theorem statements](Statements.md) · [Lean theorem](Lean/FullDiagonal.lean) · [SHA-256 checksums](SHA256SUMS) · [Replay instructions](#reproduce-the-result)

Keep thirteen black squares fixed and slide a group of three black squares together along one diagonal. From coordinate 12 onward, **each one-square diagonal shift reverses the outcome**. At every even coordinate the ant eventually visits every point of the infinite grid. At every odd coordinate it escapes forever along a repeating path.

The proof covers the whole diagonal in both directions. It also gives the first move of the permanent repeating phase for every escaping placement. No assumptions about the future trajectory remain.

## The board

The ant starts at (0,0) facing north. Each move consists of turning right on white or left on black, flipping the color of that square and moving one unit. Time t counts completed moves, just before the next read.

Start with the [thirteen fixed black squares](tools/seed) listed below.

    (−3,−2) (−4,−2) (−5,−1) (−3,1) (−9,−6) (−8,−7) (−7,−8)
    (−6,−7) (−6,−6) (4,1) (−4,8) (2,9) (−2,8)

For an arbitrary integer x, add the three black squares **(x,x+54), (x+1,x+56), (x+5,x+59)**. Every other square starts white. The sixteen squares are distinct for every x. The previous index n corresponds to x = 12 + 2n, so the previous result reached only even coordinates.

| First coordinate x | Behavior |
| --- | --- |
| −24, −22, −20, −18, −16, −14 or 4 | Covers the entire plane |
| 12, 14, 16, 18 and every later even integer | Covers the entire plane |
| Every other integer, including all odd integers | Escapes on a permanent diagonal highway |

On a covering board each square is visited between one and twelve times over the entire infinite walk. Both limits occur on every such board. The ant visits (−2,2) once and (−1,−4) twelve times.

On an escaping board, after the onset time, the ant always has the same heading and sees the same color 104 moves later, with its location shifted by a fixed vector (±2,±2). Some squares remain unvisited. The earliest onset in the family is **20,480 moves at x = −38**. Among odd coordinates it is **21,599 at x = −27**. Each minimizer is unique.

For any positive integer P, the turn sequence from time T has period P exactly when the placement escapes, T is at least the onset time and 104 divides P. Thus an escaping board has least eventual turn period 104. A covering board has no periodic tail.

## How long can opposite outcomes look identical?

Compare x = 12 and x = 13. The two ants make 75,936 identical moves, reach (12,66) facing north, then turn left and right respectively. The first covers the plane. The second enters a permanent highway after 147,623 moves.

For **every even x ≥ 12**, either neighbor x−1 or x+1 gives exactly the following number S of identical initial turns.

| Remainder of x modulo 4 | S |
| --- | --- |
| 0 | 16x² + 1826x + 51720 |
| 2 | 16x² + 1826x + 51688 |

The positions, headings and visit counts agree through time S. The initial black squares differ. The first different read happens at time S, on turn number S+1, at (x,x+54) facing north.

For **1,000,000 and 1,000,001**, Lean proves the ants make **16,001,826,051,720 identical turns** before they disagree. The first covers the plane. The second starts its permanent highway at time 16,002,015,088,763. The proof uses the general formula, so it does not require simulating trillions of moves.

For any fixed length of initial recording there are placements with opposite outcomes and exactly the same recording of that length. No rule using only that fixed number of initial turns can classify all placements. This still allows a rule that knows the placement, or a procedure whose observation length varies with its input.

## Where to inspect the proof

All theorem names in this table are under the namespace `Earlier`.

| File | Main declarations | What to check |
| --- | --- | --- |
| [OddConclusion.lean](Lean/OddConclusion.lean) | `OddSetup.Combined` | Expands the board, coverage, highway and visit guarantees in terms of the actual walk |
| [OddAll.lean](Lean/OddAll.lean) | `OddSetup.odd_escape`, `complete`, `coverage` | Closes all odd cases and combines them with the earlier even proof |
| [FullDiagonal.lean](Lean/FullDiagonal.lean) | `FullDiagonal.full`, `alternate` | Full statement for every integer x, including earliest onset, fastest case and all periods |
| [OddExact.lean](Lean/OddExact.lean) and [OddRanges.lean](Lean/OddRanges.lean) | `OddTiming.solve`, `ranges` | Odd onset times, directions, minimum and exact domains of the formulas |
| [Classify.lean](Lean/Classify.lean) | `FullDiagonal.classify_correct` | Proves that the executable classifier returns `none` for coverage and an exact time and drift for escape |
| [Agreement.lean](Lean/Agreement.lean) | `Agreement.exact_contact` | First contact with any added square for every x ≥ 11 |
| [Divergence.lean](Lean/Divergence.lean) | `Agreement.first_difference`, `no_fixed_recording`, `million` | Exact common prefix, the fixed-recording impossibility result and the trillion-turn example |

### Accounting for every odd coordinate

There are 214 odd coordinates from −253 through 173. The rest fall into four progressions with m a nonnegative integer. Finite checks cover the first 55 members across those progressions. Five symbolic route tables cover everything beyond them. In the table, j ranges over **all integers at least 3**.

| Coordinate | Route | Substitution | Symbolic rows |
| --- | --- | --- | ---: |
| 175 + 4m | OddPath1 | m = j | 16,428 |
| 177 + 4m | OddPath2 | m = j | 14,461 |
| −255 − 4m | OddPath3 | m = 40 + 2j | 69,951 |
| −257 − 4m | OddPath4 | m = j | 20,559 |
| −255 − 4m | OddPath5 | m = 41 + 2j | 70,548 |

This gives 269 individual odd placements and 191,947 symbolic rows. The two tables for −255 − 4m split even and odd m, beginning at 46 and 47. The three other progressions begin their symbolic proofs at m = 3.

The generators propose routes. Lean checks first contact, the earlier visits that determine the color at each read, the ordering of the moves, the exit state and the clear region needed for a permanent translating path. To locate the first periodic turn it checks the repeating portion back to its proposed onset and a mismatch one step earlier. The period argument also excludes shorter periods. The proof applies to unbounded parameters even though the tables are finite.

### Odd-coordinate onset formulas

Use the nonnegative remainder modulo 4. Within each sign and remainder class the stated bounds are exact. Outside them use the classifier, which includes a finite table. The drift is the displacement over 104 moves.

| Odd x | Remainder | First highway time | Drift |
| --- | --- | --- | --- |
| x ≥ 57 | 1 | 16x² + 1983x + 86764 | (−2,2) |
| x ≥ 59 | 3 | 16x² + 2023x + 94114 | (−2,2) |
| x ≤ −255 | 1 | 16x² − 456x + 85973 | (−2,−2) |
| x ≤ −85 | 3 | 16x² + 34x + 33575 | (−2,−2) |

## Reproduce the result

Run from the unpacked directory. The first command verifies the files. The other two provide a quick preview in Python without Lean.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B tools/classify.py 12 13 -27 -38 1000000 1000001
python3 -B tools/contrast.py
```

For a source replay, use Lean 4.19.0 on PATH, a POSIX shell, unzip, shasum and writable temporary storage. All project dependencies are bundled. The default command builds the parent proofs, all 37 Lean files in this extension and the axiom reports. It can take substantial time.

```sh
sh replay.sh
```

For a faster run on macOS or Linux, use the matching Lean headers and shared libraries, a C compiler and Python 3. The script builds native checker plugins from the supplied sources and runs two groups of checks in parallel. Set LEAN_INCLUDE to the directory containing lean/version.h if needed. The trailing numbers request example results from Lean.

```sh
FAST=1 PARALLEL=1 CHECK_PROGRAMS=1 sh replay.sh 12 13 -27 -38 1000000 1000001
```

To check only the classification, omit the timing and initial agreement extensions.

```sh
ONLY_CLASS=1 FAST=1 PARALLEL=1 sh replay.sh
```

For an independent source replay leave COMPILED_BASE unset. That optional shortcut accepts an absolute path to precompiled parent modules, including TurnPeriod for a full run. FAST also needs the ten corresponding object files listed in replay.sh. The pinned [parent archive](Ant-Integer-Diagonal.zip) is unchanged. Its SHA-256 is `7e15e384e523a9855410e8b1c4286f73b56038ebafc8134cedccce767a5a4ead`.

To regenerate the proposed odd route tables and finite data in temporary storage and compare them byte for byte, use Python 3.9 or newer and a C++17 compiler.

```sh
sh regenerate.sh
```

### What was checked locally

The local verification used Lean 4.19.0 on macOS in stages. The default command above combines the stages for a fresh replay. The complete combined command has yet to be tested from a clean start in a single invocation.

- [base-replay.log](base-replay.log) records a clean rebuild of the parent through classification and footprint results. All 74 resulting Lean module files matched the previously built parent modules byte for byte. The earlier timing extension was already built and is documented in the parent package.
- [replay.log](replay.log) records the first 32 extension files checked against the previously compiled parent, including its timing results. [audit.log](audit.log) lists definitions and theorem dependencies.
- [agreement-check.log](agreement-check.log) records the remaining five Lean files checked in a separate stage. The Python classifier matched 353 odd and 167 even survey rows, and agreed with Lean for every x from −600 to 600 and 16 large signed inputs near ±10¹⁰⁰.
- [contrast.log](contrast.log) records direct turn simulations for twelve neighboring pairs. [regenerate.log](regenerate.log) records the byte comparisons.

The principal theorem reports list only propext, Classical.choice, Lean.ofReduceBool and Quot.sound. Finite computations use native_decide and trust Lean’s compiler and runtime. The mathematical classifier is proved correct in Lean. The command-line parsing, Python mirror and generators are ordinary software. The additional tests check their behavior on the specified inputs.

## Scope and credits

The result concerns this one diagonal, this fixed triple and the specified thirteen-square base. The minimum number of black squares needed for coverage and the classification of arbitrary translations remain separate questions. An independent replay of the full result is welcome.

Payden Miller initiated the project. OpenAI Codex developed the proofs, code, computations and writing. See [LICENSE](LICENSE) and the credits in the bundled parent package. The parent retains its original preparation notes, including its pre-release label, to preserve the verified source hash.

### Earlier results and what this proof adds

The [thirteen-site covering start](https://projectdiderot.com/papers/d50cd855-a8d3-4615-bc1b-a2b18d627329) descends from offroad-ant’s Langton11_15. Aether-254’s [wall-memory proof](https://github.com/Aether-254/langtonsant/blob/16fa61424ab47da054113529a3523a26758ece2d/WallMemory.lean) describes the persistent mark that the three additions produce in the covering regime.

Our [first family](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/05f957e28f5d0393cab509e6fb258a54083ae3a3/Infinite-Sixteen) used steps of (4,4). Claude Code working with Bartosz Naskręcki [tested the intermediate shift](https://github.com/nasqret/langton/issues/1#issuecomment-8159671176) and [identified the seven earlier candidates](https://github.com/nasqret/langton/issues/1#issuecomment-8165705516) by simulation. The [interlaced family](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/42af459066ad6a3374191c87f7312acecd409e6e/Interlaced-Sixteen) and [seven earlier starts](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/3684928b3f90d4adcf51e22b2541f041c49a1e6e/Seven-Earlier) already have covering proofs. See also [Naskręcki’s registry](https://nasqret.github.io/langton/#proved-coversixteen) and the [eight-turn identification proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/98a229a394be211a8d4d231eb4980ad7a06a6691/Eight-Turn).

The [earlier timing formula](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/42af459066ad6a3374191c87f7312acecd409e6e/Interlaced-Sixteen/Timing.md) compares two covering walks. Substituting w = x + 26 gives the same S above. Arbitrarily long shared beginnings with opposite outcomes also follow from our [one-cell steering results](https://projectdiderot.com/papers/81a84fab-8908-4a5d-8168-65761587f607) by placing extra squares beyond any fixed initial walk.

Here the classification is exhaustive for every integer x, including all remaining even placements and all odd ones. The proof gives exact onset times and periods for every escape. It also proves that **either immediate neighbor** of every even x ≥ 12 escapes after sharing exactly S initial turns with a covering walk. The earlier eight-turn decoder uses observations sufficiently late on covering walks. The fixed-length impossibility result here concerns initial observations across both outcomes.

A search on 28 December 2026 of arXiv, Diderot, the public GitHub discussions and related research pages found no earlier full classification for this specific diagonal. We make no claim of priority.
