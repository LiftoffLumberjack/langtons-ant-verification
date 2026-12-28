# Thirteen black squares cover the plane

**Lean 4.37.1 · Payden Miller, project initiator · OpenAI Codex, research, proof, implementation and writing**

This package connects the [published thirteen-square example](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/aa6bf286d17e9c37ecbc6d77f5c0ee8aa4978a42/Thirteen) to the visit schedules in [nasqret/langton PR #2](https://github.com/nasqret/langton/pull/2). It pins the version submitted for review. The application lives separately from the shared library.

Start at the origin facing north. Paint exactly these squares black and leave the rest white.

```text
(-3,-2)  (-4,-2)  (-5,-1)  (-3, 1)
(-9,-6)  (-8,-7)  (-7,-8)  (-6,-7)  (-6,-6)
( 4, 1)  (-4, 8)  ( 2, 9)  (-2, 8)
```

The ant visits every square between one and twelve times. Both extremes occur. Its turns cannot eventually repeat with any positive period. The proof establishes an upper bound of thirteen for the minimum size of a covering seed. It leaves open whether fewer squares suffice.

## What to inspect

[Result.lean](Thirteen/Result.lean) uses the actual shared-library `LangtonAnt.start`, `LangtonAnt.step`, `LangtonAnt.Schedule.Valid` and `LangtonAnt.EventuallyPeriodic`. It does not import the file proving the original coverage result.

| Declaration in namespace Thirteen | Conclusion |
| --- | --- |
| `card_board`, `start_eq` | Exactly 13 distinct initial black squares, matching the signed chart's initial board |
| `valid`, `pose` | The schedule matches the actual position and incoming heading at every time |
| `covers`, `count_at`, `bounds` | Every square is visited and the chart gives its exact finite visit count |
| `origin`, `minimum_visits`, `maximum` | Eight visits at (0,0), one at (−3,3), twelve at (−1,−4) |
| `gap` | The only visits to (−10,−2) occur at times 960, 964, 972 and 980 |
| `not_periodic_of_covers`, `not_periodic` | A covering walk has no eventual turn period, applied to this board |
| `thirteen_cover` | A 13-square covering board exists with no eventual turn period |

[Original.lean](Thirteen/Original.lean) separately retains all seven original theorem statements in namespace `Ant`. It uses only Lean's standard library and the local certificate modules. The two presentations share the finite witness and its soundness proof, so they are not independent discoveries.

## Why the checks prove an infinite result

1. [Core.lean](Thirteen/Core.lean) assigns each square a list of visits with polynomial times, headings and colors. Group squares by residues modulo four and by their coarse coordinates. For each of the smaller absolute coordinate and the gap between magnitudes, the final category represents eight plus an arbitrary natural number. `Ant.exhaustive` proves these cases cover the infinite grid.
2. [Data.lean](Thirteen/Data.lean) stores the witness as a lookup tree of natural numbers. A high sentinel bit ends each list. Each entry uses 91 bits for five coefficients and a heading/color code. Lean checks the decoded data itself. No correctness assumption about the Python generator, compression or interpolation enters any theorem.
3. [Tiles.lean](Thirteen/Tiles.lean) and the nine Strip files split the work into 648 kernel checks of 16 residue pairs each. The 10,368 symbolic cases can overlap. [Checked.lean](Thirteen/Checked.lean) combines the proved Boolean equations and checks the start. The local checks require increasing times, alternating colors, the correct first color, links in both directions, and the length bounds. Coefficient identities and inequalities cover arbitrary nonnegative parameter values.
4. [Bridge.lean](Thirteen/Bridge.lean) proves that nonnegative signed times convert safely to natural numbers and parity reconstructs each stored color. The shared library's three schedule theorems then give coverage, counts and poses.
5. [Consequences.lean](Thirteen/Consequences.lean) uses the shared library's equivalence between periodic turns and eventual translation. A fixed horizontal shift bounds the walk on at least one side, including the finite prefix. Coverage contradicts any such bound.

## Reproduce

Use Python 3.9 or later and Lean 4.37.1. The included `lean-toolchain` selects that version under elan. Run the commands from this directory. The verifier builds the local sources in a fresh temporary directory and treats warnings as errors. Start with one or two workers on memory-constrained machines. Kernel reduction of all tiles can take tens of minutes on a single core.

### Full check with the shared library

Use Git and Lake. The pinned fork includes the proposed schedule module on top of upstream `65e153eec86a8445a20a1c31489d842840d091c0`. The full check includes the standalone proof, so only one command sequence is needed.

```sh
git clone https://github.com/LiftoffLumberjack/langton.git langton
git -C langton checkout --detach 032927f6cd33513cea0264b0a7ca0520c7c262d7
(cd langton/lean && lake exe cache get)
python3 -B verify.py --library langton/lean --jobs 2
```

The cache step is optional and avoids building Mathlib from source. The verifier checks the source hashes of Basic, Period and VisitSchedules, asks Lake to build the imported modules and uses that environment for the local proof. It rejects missing or unexpected axiom reports.

### Standalone check

This route needs no Git checkout or Mathlib once the Lean toolchain is available. It checks the original statements, including all 648 tiles, without the shared-library application.

```sh
python3 -B verify.py --standalone --jobs 2
```

### Optional check against the earlier publication

Set `old` to the path of the original [ThirteenCover.lean](https://github.com/LiftoffLumberjack/langtons-ant-verification/blob/aa6bf286d17e9c37ecbc6d77f5c0ee8aa4978a42/Thirteen/ThirteenCover.lean). These comparisons are outside the logical proof.

```sh
python3 -B compare.py "$old"
python3 -B repack.py "$old" > regenerated.lean
cmp regenerated.lean Thirteen/Data.lean
```

## Trust and attribution

The new Lean files contain no `native_decide`, placeholder proof or project axiom. The computational checks use `decide +kernel`. An ordinary Lean installation and imported dependencies are still trusted. The axiom reports in the audit directory are checked against the allowlist `propext`, `Classical.choice`, `Quot.sound`. [Controls.lean](Controls.lean) checks that deleting the origin list breaks the start test and that moving the second origin visit one tick later passes the start test but fails the local test.

The starting pattern derives from Board A in the Fourteen directory of the original project, itself based on offroad-ant's Langton11_15. The signed chart method derives from EverySquare.lean. This package retains the project's MIT license. The separately imported shared library and proposed visit-schedule contribution remain under Apache 2.0. No upstream approval or independent review is implied.
