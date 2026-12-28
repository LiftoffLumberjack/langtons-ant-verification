# Infinitely many plane-covering Langton walks with sixteen black squares

Public verification package · 28 December 2026 · Lean 4.19.0 with Std

Payden Miller initiated the project. OpenAI Codex developed the construction and wrote the proof, programs and notes. This package makes no priority claim. It has not undergone independent peer review.

## Result

There are infinitely many ways to place **exactly sixteen black squares** so that one ordinary Langton ant visits every site of the infinite square lattice. Each site receives between 1 and 12 visits in total. Even if we discard an arbitrary finite number of initial turns separately from two different members, the remaining infinite left/right sequences still disagree somewhere.

Start at the origin facing north, with east and north positive. Read the square under the ant, turn right on white or left on black, flip that square and step forward. The first read is at time zero. There are no later interventions.

Start with the following thirteen black sites.

```
(-3,-2)  (-4,-2)  (-5,-1)  (-3,1)  (-9,-6)  (-8,-7)  (-7,-8)
(-6,-7)  (-6,-6)  (4,1)    (-4,8)  (2,9)    (-2,8)
```

For any integer i ≥ 0 add these three sites and keep every other site white.

```
(30 + 4i, 84 + 4i)    (31 + 4i, 86 + 4i)    (35 + 4i, 89 + 4i)
```

The original family is recovered by setting i = 8 + 16j. For j = 0 this adds (62,116), (63,118) and (67,121). Lean also proves every intermediate placement obtained by advancing all three sites four units east and four north, starting at i = 0. The first m examples fit inside the centered box of radius 85 + 4m. The number of marks stays fixed while the required radius can grow.

## What to read

Start with [Family.lean](Family.lean). The names below are in the Ant namespace.

| Theorem | Content |
| --- | --- |
| statement | Explicit quantifiers for the original 16-site family, full coverage and disagreement after arbitrary independent shifts |
| infinite_family | Original sequence, including the visit bound |
| all_parameters | Larger family with diagonal increment (4,4) |
| attained | Every member visits (−2,2) once and (−1,−4) twelve times |
| rigid_tails | Equal infinite turn sequences determine both the member and the time at which comparison begins |
| no_period | No original member has an eventually periodic turn sequence |
| many_in_box | The family together with the explicit box bound |

[Theorem.lean](Theorem.lean) defines Family, Covers, BoundedVisits and Different. [Core.lean](Core.lean) defines the machine. [Test.lean](Test.lean) defines the starting board. [Motion.lean](Motion.lean) defines the turn sequence. The ant stores a visit counter for each point. The color it sees is the initial color toggled once for each prior visit. This represents the standard rule without enumerating an infinite board.

## Reproduce the Lean check

Install Lean 4.19.0. No Mathlib, C++ compiler, Python or external data is required to check the Lean proof. From the Infinite-Sixteen directory run

```sh
sh replay.sh
```

To select a particular binary use `LEAN=/absolute/path/to/lean sh replay.sh`. The script uses a new temporary directory for compiled modules and prints the theorem statements and dependencies. Allow time for Certificate.lean, which does most of the computation. It can be silent for many minutes. The script exits on any failed build and removes the temporary directory. No prebuilt Lean objects are shipped.

The [build record](build.log) and [fresh audit](audit.log) record the local checks. Verify the package contents on macOS with `shasum -a 256 -c SHA256SUMS` or on Linux with `sha256sum -c SHA256SUMS`.

## Trust boundary

The mathematical implications from a passing table to the infinite theorem are kernel proofs. The certificate, initial event and two endpoint examples use Lean's native_decide. The final dependency reports include Lean.ofReduceBool, so the evaluation of those finite checks trusts the Lean compiler and runtime. The other reported axioms are propext, Classical.choice and Quot.sound. No unfinished proofs or project-specific axioms are needed. The optional data generator and C++ audit are outside the formal proof.

## Additional checks

With a C++17 compiler, run `sh tools/check-data.sh` to audit the same tables with a separate implementation using finite differences. Add `--regenerate` to reconstruct Data.lean in a temporary directory and compare it byte for byte. This second option also needs Python 3. The data generator fits formulas from a finite sample and could, in principle, guess incorrectly. Lean checks them for unrestricted parameters. See [crosscheck.log](crosscheck.log) and the [proof guide](Proof.md).

## Scope and credit

This proves the infinite family for a single triple of extra marks. This result gives no lower bound on the minimum number needed for coverage. The simultaneous multiple-triple counting formulas, the limiting black population and local optimality claims from the research notes are outside this formalization.

The proof adapts the visit-chart argument from the [earlier project](https://github.com/LiftoffLumberjack/langtons-ant-verification). The original 13-site construction drew on [offroad-ant's examples](https://github.com/gtjmpaamgdgtpdj/langton-ant-97). Relevant preceding work includes [Gundersen's expanding spiral](https://hexagonmath.org/2612.04270v1), [Muller's infinite family](https://hexagonmath.org/2612.05796), [Cai's distinct rectangular spirals](https://github.com/Peiyuan-Cai/langton-ant-spiral/blob/main/lean/RectResults.lean), [Naskręcki's comparison of two infinite turn sequences](https://hexagonmath.org/2612.06705v1), [Aether-254's spiral wall memory](https://github.com/Aether-254/langtonsant) and [Ellwood's permanence proofs](https://github.com/hggy6frdch-hue/langton-wall-memory). The proof here identifies the parameter from visit counts. No external Lean project is imported.
