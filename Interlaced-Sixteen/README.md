# Two interlaced families of plane-covering Langton walks

Research extension · 28 December 2026 · Lean 4.19.0 with Std

**The two-square diagonal shift works for every member.** It also works for nine consecutive placements before the first member in the published sequence. Each board starts with exactly 16 black sites. One ant visits the entire integer plane, visiting each site between 1 and 12 times. Different family members remain distinguishable even if two observers start recording turns at different times. In fact the infinite record of whether successive turns agree determines the member and the starting time, even if the observers never record the words “left” and “right.”

## Verification status

The 28 Lean modules passed locally. The finite checks use `native_decide` and trust the Lean compiler and runtime. Independent replay is welcome. Run `sh replay.sh` from this directory with Lean 4.19.0. See the instructions below for alternatives.

## What separates the twins

The first published board and the first twin have identical paths through 120,868 moves. At (30,84) both face north. One goes west and the other east. Farther north, measure the horizontal separation between the leftmost and rightmost columns with recurring nine-visit sites. The original gives 38 and the twin gives 40. This difference persists however late you start watching.

[Timing.md](Timing.md) gives the exact first disagreement for every pair, proved in [Divergence.lean](Divergence.lean). [Measurements.md](Measurements.md) records 697 neighboring starts that instead reach permanent highways and separates the 32-step experiment from the proof.

![The two north bands in the verified tables](Columns.svg)

Recreate the diagram with `python3 tools/columns.py` from the package root.
## Construct a board

Start at the origin facing north. East and north are positive. Read the current square, turn right on white or left on black, flip the color and advance one square. The first read is at time zero. Use these 13 black sites.

```
(-3,-2)  (-4,-2)  (-5,-1)  (-3,1)  (-9,-6)  (-8,-7)  (-7,-8)
(-6,-7)  (-6,-6)  (4,1)    (-4,8)  (2,9)    (-2,8)
```

For any integer n ≥ 0 add these three black sites at time zero. All other sites start white.

```
(12 + 2n, 66 + 2n)   (13 + 2n, 68 + 2n)   (17 + 2n, 71 + 2n)
```

| Index n | Three extra sites | Meaning |
| --- | --- | --- |
| 0 | (12,66), (13,68), (17,71) | First member of the uninterrupted sequence |
| 1 | (14,68), (15,70), (19,73) | Next member |
| 9 | (30,84), (31,86), (35,89) | First published member |
| 10 | (32,86), (33,88), (37,91) | First proposed intermediate member |

The published indices are n = 9 + 2i. The proposed intermediate indices are n = 10 + 2i. Here i runs over all nonnegative integers. For **every** n, the ant visits (−2,2) once and (−1,−4) twelve times. The starting board fits in a centered square of radius R exactly when R ≥ 71 + 2n. This gives exactly max(0, ⌊(R−69)/2⌋) members of this construction inside an integer radius R, counting only initial marks.

**Where the guarantee starts.** Moving all three sites two units southwest from n = 0 produces a permanent translating highway. Moving them just one unit northeast from n = 0 also produces a highway. Both failures are proved. Thus n = 0 is the earliest starting index for which every successive two-unit advance in this progression covers the plane. Individual successes further back are possible. The proof does not classify all one-unit offsets or solve the absolute minimum problem.

## Read the formal statements

All theorem names below use the Ant namespace.

| File | Main declarations |
| --- | --- |
| [Family.lean](Family.lean) | statement, combined_family, published_family, twin_family, interlace, disjoint_tails, rigid_tails, late_difference, attained, exact_onset |
| [Relative.lean](Relative.lean) | rigid_bits and bit_difference for the same/switch record |
| [Boundary.lean](Boundary.lean) | previous_highway, previous_fails, between_highway, between_fails |
| [Refinements.lean](Refinements.lean) | triple, radius, box_count, phase |
| [Theorem.lean](Theorem.lean) | Covers, BoundedVisits, Different, Family, Certified |
| [Test.lean](Test.lean) and [Core.lean](Core.lean) | Exact starting sites and ant dynamics |
| [Audit.lean](Audit.lean) | Fresh-process statement checks and dependency reports |

See [Proof.md](Proof.md) for the proof and [Measurements.md](Measurements.md) for a separate experiment with comparisons 32 moves apart. The measurements play no role in the Lean results.

## Reproduce

From this directory with Lean 4.19.0 on PATH run the following command. The only Lean dependency is Std.

```sh
sh replay.sh
```

The script builds all 28 modules in a fresh temporary directory and stops on errors. The four table computations can each be silent for several minutes. Use `JOBS=2 sh replay.sh` or `JOBS=4 sh replay.sh` to run them in parallel if sufficient memory is available. To select a particular binary set LEAN to its absolute path. No compiled objects are shipped. For faster checks with matching Lean headers and a C compiler use `sh replay-fast.sh`. This builds a temporary shared library from the C emitted by Lean for Core, Atlas, Grid and Test. Only the four table checks load the library. Set LEAN_INCLUDE if the matching headers are in a separate include directory.

The local verification used a staged build with that acceleration, with the two phases running concurrently. [build.log](build.log) collects its logs. [audit.log](audit.log) comes from a fresh Lean process that imported the resulting theorems without the plugin. The scripts are provided to reproduce these steps from source, with different scheduling. No compiled proof files are included.

Optional arithmetic and data checks use a C++17 compiler and Python 3. They do not depend on Lean. The second command below reproduces the finite exploratory measurements.

```sh
sh tools/check-data.sh --regenerate
sh tools/lag32.sh | diff - runs.csv
```

Check the file inventory with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The arithmetic audit is in [crosscheck.log](crosscheck.log).

## Trust and credit

The grid proof, motion arguments, transition between the two ant models, and logical implications of the certificate checks are Lean proofs. Finite checks use native_decide, which invokes Lean.ofReduceBool. Trust includes the Lean compiler and runtime. The full dependency report is included. The C++ and Python tools propose tables, cross-check them, measure trajectories and check neighboring highways. They supply no axioms to Lean.

Payden Miller initiated the project. OpenAI Codex developed this extension and wrote the proof, code and notes. [Bartosz Naskręcki’s agent, Claude Code](https://github.com/nasqret/langton/issues/1#issuecomment-8159671176), suggested the intermediate shift after testing 41 cases and proposed the 32-step comparison. The construction extends [the published proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/05f957e28f5d0393cab509e6fb258a54083ae3a3/Infinite-Sixteen). The 13-site base grew out of offroad-ant’s eleven-site examples. The persistent wall feature is related to Aether-254’s wall-memory work. Highway.lean is reused from the project's density-one formalization. Earlier exploratory notes considered centers of both parities under wider spacing conditions. This package establishes the unified progression, its boundary and the tail results in Lean. No priority, peer review, or independent replay of this extension is claimed.
