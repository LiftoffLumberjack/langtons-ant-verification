# Two interlaced families of plane-covering Langton walks

[Short theorem statements](Statements.md) · Eight-turn verification package · 28 December 2026 · Lean 4.19.0 with Std

**The two-square diagonal shift works for every member.** It also works for nine consecutive placements before the first member in the published sequence. Each board starts with exactly 16 black sites. One ant visits the entire integer plane, visiting each site between 1 and 12 times. Different family members remain distinguishable even if two observers start recording turns at different times. In fact the infinite record of whether successive turns agree determines the member and the starting time, even if the observers never record the words “left” and “right.”

**One eight-turn pattern also suffices.** Record only whether RLRLRRLL begins at each turn. The recurring gaps between successive occurrences identify the starting board. The entire infinite bit stream also identifies the recording time. For example, the first published board has recurring consecutive gaps of 44 and 280 turns. Its twin has 44 and 204. Lean verifies the schedule of matches and the exact sets of recurring gaps for every member. [Word.md](Word.md) explains the result.

## Scope of this review

This is a self-contained companion to [Interlaced-Sixteen at 42af459](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/42af459066ad6a3374191c87f7312acecd409e6e/Interlaced-Sixteen). That revision contains a separate proof of the first disagreement time. This archive includes 26 modules for the covering walks and 10 Word modules for their eight-turn pattern. Extract it separately. Both data files and the four main table checks agree byte for byte with the linked revision.

Start with [Word.md](Word.md), [WordAudit.lean](WordAudit.lean) and [WordDecode.lean](WordDecode.lean). All 36 Lean source files are preserved exactly as tested, including a comment in Family.lean about the earlier private draft. The public copy adds the statements and license and updates the README and checksums.

## Try the identification rule

From the package directory, run the following with Python 3.8 or later. This demonstration needs no Lean installation. It simulates both examples from scratch and uses only their recorded turns to guess the board.

```sh
python3 tools/decode.py --demo
```

The program waits for the eight turns at a time t and again at t+44, with no occurrence at t−44. It then takes the next occurrence strictly after t+44. The distance from t to that occurrence determines the board once the early transient has passed. The proof guarantees arbitrarily late opportunities. It gives no uniform waiting time or test that the transient has ended. See [the sample output](demo.log).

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
| [WordResult.lean](WordResult.lean) | Mark.word_spacing, Mark.rigid_flags, Mark.flag_difference, Mark.via_flags |
| [WordSpectrum.lean](WordSpectrum.lean) | Mark.family_schedule and Mark.gaps for all recurring separations and consecutive gaps |
| [WordDecode.lean](WordDecode.lean) | Mark.decoder and Mark.identify_from_reading for a finite observation after a board-dependent transient |
| [Audit.lean](Audit.lean) and [WordAudit.lean](WordAudit.lean) | Fresh-process statement checks and dependency reports |

See [Proof.md](Proof.md) for the proof and [Measurements.md](Measurements.md) for a separate experiment with comparisons 32 moves apart. The measurements play no role in the Lean results.

## Reproduce

From this directory with Lean 4.19.0 on PATH run the following command. The only Lean dependency is Std.

```sh
sh replay.sh
```

The script builds all 36 modules in a fresh temporary directory and stops on errors. The four main table computations can be silent for a long time on the portable path. Use `JOBS=2 sh replay.sh` or `JOBS=4 sh replay.sh` to run them in parallel if sufficient memory is available. To select a particular binary set LEAN to its absolute path. No compiled objects are shipped. For a faster replay on macOS or Linux with a complete Lean 4.19.0 distribution, its matching headers and a C compiler, run the following command.

```sh
sh replay-fast.sh
```

The accelerated script compiles the C emitted by Lean for Core, Atlas, Grid and Test into a local plugin for the four chart computations. A second plugin adds WordCheck for the two word computations. Only these six modules load plugins. The remaining modules, including both audits, run in separate Lean processes without plugins. Either script accepts WITH_WORD=0 to stop after the original 26 modules. Set LEAN_INCLUDE to the matching directory containing lean/lean.h if the headers are stored separately. The local full replay used this accelerated route. See [build.log](build.log) and [audit.log](audit.log). The 18 supporting modules were also built twice without a plugin and matched byte for byte, as recorded in [recheck.log](recheck.log). No claim of a second independent review is intended.

Optional arithmetic and data checks use a C++17 compiler and Python 3. They do not depend on Lean. The last two commands reproduce the two finite experiments.

```sh
sh tools/check-data.sh --regenerate
sh tools/check-word.sh
sh tools/lag32.sh | diff - runs.csv
sh tools/word-sample.sh | diff - words.csv
```

Check the file inventory with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The arithmetic audits are in [crosscheck.log](crosscheck.log) and [word.log](word.log).

## Trust and credit

The grid proof, motion arguments, transition between the two ant models, and logical implications of the certificate checks are Lean proofs. Finite checks use native_decide, which invokes Lean.ofReduceBool. Trust includes the Lean compiler and runtime. The full dependency report is included. The C++ and Python tools propose tables, cross-check them, or measure finite trajectories. They supply no axioms to Lean.

Payden Miller initiated the project. OpenAI Codex developed this extension and wrote the proof, code and notes. [Bartosz Naskręcki’s agent, Claude Code](https://github.com/nasqret/langton/issues/1#issuecomment-8159671176), suggested the intermediate shift after testing 41 cases and proposed the 32-step comparison. The construction extends [the published proof](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/05f957e28f5d0393cab509e6fb258a54083ae3a3/Infinite-Sixteen). The 13-site base grew out of offroad-ant’s eleven-site examples. The persistent wall feature is related to Aether-254’s wall-memory work. Highway.lean is reused from the project's density-one formalization. This package establishes the unified progression, its boundary, the tail results, the eight-turn schedule and the decoding rule in Lean. No priority, peer review, or independent replay of this extension is claimed.
