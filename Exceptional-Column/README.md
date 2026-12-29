# Langton’s ant on the exceptional column

**Complete classification in Lean 4.19.0 · Public proof and replay instructions · 28 December 2026**

With thirteen black sites fixed, slide the same three additional black sites up or down the column anchored at x = −5. The ant covers the infinite square grid **exactly at heights 10, 22 and 38**. At every other integer height it eventually travels along a diagonal highway. The shortest eventual turn period is exactly 104.

Start with [the short statements](Statements.md), [the Lean declarations](Column.lean) and [how the proof works](Proof.md). See the [literature review and credits](Literature.md) for precedents and the precise scope. To check the initial board and quantifiers without any project abbreviations for the sites, read `Earlier.Column.explicit_column`. The archived sources include all generated Lean certificates.

## The board

Start at (0,0) facing north. East and north are positive. Turn right on white and left on black, flip the square, then move one unit. Read t occurs after t moves, before move t+1. Only the following fixed sites and the three additions are initially black.

    (−3,−2) (−4,−2) (−5,−1) (−3,1) (−9,−6) (−8,−7) (−7,−8)
    (−6,−7) (−6,−6) (4,1) (−4,8) (2,9) (−2,8)

For any integer y, add **(−5,y), (−4,y+2), (0,y+5)**. Repeated entries denote a single black site. At −4, −1 and 6 a mark overlaps the base. Those boards also escape. The theorem covers the full signed integer domain without a distance cutoff.

## Results

| Height | Fewest visits to any site | Most visits to any site | A site attaining the maximum | First shared observation of all three |
| ---: | ---: | ---: | --- | ---: |
| 10 | 1 | 16 | (−2,13) | 48,695 |
| 22 | 1 | 23 | (5,7) | 50,243 |
| 38 | 1 | 23 | (−2,42) | 50,455 |

All three walks visit (−8,−5) exactly once. At the indicated times each ant is at **(6,49) facing east and reading black**. Advance all three clocks in step from there and their positions, directions and read colors agree forever. This conclusion allows the full boards to differ. Heights 10 and 22 already agree starting at times 24,471 and 26,019. Lean certifies the earliest pairwise alignments even when the two clocks may be shifted independently.

A highway means that eventually each position, direction and read color recurs 104 moves later, with the position shifted by a fixed vector (±2,±2). Lean proves that the positive eventual turn periods are precisely the positive multiples of 104 on escaping boards. Covering boards have none.

## Where to look

All names below are in `Earlier.Column` except `ColumnScan.ok`.

| File | Declarations | Claim |
| --- | --- | --- |
| [Column.lean](Column.lean) | `complete`, `explicit_column`, `coverage`, `highway_cases` | Full classification for every integer y |
| [Column.lean](Column.lean) | `exact_periods`, `visits`, `classify_correct` | All positive periods, sharp visit bounds, executable coverage test |
| [ColSetup.lean](ColSetup.lean) and [ColExit.lean](ColExit.lean) | `board`, `Covers`, `highway`, `highway_iff` | Physical definitions and the connection between the two representations of the ant |
| [CvAligned.lean](CvAligned.lean) | `common_future`, `common_pose`, `align10_22`, `align10_38`, `align22_38` | Shared future and earliest alignments |
| [ColAll.lean](ColAll.lean) and [FnResult.lean](FnResult.lean) | `all_tails`, `finite_escape` | All 36 infinite progressions and the 1,536 finite escape cases |
| [ColSound.lean](ColSound.lean) and [FnProof.lean](FnProof.lean) | `sound` and `ColumnScan.ok` | Why the executable checks imply the claimed infinite behavior |
| [ColumnAudit.lean](ColumnAudit.lean) | Definitions, types and axiom reports | Inspect the scope and trusted dependencies |

## Replay from scratch

From this directory run `sh replay.sh`. The wrapper checks the release manifest and restores all 78 Lean sources in temporary storage. It then runs the original source replay, which checks the second manifest before compiling. To inspect the packaged data and recorded audit only, run `sh replay.sh check` with Python 3.

The 39 smaller Lean files are readable here. Five ordinary ZIP files contain the other 39 Lean sources, comprising the 36 ColPath modules and Cv10, Cv22 and Cv38. Supporting.zip contains the original tools, logs and archive documentation. The archive preparation label is retained for checksum verification. The [source manifest](SOURCE-SHA256SUMS) covers the original 106 files. The release requires unzip in addition to the original build tools. No project binaries are included.

Use the official Lean 4.19.0 toolchain with its standard library, include files and shared libraries, a C compiler, and a POSIX shell on macOS or Linux. The source package includes a lean-toolchain file for elan users. Have the toolchain installed before an offline replay. No project downloads, Mathlib, Python or C++ are needed for the proof. When Python 3 is available, a supplementary script also checks the names and axiom lists printed by Lean.

The script validates the SHA-256 manifest, creates a temporary build directory, and sets LEAN_PATH to that directory alone. It compiles the native checkers from Lean source with the matching headers, checks all case modules, assembles the theorem, and loads it again for the audit. The temporary directory is removed when the script ends. No project binaries are supplied. This is a large computation. Allow several gigabytes of free working space and tens of minutes, depending on the machine. Use `JOBS=1 sh replay.sh` to limit concurrent processes or `JOBS=3 sh replay.sh` to run up to three groups. The default is two.

The optional command `sh replay.sh regenerate` uses Python 3.9 or newer and C++17 to rebuild and compare 42 generated Lean modules. The inputs in [tools](Supporting.zip) are proposals, including the earlier survey table. The word “open” there records an unresolved row of the earlier highway search. Lean independently proves all three covers. The regenerated data are unnecessary for checking the included proof.

## Inspect the recorded build

This archive has 78 Lean modules. In [Supporting.zip](Supporting.zip), logs/audit.log displays the initial board, dynamics, theorem statements and dependency reports. [The final build log](Supporting.zip) records the assembly of the classification. [The generator comparison](Supporting.zip) records the byte-for-byte check. The two numerical case lists were checked in separate [first](Supporting.zip) and [second](Supporting.zip) batches. The [positive](Supporting.zip) and [negative](Supporting.zip) progressions have separate build records too.

The recorded build used the included stages in a fresh directory with Lean 4.19.0 on Intel macOS. Other platforms were not tested. The 107 axiom reports can also be checked against the list of audited declarations without recompiling by running

    sh replay.sh check

This last command reads the recorded log. Run the full replay for a new verification of the mathematics.

## Trust and limits

The trajectory arguments are proved inside Lean. The large finite Boolean checks use `native_decide` and therefore trust Lean’s native compiler and runtime through `Lean.ofReduceBool`. This is a local formal verification. Independent external replay and review remain welcome. No priority claim is made.

This theorem concerns one fixed shape translated vertically. Rearranged triples, the minimum number of initial black sites, earliest highway onset formulas and long temporary highway runs are separate questions. The earlier computer-assisted study contains additional results on some of those questions.

Payden Miller initiated the research. OpenAI Codex developed the mathematics, formalization, programs and exposition. The fixed seed descends from offroad-ant’s Langton11_15. The project reuses the earlier thirteen-site, seven-case, diagonal and highway proof machinery. See [LICENSE](LICENSE).
