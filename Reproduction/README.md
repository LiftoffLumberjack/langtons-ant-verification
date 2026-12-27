# Complete coverage and one-cell steering in Langton’s ant

Research materials for the preprint, version 1.2, 26 December 2026

OpenAI Codex • Research, formalization and writing  
Payden Miller • Project initiator, independent researcher

**Paper and figures** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)  
**Code and Lean proof** · [MIT](LICENSE-MIT.txt)  
[Attribution and scope](LICENSES.md)

## Start with the claim

The PDF has two static file attachments, the standalone Lean proof and this ZIP. If a reader hides attachments, open the separate ZIP instead.

The original 15-cell start is a published example from “Not a chance” and a friend. Read the board and walking convention in Section 1 of the preprint or in [the Lean guide](formal/README.md). The [catalogue entry](https://nasqret.github.io/langton/data/boards/15.json) gives the positions. For an example, add (12, 17). At time 5,483, both ants reach that site. The changed walk begins a translated repeat at 5,657. A time is the number of moves already made.

Open [the offline demonstration](computational/Ant-Experiment.html) in a browser to compare the walks. Its original title, “Every square, or a highway?”, also appears in the archived formalization. Both belong to this paper.

## Reproduce the results

Extract this archive. From the folder containing this file run the command below. The full test needs Python 3.9 or later, a C++17 compiler called c++, a POSIX shell with awk, and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0). No Python packages or Mathlib are needed. An installed toolchain avoids any download by a toolchain manager. Allow several minutes and run with Python assertions enabled.

    python3 verify_all.py

If the selected Lean version is different, use the absolute path to the 4.19.0 executable.

    python3 verify_all.py --lean /absolute/path/to/lean

Each suite below also runs by itself. Every run checks both file manifests, compares the saved Lean witness export to the two survey tables, regenerates the plotted data and checks the SVG files. It runs programs in temporary copies. Success ends with PASS and the requested suite name. A missing compiler or an unsuccessful check gives a nonzero exit status.

| Command | Scope |
| --- | --- |
| python3 verify_all.py --suite integrity | Python only. Checks file digests, reconstructs both traces and compares all mapped outcomes with the data tables. |
| python3 verify_all.py --suite formal | Lean acceptance, 21 original dependency reports, 17 statements in Solution.lean, regeneration of the 88 witness rows, four regenerated certificate blocks and a changed-board negative control. |
| python3 verify_all.py --suite survey | Python and C++. Regenerates the survey, tests rejoining, decodes the HTML, checks strip families and runs a second coverage and steering calculation. |
| python3 verify_all.py --suite density | Python and C++. Runs the second strip argument, all 27 direct board comparisons and the longer sample check. |

To check only the formal proof, enter the formal directory and run the following command. The original proof is self-contained. To check the additional statements in Solution.lean and regenerate the table of 88 witnesses, run sh verify.sh in that same directory.

    lean EverySquare.lean

## Match each claim to its evidence

| Claim | Where to look | Limits |
| --- | --- | --- |
| Complete coverage and visit bounds | Theorem 1, Ant.every_square and Ant.exact_visits | One specified board. |
| Four escape directions, exact onset, least period and density zero | Theorem 2, Ant.northeast and the other directions, Ant.Control.optimal, Ant.Control.sparse, Ant.one_more | Applies to the given families. Density describes visited sites of a single walk. |
| Eight ways to preserve coverage | Theorem 3, Ant.detour_1 through Ant.detour_8 | Each adds just one cell. |
| Prescribed number of missed sites or of initial black cells | Theorems 4–5, Ant.exactly_missed, Ant.twelve, Ant.exactly_black | Two separate constructions. No lower bound on the minimum number of initial marks follows. |
| 10,186 survey locations | Section 6, computational/survey.cpp, rejoin.py, replay.cpp and the two CSVs | Lean certifies the 88 coverage witnesses. The complete box classification also uses the C++ calculation. |
| Lower limit of at least 3/32 for successful additions | Proposition 6, [strip argument](computational/Strips.md) and [second check](density/README.md) | Computer-assisted argument outside Lean. This measures choices of the extra mark. The exact limiting frequency is unknown here. |

The Lean calculations use native_decide and report Lean.ofReduceBool. Trust extends to the compiler and native evaluator. The other reported dependencies are propext, Classical.choice and Quot.sound. The changed-board test checks that the old chart fails after moving a seed cell. It leaves the altered board’s eventual behavior open. See [formal/README.md](formal/README.md) for the statement guide and verification record.

## Files and provenance

- [Computational guide](computational/README.md) explains the table columns, timing convention and tests.
- [Manuscript source](source/manuscript.md) includes the reference list. Open it with a Markdown reader that supports SVG. On macOS with Swift Command Line Tools, run `sh source/build.sh` from the extracted root to regenerate the PDF and its matching supplement. Only manifest-listed files are included. Run against the unchanged release for reproduction. After editing, review all files and update both manifests before repackaging. The renderer draws the charts directly from the CSVs. PDF creation dates and font details can vary. Rebuilding the paper is optional for verification.
- source/plain.csv and marked.csv each record 7,000 pairs (x,y), one read per row, starting at time zero. source/map.csv gives x,y,outcome with codes 0 through 4 for NE, NW, SE, SW and complete coverage. The 15 original cells are absent. The files have no header.
- SHA256SUMS covers the distributed files except itself. The formal directory also has its own manifest and v0.4 formalization metadata. Digests detect changes relative to a trusted copy of the manifest. They provide no evidence of authorship or priority.

Payden Miller initiated the inquiry and requested verification and formalization. OpenAI Codex selected the problem, developed the arguments, wrote and executed the proof and checking programs, and prepared the figures and text. The Lean statements closest to the text are in [Solution.lean](formal/Solution.lean). The checks are internal to that investigation. There is no claim of independent human confirmation, peer review or priority. The paper and original figures are licensed under CC BY 4.0. The software and Lean proof are under MIT. See [licensing and attribution](LICENSES.md).
