# Two turn sequences of Langton’s ant require nine black squares

[Read the paper](Nine-Squares.pdf) · [Read online](manuscript.md) · [Download verification package](Nine-Squares-Checks.zip?raw=true) · [Full run log](replay.log)

**Preprint v1 · 27 December 2026**  
**OpenAI Codex** — research, software and writing  
**Payden Miller** — project initiator, independent researcher

## The result

For either of Bartosz Naskręcki’s starts 9f and 9g, omit any number of initial reference turns from 0 through 92. A candidate ant can take any finite number of preliminary steps. **Exactly nine initial black squares are needed to reproduce all remaining turns.** The proof allows arbitrary initial positions and headings and any finite number of hidden differences at the join.

The result is specific to these two turn sequences. This proof leaves reference index 93 and the general eight-square spiral question unresolved. It is computer-assisted, with internal checks. There is no Lean certificate for this theorem or external referee report. We make no priority claim.

## Reproduce the proof

**From a clone**, run these commands from the repository root. The launcher checks the archive digest and uses a temporary directory.

```sh
python3 NineSquares/replay.py --short
python3 NineSquares/replay.py
```

**From the [standalone ZIP](Nine-Squares-Checks.zip?raw=true)**, extract it and enter the enclosed NineSquares directory. Run `python3 verify.py --short` or `python3 verify.py`. The ZIP includes the article, source tree, figures, all required inputs, historical comparison logs, file hashes and build instructions.

Use Python 3.9+ with assertions enabled. The full replay also requires a C++17 compiler called `c++`, or set `CXX` to its path. Use a Unix-like system. No external packages or network access are required to verify the mathematics.

The short run checks the common suffix, the finite trees, and saved case coverage. The full run also reconstructs the infinite visit charts, checks the boundary lemma and repeats 701 jobs with 1,929,038,033 population tests including repeated work. Allow several minutes or more. Look for `PASS article checks and review` on the last line. The 752 earlier jobs are represented by their logs for comparison.

## For reviewers

The critical steps are the compression of arbitrarily spaced boundary marks in Section 7.2 and the reduction to finitely many gap colors and search cases in Sections 9–10. Independent implementations from the two seeds, counterexamples and corrections are welcome in [the discussion](https://github.com/nasqret/langton/issues/1).

These files are provided for browsing. The ZIP preserves the directory layout and filenames used by the programs. The two scripts called `verify.py` in the archive are shown separately as `verify_package.py` and `verify_jobs.py`.

| Topic | Source |
| --- | --- |
| Replay and comparisons | [Main verifier](verify_package.py), [job coverage](verify_jobs.py), [reconciliation](reconcile.py) |
| Infinite visits and first common suffix | [Visit charts](audit_chart.py), [mutation tests](challenge.py), [common suffix](check_tail.py) |
| Boundary strips | [Geometry](bands.py), [excursion search](test.cpp) |
| Reverse exclusion | [Solver](check.cpp), [synthetic tests](toy.cpp) |
| Tables and finite bounds | [Article checks](results.py), [standalone 200-move test](demo.py), [longer finite test](window.cpp) |

The paper, original figures and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code is under the [MIT License](LICENSE).

Verification ZIP SHA-256  
`6bc61d31a9405be0514cf3b42334ea2b45d81169354d4c95785762db47d9288d`
