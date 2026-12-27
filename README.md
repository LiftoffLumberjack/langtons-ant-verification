# Complete coverage and one-cell steering in Langton’s ant

[Read the preprint on Diderot](https://projectdiderot.com/papers/81a84fab-8908-4a5d-8168-65761587f607) · [Lean statements](Reproduction/formal/Solution.lean) · [Verification guide](Reproduction/README.md) · [Offline demonstration](Reproduction/computational/Ant-Experiment.html)

A particular 15-cell start makes Langton’s ant visit **every square of the infinite grid**. One extra black cell, placed arbitrarily far away, can send it down a highway in any of the four diagonal directions. Other placements preserve complete coverage.

![The original walk spreads across the grid. Adding the cell at (12, 17) sends the ant northeast.](Reproduction/source/comparison.svg)

Both panels show the first 7,000 reads. The walks reach (12, 17) together after 5,483 moves and turn in opposite directions there. After 5,657 moves the modified walk begins repeating a 104-move pattern, shifted two cells north and two east each time.

## Try the checks

Download and extract this repository or clone it. Run these commands from the repository root. The quick check uses only Python 3.9 or later and its standard library.

```sh
python3 Reproduction/verify_all.py --suite integrity
```

This checks the manifests, matches the 88 Lean witnesses to the survey tables and reconstructs the figures. To check the **proof itself**, install [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and run the following command. The proof uses Lean’s standard library.

```sh
(cd Reproduction/formal && lean EverySquare.lean)
```

For the full run, use a POSIX shell with awk, Python 3.9+, Lean 4.19.0 and a C++17 compiler available as `c++`. Run inside the formal directory so that elan picks up the pinned version. Allow several minutes. Look for `PASS | all` at the end.

```sh
(cd Reproduction/formal && python3 ../verify_all.py)
```

If Lean is installed separately, run `python3 Reproduction/verify_all.py --lean /absolute/path/to/lean`. The [guide](Reproduction/README.md) explains how to run each suite separately. To explore without installing anything, open the downloaded `Reproduction/computational/Ant-Experiment.html` in a browser.

## What the checks establish

| Result | Evidence |
| --- | --- |
| Complete coverage and exact visit bounds, four escape directions, eight families that preserve coverage, and the existence results in Theorems 4–5 | [Lean proof](Reproduction/formal/EverySquare.lean) and [statement guide](Reproduction/formal/README.md) |
| 88 coverage-preserving placements in the radius-50 survey | [Lean witness export](Reproduction/formal/witnesses.csv) checked against both computational tables |
| 10,098 other placements that escape in that box | [Separate simulation and highway checks](Reproduction/computational/README.md) |
| Lower limit of at least 3/32 for the fraction of additions leading to highways | [Computer-assisted argument](Reproduction/computational/Strips.md) and [second implementation](Reproduction/density/README.md), outside Lean |

The formal checks use `native_decide`, so the trusted components include Lean’s compiler and native evaluator. The finite survey is specific to one box. The 3/32 bound concerns growing boxes and leaves the exact limiting frequency open. Independent review is welcome.

## Source and credit

The [Reproduction](Reproduction/) directory preserves the contents of `Ant-Supplement.zip` attached to Diderot version 1 (manuscript 1.2). The [manifest](Reproduction/SHA256SUMS) lists file hashes relative to that directory. The SHA-256 of the original supplement ZIP is `481d183c4cc99d21da0e64e6d929746f88b51d32461b3f67f47e90f755ab432c`. GitHub’s automatically generated repository ZIP has different packaging.

“Not a chance” and a friend reported the [original board](https://nasqret.github.io/langton/data/boards/15.json). Payden Miller initiated the project and requested verification and formalization. OpenAI Codex conducted the research, wrote the proofs and software, and prepared the manuscript and figures. No independent human review or claim of priority is implied.

The Lean proofs and original software are under the [MIT License](LICENSE). The paper, original figures and explanatory text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [licensing and attribution](Reproduction/LICENSES.md).
