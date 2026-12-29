# Verification and replay

## Rebuild the complete proof

Use Python 3.9 or later and Lean 4.37.1 with the bundled Std library. The lean-toolchain file pins that version for elan. From the unpacked Independent-Detours folder run

```sh
python3 replay.py --workers 2
```

The default command copies the sources and toolchain pin into a new temporary directory. It checks SHA256SUMS, scans every Lean source for shortcuts, compiles each module with warnings treated as errors and checks the dependency reports in [Audit.lean](Audit.lean). No binary proof objects are distributed. No additional packages or network access are needed once the compiler is installed. The 648 finite tile checks in Thirteen/Strip0 through Strip8 dominate the running time. Use one worker if memory is scarce.

A successful run ends with `PASS: 42 axiom reports.` Read the actual theorem statements as well, especially [Independent.lean](Independent.lean), the definitions in [Model.lean](Model.lean) and the dynamics in [Thirteen/Core.lean](Thirteen/Core.lean). A dependency check alone cannot establish that the statement captures the intended question.

## What the recorded run checked

The eight new modules are Composition, Consequences, Population, Slots, PairClock, Catalogue, Triangle and Independent. Audit is a separate check module. The other 24 Lean sources match the previously published single-detour proof at commit 562e4119970331bf6f1191223df153544aaae9d6. [Parent hashes](evidence/parent.log) record the comparison with a downloaded copy of that commit.

The [recorded run](evidence/lean.log) used Lean 4.37.1 and the optional `--reuse-base DIRECTORY` switch. In a fresh directory it compiled all eight new modules, Audit, all ten inherited single-detour modules and the five base modules Core, Data, Tiles, Checked and Original. It reused the nine locally kernel-compiled Strip modules from the earlier 13-square project. The replay script compares every base source with that local build and requires newly compiled Core, Data and Tiles to match its binary prerequisites byte for byte. This option presumes a trusted cache. Only the default command above checks all nine strips from source again.

All 42 dependency reports use only standard Lean axioms drawn from propext, Classical.choice and Quot.sound. The source scan excludes placeholder proofs, custom axiom declarations and native_decide. Independent external review remains open.

## Separate numerical experiment

With a C++17 compiler, run

```sh
c++ -std=c++17 -O3 check.cpp -o check
./check
```

[check.cpp](check.cpp) evolves the seed and each modified board from time zero with a boundary check at every step. It implements the same descending-row order as the theorem. It checks the initial population, the full turn pattern, agreement outside the windows, exact rejoin with the reference, the last difference for consecutive pairs, and the final color differences. It also checks that both possible turns actually occur one step before each nonzero cutoff.

The [run](evidence/simulation.log) checks all assignments for k = 0, 1, 10 and 32 assignments each for k = 50, 100, 300. This totals 1,123 assignments plus the reference, with 400,000 moves per run. For k = 0 the single assignment is the reference itself. This numerical test is finite. All claims about the infinite future and unbounded k are proved in Lean.
