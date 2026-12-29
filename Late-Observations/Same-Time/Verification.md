# Checking the proof

## Rebuild from source

Enter Late-Observations/Same-Time and use Python 3.9 or later with Lean 4.37.1 and its bundled Std library. The lean-toolchain file pins the version for elan. No external Python or Lean packages are needed. Run this from the directory containing replay.py.

```sh
python3 replay.py --workers 2
```

The script checks SHA256SUMS and scans the Lean files for placeholder proofs, declared axioms and selected shortcuts. It then copies the Lean sources into a fresh temporary directory, compiles the 13-square proof and the new modules, and checks each dependency report requested by [Audit.lean](Audit.lean). A successful run ends with `PASS: 29 axiom reports.` The nine computational strips of the 13-square proof take most of the time. Use one worker to reduce peak memory use. No compiled Lean files are distributed.

Read [Result.lean](Result.lean) for the main statements and [Model.lean](Model.lean) for the observation model. The bound for a fixed time is in [Information.lean](Information.lean). As with any formalization, check that the definitions express the intended mathematical question.

## What was verified for this package

* [new-lean.log](evidence/new-lean.log) records a fresh build of all ten new proof modules and Audit, plus Core, Data, Tiles, Checked and Original from the 13-square proof. All 29 dependency reports list only Lean’s standard propext, Classical.choice and Quot.sound.
* The build used `python3 replay.py --reuse-base DIRECTORY` with the previous local 13-square kernel build. This option trusts the nine existing Strip0 through Strip8 object files. It compares all 14 base source files with the supplied directory and checks that newly built Core, Data and Tiles match its binaries byte for byte. Use only a trusted, compatible local build for this option.
* [base-sources.log](evidence/base-sources.log) records the source checks against the prior manifest. A separate rebuild was stopped after the first two strips also matched the cached binaries byte for byte. [prior-kernel.log](evidence/prior-kernel.log) is the original 13-square proof’s earlier audit. The full uncached replay above has not been run to completion for this package. Independent review is open.

## Optional numerical checks

A separate C++17 program starts each board from time zero, compares its trajectory to the reference for 400,000 moves and checks the predicted turn differences, exact rejoin and remaining colors. It tests 1,012 distinct starts at level 21. The simulation checks finite predictions only. The infinite conclusion follows from the Lean proof.

```sh
c++ -std=c++17 -O3 check.cpp -o check
./check
```

To test the viewer’s JavaScript without a browser, use Node.js 18 or later.

```sh
node test-viewer.js
```

This checks the three turn words, generated grid frames, controls, residual colors and sample level calculations using a mock document. It does not check the visual layout. Recorded results are in [simulator.log](evidence/simulator.log) and [viewer.log](evidence/viewer.log).
