# Computational checks and data dictionary

The files in this directory accompany Sections 1–7.1 of *Complete coverage and one-cell steering in Langton’s ant*. “Every square, or a highway?” is the title of the interactive experiment. All tests use north as positive y and count completed moves before a read. The ant turns right on white and left on black, toggles that square, then moves one unit.

## Try a single coordinate

Run these commands in this directory with Python 3.9+ and assertions enabled.

    python3 lookup.py 12 17
    python3 lookup.py 1000000000000 1000000000000
    python3 lookup.py --test

The first command gives the original walk’s visits to (12, 17), beginning at 5,483. The second gives four visits using formulas. It does not simulate the walk to that distance. The last compares small cases against direct simulation.

## Rebuild the tables

    python3 verify.py
    python3 Ant-Crosscheck.py

The first command runs the Python tests, compiles the C++17 sources with c++, checks the HTML map and compares regenerated tables and transcripts to the supplied files. It builds in a temporary directory. The second uses a separate partition of the plane, with 21,632 regions including 3,200 unbounded regions. The combined wrapper in the parent directory compares its output to crosscheck-output.txt.

## Read the survey

Each row in survey.csv is a separate change to the same starting board. The radius-50 square contains 10,201 sites. The 15 initially black sites are excluded.

| Field | Meaning |
| --- | --- |
| x, y | Position of one added black cell, measured from the initial ant. |
| first_read | Time of the first read of that cell. Both walks arrive in the same pose. |
| exit | Direction certified by the translated-block test. A question mark means the finite search stopped without that certificate. |
| steps_tested_after_contact | Number of moves checked from contact until certification or the 500,000-move cap. |
| periodic_offset | Start of the recorded 104-periodic read tail relative to first_read. A value of −1 marks the unresolved group. |

The 10,098 certified escapes break down into 2,317 northeast, 2,499 northwest, 2,220 southeast and 3,062 southwest. The 88 question marks are precisely the coordinates in detour-times.csv. For these, rejoin.py tests a common future and verifies coverage. Subtract old_duration from new_duration for the shift. The shifts are +16 in 45 cases, +12 in 21, −28 in 21 and +4 in one. The formal proof checks these 88 witnesses. The finite proportions describe this box alone.

## What the checks cover

- check.py validates the baseline turn schedule against the rule, visits and escape rays. lookup.py indexes visits. detours.py checks eight coverage-preserving families.
- strips.py checks the nine families for Proposition 6. [Strips.md](Strips.md) gives the argument linking finite computations to unbounded strip lengths.
- audit.cpp uses another transcription and direction vectors. It checks 68,140,440 baseline moves, 2,048 ray placements and 315 strip placements. These are finite tests.
- survey.cpp branches at first contact. Its eight-block separation criterion is explained in Section 6. rejoin.py uses the baseline chart to test all remaining cases.
- replay.cpp decodes the map from Ant-Experiment.html, starts each permitted branch again from move zero and compares finite traces. It also checks the excluded sites.
- Ant-Crosscheck.py covers the baseline visit bounds and four escape rays. Its scope excludes the density lower bound and box classification.

To report a discrepancy, record the initial mark, first differing pre-move time, positions, incoming headings, read colors, command and tool versions. A disagreement can reveal an indexing or transcription error even when the eventual outcome matches.
