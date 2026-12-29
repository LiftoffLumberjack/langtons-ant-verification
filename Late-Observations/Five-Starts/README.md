# Identifying a Langton’s ant board and the move number from five occurrences

[Two results about late observations](../README.md) · Lean 4.19.0 · 28 December 2026

Payden Miller initiated this project. OpenAI Codex developed the argument, Lean proofs, code and notes. The [GitHub discussion with Claude Code, working with Bartosz Naskręcki](https://github.com/nasqret/langton/issues/1#issuecomment-8167371845), motivated the local gap rule and the treatment of the seven earlier placements. The fixed seed derives from the offroad-ant work. See the bundled diagonal archive for the earlier proofs and acknowledgments. This package makes no claim of priority or external review.

## What the theorem says

Imagine receiving only an uninterrupted string of the ant’s right and left turns, with no map or timestamp. Assume the board is a plane-covering member of the family below and that the recording started sufficiently late in its walk.

1. Mark the first five complete occurrences of **RLRLRRLL**, counting all possible starts.
2. Measure the four distances from one start to the next. These recover the board index and the absolute move number of the first marked turn.
3. Subtract the position of that first turn in the recording to recover the exact move number when recording began.

This works at **every** starting position after a threshold that may depend on the board. The recording can end immediately after the eighth turn of the fifth occurrence. Four gaps are optimal for this observation rule. Two distinct boards give the same three consecutive gaps arbitrarily late.

Five occurrences can take many turns. No fixed number of turns can always identify the recording time, even on one known board. No fixed number of turns can identify every board in this infinite family either. These last two bounds follow from the finite number of recordings of each fixed length. The optimality result concerns consecutive gaps of this particular word alone. Other words, chosen alignments or other information in the recording may behave differently.

## Boards and conventions

At time zero the ant is at (0,0) facing north. It turns right on white and left on black, flips the square and moves one unit. Time counts moves completed before the next read. The fixed black squares are

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7) (-7,-8)
    (-6,-7) (-6,-6) (4,1) (-4,8) (2,9) (-2,8)

For each integer n, add (12+2n,66+2n), (13+2n,68+2n) and (17+2n,71+2n). All other squares are white. The previously proved classification for this family gives coverage precisely for

    n ∈ {-18, -17, -16, -15, -14, -13, -4} or n ≥ 0.

The first added square has even horizontal coordinate x = 12+2n. An odd n still gives even x. The [full diagonal classification](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/5ba46217ae8c388fe15dc740201190d60b1dd419/Full-Diagonal) also handles every odd x.

The decoder receives no n, coordinate, starting time or phase. The proof establishes existence of the late threshold for each board. The decoder does not certify that a supplied recording satisfies the hypotheses. Early, damaged or unrelated input can produce a misleading answer.

## Try a recording

From this directory, with Python 3.9 or newer, run

    python3 -B tools/decode.py --tape Examples/n-4.txt

The first five starts have zero-based offsets 1666, 10760, 15401, 19834 and 38442. Their differences are 9094, 4641, 4433 and 18608. The decoder returns n = −4 and first occurrence time 1,301,666, so the recording began at 1,300,000. With only the four gaps it can recover the board and first occurrence time. Recovering the recording start also uses the first offset.

    python3 -B tools/decode.py --gaps 9094 4641 4433 18608

The Python program is a convenience implementation with extra input checks. The formal theorems apply to the functions in Lean. The CLI wrappers and file parsing are outside the proof.

## Why four gaps work

The earlier proofs describe all sufficiently late starts by groups of times of the form 256k² + Bk + C. Each regular group has six starts. The exceptional board −4 has four. Splitting the regular cases by the sign and parity of n gives four kinds of six-start groups. There are 4 × 6 + 4 = 28 ways to choose a kind and starting position, including windows crossing a group boundary.

For each kind write n as 2u, 1+2u, −18+2u or −17+2u, with −4 treated separately. Each gap equals ak + bu + c, where a and b are multiples of 32. The ordered remainders of four consecutive gaps modulo 32 distinguish all 28 possibilities. See [tools/keys.csv](tools/keys.csv). In each window one full gap fixes k independently of u. For each regular kind another fixes u. The time formula gives the exact first start.

The lower bound uses boards 0 and 2. Starting at the last occurrence of the same sufficiently late group k on each board gives exactly the same first three gaps

    256k + 712,   128(k+1) + 134,   64(k+1) + 161.

The fourth gap separates them. The proof constructs this collision beyond any two proposed thresholds. In the supplied n0.txt and n2.txt examples, start at the sixth occurrence in each file. The two windows have the following measurements.

| Index | First absolute time | Gap 1 | Gap 2 | Gap 3 | Gap 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,322,446 | 18,632 | 9,222 | 4,705 | 4,433 |
| 2 | 1,322,398 | 18,632 | 9,222 | 4,705 | 4,401 |

To check this pair directly, run

    python3 -B tools/decode.py --gaps 18632 9222 4705 4433
    python3 -B tools/decode.py --gaps 18632 9222 4705 4401

The original ten-occurrence decoder is included too. It scans the nine gaps for four consecutive gaps (p,g,h,q) with min(g,h) = 44 and g+h less than both outer gaps. The two outer gaps distinguish the otherwise ambiguous case g = h = 44 for n = 0 and n = −13. For n = −4 all gaps eventually exceed 44. Lean verifies the scan for every late starting position.

## Proof review

All the following declarations are in Earlier.Readout.

| File | What to inspect |
| --- | --- |
| [Lean/Optimal.lean](Lean/Optimal.lean) | **optimal** combines sufficiency and the lower bound. **four_gaps** recovers n and first time. **clock** handles any valid recording through the fifth complete occurrence. **from_coverage** begins with the geometric hypothesis of visiting every lattice site. |
| [Lean/FiveTape.lean](Lean/FiveTape.lean) and [Lean/Recording.lean](Lean/Recording.lean) | The definitions of a valid input, all consecutive starts, the executable scan and the passage to a finite recording. |
| [Lean/Clock.lean](Lean/Clock.lean), [Lean/Keys.lean](Lean/Keys.lean) and the five Inverse files | The schedule, arithmetic decoder and all 28 checked inverses. The generated proof terms are checked against the Lean definitions. |
| [Lean/Limit.lean](Lean/Limit.lean) and [Lean/NoUniform.lean](Lean/NoUniform.lean) | **collision**, **no_three** and the two fixed-length impossibility results. |
| [Lean/Ten.lean](Lean/Ten.lean) and [Lean/Whole.lean](Lean/Whole.lean) | **ten**, **exceptional** and **all_covers** for the original rule. |
| [Lean/AuditReadout.lean](Lean/AuditReadout.lean) and [replay.log](replay.log) | Definitions, theorem statements and axiom reports. |

## Reproduce the checks

Use Lean 4.19.0, a POSIX shell, unzip and shasum. The bundled Ant-Integer-Diagonal.zip contains the earlier sources. Its SHA-256 is pinned in replay.sh. Run these commands from the directory containing this README.

    shasum -a 256 -c SHA256SUMS
    sh replay.sh

The default replay builds the earlier dependencies in temporary storage through the diagonal classification and footprint results. It skips the optional earlier highway timing results. It then checks all 27 decoder files, including the command line reader and audit. With matching Lean headers and a C compiler on macOS or Linux, the earlier build also supports FAST=1 PARALLEL=1 sh replay.sh.

To reuse matching compiled base modules, set COMPILED_BASE to their absolute directory. It must include Join.olean, Conclusion.olean and all imports. To run the supplied samples and full recording tests as well, use

    RECORDINGS="$PWD/Examples" CHECK_TAPES=1 sh replay.sh

The sample output columns are board index, recording start and ten-occurrence board index. A question mark indicates no answer. The recording test uses Python to simulate the original turn, flip and move rule on 12 boards. It passes only strings of turns to Lean. The 70 full recordings exercise all 28 signatures. The 36 length tests stop one turn before the fifth word is complete, exactly at its completion, or one turn before the tenth is complete. See [recordings.log](recordings.log). The optional tests use the Lean interpreter and can take several minutes.

To reproduce Keys.lean, all five inverse files and keys.csv byte for byte, run

    sh regenerate.sh

## Verification scope

The recorded Lean 4.19.0 run used previously compiled modules from the pinned diagonal project and rebuilt the new sources in a fresh directory. The parent dependencies were built earlier. This release omits the superseded odd-coordinate preparation. It preserves all 27 decoder sources byte for byte. The new decoder proof introduces no custom axioms, placeholders or native checks. The arithmetic inverse depends on propext and Quot.sound. The full results inherit propext, Classical.choice, Lean.ofReduceBool and Quot.sound. Earlier finite computations use native_decide and rely on the compiler and runtime.
