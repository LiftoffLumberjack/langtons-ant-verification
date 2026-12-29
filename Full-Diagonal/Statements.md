# The complete diagonal in one page

**Model.** Start at (0,0) facing north, turn right on white and left on black, flip the square and move one unit. Time t counts completed moves before the next read. For any integer x use the [13 fixed black squares](tools/seed) and (x,x+54), (x+1,x+56), (x+5,x+59). All other squares start white. The old index n gave x = 12 + 2n.

**Classification.** These 16 marks are distinct. Every site is visited exactly when x is even and either x ≥ 12, −24 ≤ x ≤ −14 or x = 4. Each site on a covering walk is visited 1 to 12 times. The two extremes are attained at (−2,2) and (−1,−4). Every other placement misses sites and eventually repeats with a fixed shift (±2,±2) every 104 moves, preserving heading and read color.

**Onset and period.** For a positive integer P and a time T, the turns from T have period P if and only if the placement escapes, T is at least its first highway time and 104 divides P. The earliest escape is unique at x = −38 after 20,480 moves. Among odd x it is unique at x = −27 after 21,599 moves.

**Adjacent placements.** For every even x ≥ 12 compare x with either x−1 or x+1. The first covers and its neighbor escapes. Both make the same first S turns, where S = 16x² + 1826x plus 51720 when 4 divides x and 51688 otherwise. Their positions, headings and visit counts agree through time S. Their reads differ there at (x,x+54) facing north. Consequently no fixed length of initial turn record determines coverage over this family.

## Review in Lean 4.19.0

All declarations below are in the namespace `Earlier`. Start with [the expanded definitions](audit.log) and [the initial agreement audit](agreement-check.log).

1. [OddSetup.Combined](Lean/OddConclusion.lean) spells out the quantifiers. [OddSetup.odd_escape and complete](Lean/OddAll.lean) close the 269 individual odd cases and five symbolic routes, including both parities of m on the −255−4m progression.
2. [FullDiagonal.full](Lean/FullDiagonal.lean) combines coverage, escape, exact timing and the period equivalence. See [the definition of Exact](Lean/OddTiming.lean), [the period proof](Lean/OddPeriod.lean), [the odd formulas](Lean/OddRanges.lean) and [FullDiagonal.classify_correct](Lean/Classify.lean).
3. [Agreement.exact_contact](Lean/Agreement.lean) and [Agreement.first_difference, no_fixed_recording and million](Lean/Divergence.lean) prove the neighbor comparison and its consequences.

From this folder run the following with a clean environment and no precompiled project modules. The pinned [parent archive](Ant-Integer-Diagonal.zip) supplies all 95 earlier Lean files. The scripts unpack it automatically. The 37 files in [Lean](Lean) build on that source.

```sh
shasum -a 256 -c SHA256SUMS
sh replay.sh
```

See [the replay guide](README.md#reproduce-the-result) for the faster native build, example queries and regeneration. Finite checks use `native_decide` and trust `Lean.ofReduceBool`, including the compiler and runtime. The [local checks](README.md#what-was-checked-locally) were run in stages. The theorem concerns only these translations along this diagonal. It leaves the minimum covering seed size open.
