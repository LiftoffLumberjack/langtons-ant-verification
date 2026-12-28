# Identifying a walk from one eight-turn pattern

Suppose an observer records a 1 at time t if the eight turns beginning at t are **RLRLRRLL**, and a 0 otherwise. The observer keeps a bit for every time, including the zeros. This infinite record uniquely determines the index n and the time recording began. The conclusion allows each observer to skip a different finite prefix. This theorem gives no fixed observation length for finite recordings.

## What to count

A distance d recurs if pairs of starts exactly d moves apart occur arbitrarily late. A *consecutive* gap additionally requires d > 0 and no start strictly between the pair. In either definition, d remains fixed as time advances. Large distances that keep changing can occur between successive matches.

Let i be any nonnegative integer and define

| Member | G, the largest recurring separation | Recurring consecutive gaps |
| --- | ---: | --- |
| n = 2i | 88 + 32i | 44 and 44 + 32i |
| n = 2i+1 | 196 + 32i | 44 and 152 + 32i |

The set of all recurring positive separations is exactly **{44, G−44, G}**. The consecutive gaps form **{44, G−44}**. At n = 0 the two consecutive values coincide. The unrestricted formal definition also allows zero, where the two observations use the same start.

| n | Board | Consecutive | All positive |
| ---: | --- | --- | --- |
| 0 | Earliest in the uninterrupted progression | 44 | 44, 88 |
| 1 | Second | 44, 152 | 44, 152, 196 |
| 9 | First published | 44, 280 | 44, 280, 324 |
| 10 | First suggested twin | 44, 204 | 44, 204, 248 |

The two values of G modulo 32 are 24 and 4. These determine the parity of n, and the corresponding row then gives i. Discarding any finite prefix preserves all recurring separations. Once n is known, identical records beginning at distinct times would give an eventual positive period p. In an arbitrarily late pair separated by G, move the second start forward by p. This would make G+p recur, a contradiction. This proof of uniqueness does not use the geometric argument based on columns of nine visits.

## How to identify the board from a late recording

The following rule needs only a finite observation, provided it is made sufficiently late. A start means that the eight-turn word begins there. Times count moves from zero.

1. Look for a start t with **no** start at t−44 and a start at t+44. The recording must include t−44.
2. Find the first start s strictly after t+44. Measure m = s−t.
3. If m is 24 modulo 32 and at least 88, return n = 2((m−88)/32). If m is 4 modulo 32 and at least 196, return n = 2((m−196)/32)+1. Other results cannot be a valid late reading.

For every board there is a threshold after which each such reading succeeds, and there are arbitrarily late opportunities. No test for reaching that threshold is supplied. An early reading can be misleading, even if it gives a plausible index. Direct simulation on board 0 finds starts at 89,862, 89,906 and 94,942, with none at 89,818 or strictly between the last two starts. The span 5,080 would give board 312. This counterexample is a reproducible finite computation outside Lean. Three selected starts identify the board under the stated condition. The separate uniqueness result for the recording time uses an infinite record.

The proof uses the three-match group below. At sufficiently late times, two starts separated by 44 must occur in this group. The only ambiguity is the first board, where both gaps are 44. The look-back excludes starting on the middle match. The next match after the second selected start is therefore the end of the group and m = G. If arbitrarily many groups had a start 44 moves before the group, G+44 would recur, contradicting maximality.

Run `python3 tools/decode.py --turns turns.txt` on a file containing just R and L with optional whitespace. The reported times are relative to the first recorded turn. For a self-contained example run `python3 tools/decode.py --demo`. For a 100-board comparison with a C++17 simulator run `python3 tools/decode.py --check`. [demo.log](demo.log) records both tests. The Python implementation reports candidate readings. Lean verifies the underlying mathematical rule.

## Why six formulas suffice

Write w = 38 + 2n = 4z + d as in [Proof.md](Proof.md), with z ≥ 10. The Even table has d = 0 and **odd n**. The Odd table has d = −2 and **even n**. For a given board, every sufficiently late start has one of the following six times for an integer k ≥ z+60. Conversely, each listed time for every such k is a start. A cell contains the three coefficients (b,c,f) of

```
T(k,z) = 256k² + b k + c + f z.
```

| Slot | Even table | Odd table |
| --- | --- | --- |
| A | (728, −682, −48) | (728, −626, −48) |
| B | (984, −346, −48) | (984, −354, −48) |
| C | (728, −558, −80) | (984, −122, −80) |
| D | (728, −514, −80) | (984, −78, −80) |
| S | (856, −548, −48) | (856, −492, −48) |
| E | (920, −387, −48) | (920, −331, −48) |

1. The verified visit chart gives only finitely many visits in the box of radius 4z+120. After the last one, every read takes place outside it. For every symbolic event there, the checker must either certify a mismatch or show that its time is in the schedule. The probe follows chart entries one move at a time. The proof connects its result to the actual eight reads.
2. To prove existence, split z into 10 through 29 and the expression 30+u. Take k = z+60+v for unrestricted nonnegative u and v. For each of the six times, the checker finds a matching start among six proposed locations. The soundness proof transports these witnesses to real times on the infinite walk.
3. Each group at k fits inside the interval from 256k²+728k−80z−1000 to 256k²+984k. For fixed z, the space between successive intervals tends to infinity. Within a group, times with different linear coefficients also separate. A fixed positive distance occurring arbitrarily late thus comes from a common coefficient. The only repeated coefficient occurs in the triple C, D, A for Even or C, D, B for Odd.
4. The first separation in this triple is 44. Its full span is 32z−124 for Even and 32z−232 for Odd, giving G above. The middle start occurs for every sufficiently large k. The other three times cannot intervene once k is large enough. This proves both gap sets, including the case G = 88.

## What Lean checks

The namespace is Ant.Mark. The statements are about the actual ant starting from the specified black sites.

| File | Role |
| --- | --- |
| [WordCheck.lean](WordCheck.lean) | Word, probes, schedule and finite tests |
| [WordEven.lean](WordEven.lean) and [WordOdd.lean](WordOdd.lean) | Computations for the two tables |
| [WordSound.lean](WordSound.lean) | probe_ok, classify and complete |
| [WordTimes.lean](WordTimes.lean) | Eventual exclusion of other times and largest_gap |
| [WordRigid.lean](WordRigid.lean) | Injectivity and equal recording times |
| [WordResult.lean](WordResult.lean) | word_spacing, rigid_flags, flag_difference and via_flags |
| [WordSpectrum.lean](WordSpectrum.lean) | family_schedule and gaps, including consecutive starts |
| [WordDecode.lean](WordDecode.lean) | Trigger, Reading, decoder, decode_code and identify_from_reading |
| [WordAudit.lean](WordAudit.lean) | Statement checks, examples and dependencies |

## Additional checks

The C++ program in [tools/word.cpp](tools/word.cpp) uses the same visit data with separate arithmetic. It checks 197,120 symbolic sites and 798,748 possible starts. It verifies both positions and times outside a finite region for each z. The six proposed positions in A, B, C, D, S, E order are

```
(−1,4k+1)   (7,4k+3)   (w−19,4k+1−d)   (w−25,4k+1−d)
(−10,−4k−6)   (4k+1,−4).
```

The program selects cases whose minimum coarse radius exceeds z by at least 14. This includes all actual coarse radii at least z+28. The difference from z contains at most two of the ordered gaps, and capping each at 14 retains at least 14 when the original sum is at least 28. The 48 and 49 starts in [word.log](word.log) count symbolic entries, each of which can stand for many actual starts.

A separate direct simulation in [tools/word-sample.cpp](tools/word-sample.cpp) follows the first 100 boards for seven million moves each. It counts only words wholly within the last four million moves. It computes predicted times directly from w, independently of the visit tables. All 34,213 observed start times matched the predictions, with no missing or extra matches. The comparison covers 399,999,300 possible word starts. For this finite check only, the program evaluates the polynomials for k from 0 to 200, including values below the formal cutoff. Larger k give times beyond the sample window. In [words.csv](words.csv), gap means G−44 and exact_starts counts verified predictions. At n = 0 the two frequency columns count the same events. The finite observations serve as a check on indexing and conventions. They are unnecessary for the proof.

```sh
sh tools/check-word.sh
sh tools/word-sample.sh | diff - words.csv
```
