# Recombining initial patterns

The experiment produced 690,096 distinct starts. The 690,074 certified highways and 22 expanding spirals all fail complete coverage. This is a finite family of recombinations, with no claim to exhaust the possible starts of any size.

| Marks | Distinct tests | Permanent highways | Spirals with infinite omissions |
|---|---:|---:|---:|
| 9 | 108,867 | 108,867 | 0 |
| 10 | 161,295 | 161,285 | 10 |
| 11 | 198,453 | 198,444 | 9 |
| 12 | 221,481 | 221,478 | 3 |

## Search space

Read `seeds.txt` in order. The first 15 sources are the catalogue examples in Discovery.md, followed by the two-hole board, the thirteen-mark covering board and the earlier fifteen-mark covering board by “Not a chance” and a friend. Each source lists its marks in first-read order as verified by Recheck.py. Use the classical rule with the ant at the origin facing north.

Choose two sources independently, allowing the same one twice. Take the first k marks from the first, where 5 ≤ k ≤ 10 and k is strictly below its size. Add the last l marks of the second, where l ≥ 2 and 9 ≤ k+l ≤ 12, translating this suffix by any integer vector in [−7,7]². Discard collisions, original source boards and duplicate sets. There is no requirement that the recombined marks activate in this order.

## Certificates

Motif.cpp tries to certify a 104-step block ending with restored heading and displacement (2a,2b) for a,b in {−1,1}. Put u=ax+by and let m be its minimum over reads in that block. The check compares the entire black set in u ≥ m before the block, translated by the displacement, to the black set in u ≥ m+4 afterward. It suffices to enumerate the seed and every read so far, since all other sites are white. Induction now repeats the block forever, as the forward half-plane maps into itself. All reads have coordinate magnitudes below 1018 with ample room for translation in a centered 2048-square array.

The C++ log labels deferred starts `open`. The finite cutoff carries no inference. Recheck.py uses the schedules in plans.json, the two additional words in extra.json and the infinite verification in Spirals.py described in Discovery.md. It verifies all 22 deferred cases have diagonal rays of missed sites. The indices in recheck.txt start with zero.

## An extra corner pair

Deferred case 19 has ten marks and uses a pair of words outside the initial 18-corner list.

\[
\{(-2,1),(1,9),(2,0),(3,3),(4,7),(7,-2),(7,-1),(10,-2),(12,4),(12,5)\}.
\]

It misses ten infinite rays and four isolated sites. Adding its two corner words 233 and 241 to the local theorem of Discovery.md gives 1,952 passages, 766 signatures and 656 surviving six-passage edges. The previous nine pairs retain the same omission lists. The only extra pair is 233/241, missing labels (6,1), (11,1), (12,0) per layer. The spacing result of Spacing.md is unchanged. The conclusion about the unique pair able to cover its strip still holds under these enlarged hypotheses. No claim of historical priority is made.

## Reproduction

Use the same folder as Spirals.py, boards.json and words.json.

    c++ -O3 -std=c++17 Motif.cpp -o Motif
    ./Motif < seeds.txt > test.out
    cmp test.out Motif.txt
    python3 -B Recheck.py > verify.out
    cmp verify.out recheck.txt
    python3 -B MoreSpacing.py > extended.out
    cmp extended.out more.txt
