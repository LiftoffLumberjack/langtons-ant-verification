# Which twelfth marks could still produce complete coverage?

**Review draft.** For the fixed eleven-square Langton’s ant start S in [the proof](Argument.md), adding one black square can produce complete coverage only in the progressions listed in [remaining.csv](remaining.csv). Of the 24,933 original rays, **16,212 are fully excluded and 8,721 remain wholly or partly open.** A retained entry indicates a gap in these proofs. It is not evidence of a cover.

The earlier density-one result in [Sweep/Proof.md](Sweep/Proof.md) is the main asymptotic result. This extension gives a smaller, explicit search set. It does not determine the minimum over arbitrary starting configurations. Even ruling out all remaining entries would settle only the branch with the ten fixed marks described in [Sweep/README.md](Sweep/README.md), assuming its earlier reduction.

## Exact intersection with the previous inventory

| Original inventory | Fully excluded in this pass | Partially excluded | No additional exclusion | Total |
| --- | ---: | ---: | ---: | ---: |
| Main-family boundaries | 9,320 | 0 | 7,341 | 16,661 |
| Special rays | 6,892 | 826 | 554 | 8,272 |
| Total | 16,212 | 826 | 7,895 | 24,933 |

Each row in remaining.csv has the form family, x, y, dx, dy, open_mask. Use q = (x + k dx, y + k dy) for integer k ≥ 0. Only consider the row when bit k modulo 8 is set in open_mask, with the low bit numbered zero. Thus a mask of 255 keeps all placements. Family 0 denotes a special ray. Respecting these masks gives 66,825 surviving residue classes out of 199,464. Every possible cover in this experiment occurs in this search set, subject to the inherited results below.

The earlier bound of 15,244 used worst-case thresholds. This count intersects the certificates with the archived rows directly. The special-ray checker works on a larger set of 8,688 off-axis and off-diagonal rays, 416 of which had already been removed. It closes 7,293 there, of which 401 were already absent from the inventory. Hence the figure of 6,892 in the table.

## What to review

The proposed proof relies on the first-read and color recurrence arguments of the earlier work in Sweep. The new family checker covers 95 of 128 families for all L,H ≥ 32. Its 223 representatives comprise 79 period-one cases, 56 period-two cases over 14 families, eight additional rectangles for families 24 and 32 at H ≥ 52 and 80 one-dimensional checks for their smaller H. The 33 other families keep their earlier thresholds.

The ray checker produces 10,774 certificates for residue classes. The mathematical questions most worth an independent check are whether the inserted bands always give disjoint images, whether matching chronological crossings preserves every local flip history, and whether the finite contact-board checks imply equality at every scale. [Argument.md](Argument.md) explains the extension. The two example programs share logic, so independent implementations would add evidence.

## Reproduce

Run from the directory containing this file using Python 3.9 or later with assertions enabled and Node.js. The replay used Node.js v24.23.0. No external Node packages are needed.

```sh
python3 -B Sweep/verify.py --quick
node families.cjs > families.log
node rays.cjs Sweep/rays.txt Sweep/limits.txt --open --log > rays.log
python3 -B recount.py --csv
```

The first command checks saved receipts and the earlier manifest. See Sweep/README.md for the more expensive C++ and finite-box replays. The two Node commands perform the new checks. The Python recount reconstructs the masks from the certificate log and checks every kept entry against the comparison output. It is a second count of the same proofs. It cannot validate the mathematics on its own. Reference logs and the CSV are included. The commands above replace the logs and CSV in the working copy.

The Sweep directory was extracted from Ant-Sweeps.zip, SHA-256 a0f65d91e927dfda456f455c431f0be57ff8c5ce3dd36156c0e6df2c24d51bfc. The new programs are the two code blocks from the private working note on the 95 families. This draft is for independent review.

