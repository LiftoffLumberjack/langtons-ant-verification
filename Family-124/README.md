# Family 124 and the 24,933 rays

Payden Miller and OpenAI Codex · 29 December 2026

This is the plain-file edition of [the ray inventory](https://github.com/nasqret/langton/issues/1#issuecomment-8191675674) and [the nine-ray extension](https://github.com/nasqret/langton/issues/1#issuecomment-8193023014), including the earlier study under [Ant-Review](Ant-Review/). The question concerns adding one black square to the fixed eleven-square start S. **8,414 rows remain open in this inventory.** Each has infinitely many unchecked sites. A row is a geometric ray. A row can contain several unresolved arithmetic progressions.

## Proof and code

* [Family 124 proof](Proof.md) · [C++17 checker](Half124.cpp) · [four changed lines](Half124.patch) · [certificate](certificate.txt) · [36 separate walks](direct124.csv) · [direct simulator](direct124.cpp)
* [Turn schedule](Ant-Review/Sweep/TurnWords.md) · [first reads](Ant-Review/Sweep/FirstReads.md) · [recurrence and ordered crossings](Ant-Review/Sweep/Growth.md) · [original strip proof](Ant-Review/Sweep/Half.md)
* [Ray inventory method](Inventory-README.md) · [intersection code](sieve.py) · [finite walk checker](test.cpp) · [earlier scan correction](Correction.md). Apply that correction when reading the historical Jump proof.

The extension proves the stated onset formula for L divisible by four with L ≥ 144 and H odd with H ≥ 127. The lower thresholds suggested in [the independent experiments](https://github.com/nasqret/langton/issues/1#issuecomment-8193141129) are outside this certificate.

## Tables

| File | Contents |
| --- | --- |
| [rays.txt](rays.txt) | Original 24,933 rows, x y dx dy, starting at index zero along each ray |
| [remaining.csv](remaining.csv) | The 8,721 rows after the first exclusions. Their one-based data line numbers are source_row in subsequent tables |
| [progressions.csv](progressions.csv) | Finite and unbounded pieces before the new walk checks |
| [status.csv](status.csv) · [tails.csv](tails.csv) | Before family 124, 8,423 unbounded rows with 46,614 tails |
| [finite-only.csv](finite-only.csv) | All 55 finite-only rows, including row 309, with 3,204 sites in total |
| [finite-terms.csv](finite-terms.csv) | All 17,607 finite sites, including the 3,204 above, with source row, first read, elapsed certificate end and drift |
| [highways.csv](highways.csv) · [direct.csv](direct.csv) | 381,014 distinct tested sites and 11,870 cross-checks |
| [status-after-124.csv](status-after-124.csv) · [tails-after-124.csv](tails-after-124.csv) | After the extension, 8,414 unbounded rows with 46,605 tails |

The nine closed rows have source_row = 6925 + 2j, j = 0 through 8. In the status files finite_points records the historical finite count. In the finite walk tables elapsed_end counts moves from contact to the end of a passing block. It is not an estimate of the earliest onset. For large files use GitHub’s Raw view.

## Replay directly from this directory

Use Python 3.9+ and a C++17 compiler with assertions enabled. No downloads or ZIP files are required.

    python3 -B plain.py
    python3 -B plain_inventory.py

The first checks [SHA256SUMS](SHA256SUMS), the original schedule and first reads, the checker changes, both infinite certificates, the residual counts and all 36 direct simulations. The second reconciles the earlier inventory and finite receipts. Add --source to the second command to rebuild the progression counts or --walks to replay the full finite searches. The latter is much slower. These runs do not redo every historical exclusion.

The archive editions retain their original replay scripts and file names except that the extension README is now Proof.md, the inventory README and license have the prefix Inventory-, and the original checksum lists are Archive-SHA256SUMS and Inventory-SHA256SUMS. Use the plain commands above in this checkout. The older proof documents describe their original archive layouts.
