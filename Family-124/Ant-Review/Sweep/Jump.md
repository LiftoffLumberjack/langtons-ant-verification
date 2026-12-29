# A quadratic triangular scan in family 124

This is a supplement to the first-read and strip-insertion proofs. The ant starts at the origin facing north, turns left on black and right on white, flips, and moves one unit.

**Claim.** In row 11, sign +1, offset 10, put `c = lo`, `n = lo + hi`. Equivalently the added square is `(4 lo − 1, −4n − 24)`. For all integers `lo, hi ≥ 118` with **hi even or lo odd**, the perturbed ant eventually enters a period-104 translating highway and cannot cover the plane. The even-hi cases include a scan of precisely `(n+1)(24n+132)` steps. This certificate leaves lo-even hi-odd and the two marginal ranges with a parameter below 118 untreated.

Run in this directory, with Python and C++ assertions enabled.

```sh
python3 -B Sweep.py
c++ -O3 -std=c++17 Jump.cpp -o Jump
./Jump
```

The output `jump.txt` gives 18 representative pairs, the scan times relative to contact (−1 if unused), the certificate stop, highway displacement, cuts and tie width. Each pair extends by adding `(4i,6j)` for arbitrary nonnegative integers i,j. All bounds below apply at the representative. The inserted widths are 16i and 24j.

## One sweep

Put X = 12,16,…, M where M = 4n+12. Start at (X,1) facing west. The word of **outgoing absolute directions** for one sweep is Uᵏ A Dᵏ F, with k = X/2−4.

```text
U  NWNE
A  NWNENWNWSWSESWNENWNESWSESENWSWSESWNENWNES
D  WSESENWSWSWNESESWNEN
F  WSESENENESWNWNESWSENWNWNESWSWNESENWSWSWSENW
```

A sweep ends at (X−4,1) facing west in 12X−12 steps. The table lists all its read cells in columns X−4 through X+1. The digit 1 denotes black, 0 white, and a dot an uninspected site. The middle interval can be empty.

| y | Required before | Left after |
|---|---|---|
| 0 | `1001..` | `0000..` |
| 1 | `000000` | `001001` |
| 2 | `000010` | `101001` |
| 3 | `00001.` | `11001.` |
| 4 | `00001.` | `10110.` |
| 5 through X−8 | `00001.` | `10000.` |
| X−7 | `.1001.` | `.0000.` |
| X−6 | `.0001.` | `.0100.` |
| X−5 | `.1001.` | `.1100.` |
| X−4 | `.1001.` | `.0110.` |
| X−3 | `.011..` | `.110..` |

Here is why the finite table check works for unbounded k. Index U from 0 to k−1 in ascending order and D from k−1 to 0 in descending order. U at index a reads only heights 2a+1 through 2a+3. A reads heights 2k through 2k+5. D at index a reads only 2a through 2a+4, and F only 0 through 4. The incoming heading for the first U is west, for later U east, for the first D south, and for later D north. These bounds and displacements follow by reading the four fixed words.

For k ≥ 6 the entire list of visits to a site, including turns, is independent of k in rows 0 through 4, and in rows 2k−2 through 2k+5 after subtracting 2k from heights. In the intermediate rows 5 through 2k−3, only U and D can read a site. Each matching letter of each word has exactly one admissible index for the appropriate parity of the row. Neither first copy is involved. Translating the row by two increments all those indices by one without changing their order. Both parities occur at k = 6. The function `verify` in `Sweep.py` reconstructs the required first color from each turn, checks every intervening flip, and tests the displayed table, displacements and height intervals at k = 2,4,6. This proves the table for every positive even k.

## The full scan

Concatenate sweeps with X decreasing from M to 12 by fours. The only overlapping sites for X followed by X−4 are column X−4 at heights 1 through X−8 and column X−3 at heights 1 and 2. The outgoing colors in the table match the next requirements there. Nonconsecutive sweeps have disjoint supports. The scan therefore ends at (8,1) facing west, with the claimed duration by summing the sweep lengths.

Write W(M) for all cells read in the scan and P(M), Q(M) for the black sites in W(M) just before and just after it. To recover P take the before columns, keeping the first occurrence on overlaps. For Q use the after columns and keep the last occurrence. The long black column at x = X in the before table survives only at X = M and the long black column at X−4 in the after table survives only at X = 12. In particular, the only black portions to account for are the following.

* P has the two y = 0 sites from every sweep, all top five rows of black entries from every sweep, and x = M at 2 ≤ y ≤ M−8.
* Q has the black entries in the top five rows and the bottom four positive rows of each sweep, omitting column X−4 in the latter when X > 12. The remaining column x = 8 covers y = 2,3,4.

In each representative with even hi, `scan` checks the actual trajectory letter by letter. As each turn determines the color read, this checks exactly the requisite colors on W(M).

## Insertion geometry

`Jump.cpp` uses the standard first-contact state comparison by the order-at-most-ten recurrence in each parameter, the matched strip crossing test and the final translating highway test. This section gives the modifications. The new map is also used for the odd-odd cases.

Write x = |horizontal coordinate|, y = |vertical coordinate|, preserving signs when restoring coordinates. Let C,D be `cut[0],cut[1]`, widths 16,24 respectively. An ordinary coordinate z uses one strip at each cut. For a strip of width w and multiplicity h, add zero below its cut, add hw above the strip, and within the strip take h+1 copies at shifts 0,w,…,hw. Two coordinates using the same strip together take the same copy index. A site needing two distinct strip indices is rejected on the checked footprint. In the following rules a coordinate's test variable determines its shifts, which are applied to the original coordinate.

* Horizontal coordinates always use x. Ordinarily both vertical tests use y, except that for |x−y| ≤ B = 64 they use x.
* Below the horizontal axis with y > x+B, the vertical C test uses x if y ≤ x+4hi+B, and y−4hi otherwise. The vertical D test there uses y+D−C. These changes accommodate the return along the displaced diagonal. Pure vertical bands there consequently have levels C+4hi and C respectively, as recorded in `Tag.level`.

The map is injective on all admitted copies. Different signed horizontal coordinates have disjoint ordered images by ordinary strip insertion. At fixed horizontal coordinate and horizontal copy index, vertical shifts are nondecreasing in y on either side of the horizontal axis, in the sense that the largest shift for a lower y never exceeds the smallest shift for a higher y **in a different strip or fixed piece**. Within the same free vertical strip each copy occupies its own disjoint interval of width w. To see this, each ordinary test variable grows with y until the diagonal tie, is constant at x throughout the tie, then grows again. The two jumps at the ends of the tie straddle gaps at least B wide. In the modified lower region, the C test stays at x until it jumps to more than x+B. The D test jumps from x to more than x+B since D>C. Thus no jump can split one band across a tie and an independent copy. Constant tests in a band use the already fixed horizontal copy index. Signs are preserved and the axes have no duplicate copies. This proves injectivity, including for the initial black sites.

Only cells in the upper right quadrant matter for the scan. Set M′ = M+16i+24j. For any admitted site, membership in W(M) is equivalent to membership of each image in W(M′). Indeed, the width in x is from 8 to M+1. Column 8 has rows 0 through 4 and column M+1 rows 1 and 2. In columns 9 through M set X to the least multiple of four ≥ x. The height limit is X−3 for x<X and X−4 for x=X. All heights from zero to that limit are included except (M,0). Column residues are unchanged by insertion and both endpoint neighborhoods translate intact by the cut margins. Close to the sloping boundary the two coordinates shift equally. Away from that tie, ordinary insertion with B exceeding both strip widths cannot decrease the absolute coordinate difference or reverse its sign. Axis membership is unchanged.

The images of P and Q are **exactly** P(M′) and Q(M′). For each fixed top entry the sites range along a diagonal of stride four, and the shifts use x for both coordinates. Each fixed bottom entry ranges along a horizontal line of stride four. Both cuts lie strictly inside each such range with ample margin, and the widths are multiples of four. Copying a strip thus inserts exactly the missing entries of each progression. The fixed x = 8 endpoint stays fixed. The moving right column x = M shifts by the total width, and its vertical interval extends by ordinary insertion through both cuts. Its diagonal tie occurs strictly beyond both strips and gives the same shift. All these black positions have admissible tags.

Consequently any image black board at the scan start satisfies precisely the required black and white conditions throughout the enlarged scan. No unrepresented white cells need to be mapped. After the enlarged scan the image board relation holds again, since all other sites are unchanged. The start maps to (M′,1) and the end stays at (8,1), with the required headings.

## Composition

The pre-scan trace and post-scan trace are tested separately by flushing both crossing lists at the jump. The scan endpoints are fixed-piece sites. Therefore the first trace produces the expanded pre-scan state, the scan lemma yields the expanded post-scan state, and the second trace reaches the certified highway. The scan region lies below the terminal projection threshold since `low > M+1` and the threshold grows by the total width. No inserted scan can obstruct the translating tail. In the odd-odd cases the same checker uses one uninterrupted trace. The eventual highway lies in a bounded-width strip after a finite prefix, precluding complete coverage.
