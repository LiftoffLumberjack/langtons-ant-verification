# A growing triangular scan closes families 35 and 43

Use the eleven-mark board S, the walk convention in Single.md and the first-contact notation in FirstReads.md and Growth.md.

**Theorem.** For all integers L,H at least 128 and n = L+H, either of the following choices of a single added black mark gives a permanent translating highway.

| Family | Row | Sign | Copy | Offset | Added site |
|---|---|---|---|---|---|
| 35 | 3 | −1 | n−L | 2 | (−4n−24, 4L+12) |
| 43 | 3 | +1 | n+L | 2 | (−4n−24, −4L+12) |

These cover 32 pairs of residues modulo four in the earlier open list. When n is odd, both walks execute a growing triangular scan. In family 35 its length depends on n. In family 43 it depends on H alone. When n is even the proof needs only straight and diagonal strip insertions.

Run with assertions enabled.

    python3 -B Rows.py
    c++ -O3 -std=c++17 Triangle.cpp -o triangle
    ./triangle > repeat.txt
    cmp repeat.txt Triangle.txt

The columns give the family, L, H, scan start and end (both −1 if unused), end of the verified trace and highway displacement. Times count moves after first contact.

## One sweep

Use north, east, south, west as absolute directions in the four words U,A,D,F of Rows.py. For integer a ≥ 3 set k = 2a and d = 4a. Starting at local (0,0) heading north, one sweep has direction word

$$
U^k A D^k F .
$$

It ends at (0,4) heading north, after 48a+96 steps. Here are the exact read intervals and the black sites within each. Intervals include both endpoints. The before column specifies the colors required for the sweep. The after column shows the colors left when the sweep finishes.

| Local y | Read x | Before | After |
|---:|---|---|---|
| −1 | 0 through 3 | none | 0 through 3 |
| 0 | 0 through d+2 | 1 through d+1 | 4, d+1, d+2 |
| 1 | −1 through d+2 | −1, d+2 | 5, d+1 |
| 2 | −1 through d+2 | −1, 0, d+2 | 0 through 3, 5 |
| 3 | −1 through d+2 | −1, 0 | 4, d+2 |
| 4 | −1 through d+1 | −1 | 1 through d+1 |

To see why the check extends to all k, index U by j from 0 to k−1 and D by j from k−1 down to 0. The U copies start at (2j,0) and use columns 2j to 2j+2. D starts at (2j+3,1) and uses 2j+1 to 2j+4. A uses 2k to 2k+2 and F uses −1 to 5. Each long run has a northward incoming heading for the first copy and southward for later copies. The finite words give these facts directly.

For x ≤ 5 the ordered read lists are independent of k. For x ≥ 2k−1 they are independent after subtracting 2k. In the remaining interval 6 through 2k−2 each matching U or D letter has an admissible index determined by x and its parity. Neither first copy is involved. Translating x by two increments each index by one and preserves the order. Both parities occur at k = 6. Rows.py reconstructs colors from the turns, verifies all repeated reads, and checks the table, headings and bounds at k = 6,8,10,12. This proves the displayed table throughout the stated range.

## Composition and total length

Put M = −4n−20. Take consecutive sweeps with local origin (M,M+4a+6) for a = 3 through Amax, where Amax = n−2 in family 35 and H+4 in family 43. The first pose is (M,M+18) heading north. The last pose is (M,T) heading north with T = M+4Amax+10. The total duration is

$$
(A_{\max}-2)(24A_{\max}+168).
$$

Adjacent sweeps overlap only in the lower sweep's local row 3 at columns 0 through 3 and row 4 at columns 0 through d+1. The after colors there agree with the next before colors. Nonconsecutive sweeps do not overlap. Thus the scan is legal whenever its initial requirements hold.

Let W be the union of the read sites. The black subsets P before and Q after the scan are given by the table, taking the first before and last after on overlaps. In P, beyond the first sweep, only x = d−2 through d+1 survives from the black part of local row 0. In Q the black part of row 4 survives only in the last sweep. All other black entries remain. This is the function colors in Triangle.cpp. The checker scan matches the actual representative walk one direction at a time. The incoming heading and each direction uniquely determine the color read, so the representative had precisely P on W before the scan.

## Growth in two parameters

The 32 representatives take L and H independently from 128 through 131. Grow them by 4i and 4j for arbitrary nonnegative integers i,j. Use the contact-state recurrence, disjointness check, ordered crossing argument and terminal highway proof of Growth.md. Here the first parameter has a strip of width 16 and the second two strips of width 8. The first coordinate for disjointness means the coordinate used in Ldir, which can be either lattice axis.

In the basic geometry for 35 with odd n, the first coordinate is horizontal and the cuts on absolute values are 2L for i and 4L+H, 4L+3H for j. The opposite diagonal tie is confined to the northwest. Otherwise the first coordinate is vertical. The high half in tag uses the same cuts. The other half uses 4H+2L for i and H, 3H for j. These are disjoint positive intervals on each signed half. The high half is north for 35 and south for 43. The two sides may use different cuts without affecting order along the first coordinate.

The exact secondary shifts are computed by tag. Ties can align a diagonal with an insertion, including an oppositely directed diagonal. Each primary interval contributes its ordinary signed unit on the first axis after the interval, and a choice from zero to that unit inside it, irrespective of the secondary rules. Primary coordinates of distinct original columns therefore have disjoint images. Every secondary increment contributes at most a signed unit per strip and can be copied only in a single active strip. A pure secondary strip has original absolute secondary coordinate between its recorded level and that level plus its width minus one. Indeed a tied test sharing the primary test in a band would also have primary motion. Thus separate proves disjointness by the same endpoint comparisons and distinct residues as in Growth.md. This check includes the initial black sites, every trace position outside the scan, its endpoints, P and Q. A site need not have a tag inside the omitted scan unless used by one of these sets.

### Why the scan remains legal after insertion

The shifted copies of P and Q are exactly the corresponding black subsets of the larger scan. The routine check_colors compares these full sets for 10 values of i and 26 values of j. The same recurrence as in Growth.md suffices. In the explicit formulas each fixed offset runs through a vertical or diagonal progression of step (0,4) or (4,4), with at most a fixed first or last exception. The long final row of Q is a horizontal progression of step (1,0). Each finite geometric sum has endpoints whose coordinate velocities are 0 or −16 in each growth parameter, since M decreases by 16 while 4Amax grows by 16 or zero. The proposed image sets use the same velocity bounds as in Growth.md. The common monic annihilator of order 10 or 26 therefore applies to the difference, and equality at the checked samples extends to the full quadrant. Disjointness prevents cancellations of different copies.

The routine domain also checks membership in W for every represented site. Write b = M+17. Outside b ≤ y ≤ T there are no reads. Within that interval the minimum x is M for the first two rows and M−1 afterward. The maximum x is M+3 at y=b, y−9 at y=T and otherwise

$$
y-4-((y-M-6)\bmod 4).
$$

These formulas are the union of the table intervals. All shifts are multiples of four. The routine compares the coefficients of the site and its applicable bounds separately in i and j, at both endpoints of any copy index. Thus exterior rows stay exterior, the first two rows and final row keep their roles, other rows stay interior, and each site's status in its row interval is preserved. Every intermediate copy obeys the same weak inequalities by linearity.

It follows that all pre-scan black sites outside W stay outside the larger scan. The black sites inside are exactly the enlarged P. The sweep lemma therefore replaces those black sites with the enlarged Q and preserves the board relation needed by the post-scan trace. No images are required for other white cells. The endpoints are checked to be ordinary with exactly the translations specified by M and T. The crossing lists are closed and reset at the scan, so the two remaining parts are inserted separately and concatenate correctly.

Finally, all scan coordinates have absolute value at most 4n+21. The checker requires the last highway block's advancing threshold to exceed this, and the threshold grows by 16(i+j), exactly the increase in the scan bound. The scan cannot affect the terminal forward-ray check. The other trace and initial support obey the usual terminal translation test. Thus the 104-step block repeats indefinitely and precludes complete coverage.
