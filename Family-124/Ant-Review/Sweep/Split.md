# Family 115 at L congruent to 3 and H congruent to 0

Consider the added mark (−4L−21,−4n−24), n = L+H, in family 115 of Return.md. For all L,H at least 128 with L congruent to 3 and H congruent to 0 modulo four, there is a permanent translating highway.

    python3 -B Sweep.py
    c++ -std=c++17 -O3 Split.cpp -o split
    ./split > repeat.txt
    cmp repeat.txt Split.txt

Use the baseline checks in FirstReads.md and keep assertions enabled. Split.txt contains L, H, scan start and end, end of the verified trace and highway displacement. Times start at first contact.

## Geometry

Use representatives (131,128) and (131,132) and independent increments (4i,8j). They exhaust the specified class. Row 10 uses copy H and offset 2. Increase the copy by 8j. There is one insertion of width 16 for i and two insertions of width 16 for j. Thus the maximum coordinate growth is 16i+32j. The coefficient bounds in Growth.md are one first-parameter unit and two second-parameter units. The same order-ten and order-26 recurrences apply with units of 16 in both variables. The check prior tests the entire board at each of the required samples.

The primary coordinate is vertical in the notation of Growth.md, so the first local variable x in tag represents absolute height after its sign is saved. The three primary intervals begin at H, 3H and 4H+2L, respectively for the second, second and first parameter. These are disjoint and positive. All secondary ties, including the opposed motion under opp, leave this primary insertion unchanged. Below the horizontal axis the secondary rules are precisely mode 3 in Extra.cpp. In and above the axis the ordinary secondary intervals equal the primary intervals, and within 80 of the diagonal in absolute coordinates the secondary coordinate shares the primary shift and copy index. Every pure secondary strip has width 16 at its recorded level. The primary order, secondary endpoint comparisons in separate, grouped crossing test and final escape proof apply as in Growth.md. Only the scan is omitted from these trace tests.

## The truncated return

For these odd n set J = n−1, M = 4J+12 = 4n+8. Use the scan of Jump.md from (M,1) heading west, ending at (16,1) heading west as in Return.md. The direction words are checked on the full segment, including every sweep from X=M down to X=20. Its duration is

$$
(J+1)(24J+132)-312.
$$

Here the signs and shifts in the first quadrant permit an explicit verification of the scan geometry. Let ordinary letter x mean horizontal coordinate and y vertical coordinate for the rest of this proof. No site outside the closed first quadrant can enter the scan because the signs of both coordinates are preserved. Within that quadrant the coordinate y is expanded by the ordinary disjoint insertions above. When |x−y| ≤ 80, both x and y have the same shift. Otherwise the two coordinates undergo ordinary insertion at the same intervals. In that case their difference cannot shrink in absolute value, since the distance between them exceeds each interval width and shifts are ordered. This gives injectivity on all admitted images in the quadrant, including those of the scan's black entries. For a fixed y and primary copy, the tied x values all have the same translation. Outside the tie the x images are disjoint by ordinary insertion. At the two boundaries of the tie these shifts stay ordered because 80 exceeds 16.

The read domain has columns 16 through M+1. At 16 it contains y=0 through 12. At M+1 it contains y=1,2. In columns 17 through M take X to be the least multiple of four at least x. Rows from 0 through X−3 are included for x below X and through X−4 for x=X, with the sole exception (M,0). This follows directly from the sweep table in Jump.md. The left edge stays fixed and the right edge shifts by 16i+32j. The cuts lie more than 80 units from these edges, including their widths. Near an edge, any tie therefore gives the same horizontal shift as ordinary insertion. Points well inside cannot cross an edge as the horizontal shift lies between zero and the total increase. Close to the sloping boundary x and y move together and residues modulo four are unchanged. Beyond the tie their gap cannot decrease. Consequently every admitted image of an exterior site stays exterior, and every image of an interior site stays interior.

The scan's required and resulting black subsets have exactly the enlarged versions described in Jump.md and Return.md. In detail, every stride-four top progression has x and y tied, and y undergoes the ordinary insertion. Every stride-four bottom progression uses ordinary horizontal insertion through the same cuts. The long right column at x=M moves by the full increase and its y interval is expanded by ordinary vertical insertion. Entries within 80 of the right corner have both coordinates beyond every cut. The shortened left-end pattern stays fixed. Each such progression gains one full copy of its segment in the interval per increment, which adds four sites for a stride-four progression across a width of 16. These black sites use at most one active strip. Their image sets are therefore precisely the required black sets for the enlarged scan.

Thus the pre-scan trace produces the full required state on the enlarged read domain. The enlarged scan leaves the board relation needed by the post-scan trace. The endpoint translations and the closing of the two crossing lists at the scan are checked in pump. The scan stays within radius 4n+9, below the advancing terminal threshold, and growth increases both by 16i+32j. The translated 104-step highway follows for all increments.
