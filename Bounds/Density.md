# An infinite exclusion for additions to the eleven-square board

Let S be the eleven-square set in [Single.md](Single.md). Let E consist of positions q outside S for which S ∪ {q} produces a permanent diagonal highway. The computer-assisted bound proved here is

    lim inf  |E ∩ [−R,R]²| / (2R+1)² ≥ 11/128.
      R→∞

This is a lower bound of 8.59375%. It uses the earlier strip argument from Payden Miller's density project with a different starting board. Excluding the eleven occupied positions from the denominator has no effect on the limit. The much larger observed proportion inside a finite box is not assumed to persist.

## Parametrizing the marks

Use the turn words and the twelve rows from [TurnWords.md](TurnWords.md) for the unmodified eleven-square start. Represent a point by x+iy. Within row j of double lap n (both zero-based), consider offset m within a 32-step V word. Use c preceding copies and d subsequent copies of V in this row, so c+d+1 = a+bn. The nine choices (j,m) are (0,0), (0,12), (2,12), (4,12), (6,12), (9,12), (10,0), (10,12), (11,12).

Write r for the quarter-turn taking the local positive y axis to the direction of advancement along V. The mark is at the site read at that offset,

    q = r (4n+u + i (g n+v+4c)).

The table density.txt records u, v, g (column dy), thresholds c₀,d₀ and the eventual global exit direction for each row. The program derives r from the copy displacement and checks the formula. Take c ≥ 40, d ≥ 41, except that for j = 2 we allow d ≥ 40. Write C = c−c₀ and D = d−d₀. Then n = n₀ + (C+D)/b where n₀ = (c₀+d₀+1−a)/b is an integer. For b = 2 only pairs with C+D even occur.

## Pre-contact colors for every parameter

Use local coordinates (p−q)/r. In the window

    x ≥ −12,   −4c−60 ≤ y ≤ 4d+60

the checker computes the color pattern right before the read at q, including the new black square. It verifies q was never read earlier. The pattern for all C,D is obtained from the one at C = D = 0 by making C additional copies of rows −64 through −61, shifting the lower exterior down, and D additional copies of rows 64 through 67, shifting the upper exterior up. In particular no initially present black in this window lies at local x > 16 at contact.

Here are details of the symbolic calculation in prior_board. Each letter generates a point or an axis-parallel progression of step four as the copy varies. The endpoints are affine in the lap number, and geometry verifies that every read of lap h has maximum norm at most 4h+28. Hence laps h ≤ n−9 cannot reach local x ≥ −12, since 28−36−u < −12 for each of the nine choices. The prefix and seed also fall strictly to the left. All earlier reads in the window are therefore in the preceding eight laps or the current partial lap. In the current row the checker includes copies before c in full and only offsets below m in copy c.

For each progression the endpoint x coordinates have nonpositive drift. A right endpoint that already falls left of the window stays out. Otherwise the right endpoint is constant and at most 16, and the left endpoint is constant or already clipped at the left edge. Thus the relevant x columns stay fixed. For vertical bounds, the triples used in clip represent constant, coefficient of C, coefficient of D. The residue modulo four is invariant, including when b = 2 by the parity restriction. The window edges are rounded to the correct residue. Componentwise comparison of coefficients ensures the clipped endpoints are valid for the full nonnegative parameter range. Every surviving y endpoint is either fixed strictly between −60 and 60, below −68 and shifting by −4C, or above 68 and shifting by 4D. Therefore each progression undergoes exactly the band copying described above. This applies to their sum modulo two as well. The origin of this frame is between the two bands, and no contributing earlier event reaches it. The pose there is unchanged. Adding the mark to the initial seed is equivalent to setting the origin black at this instant.

## Propagating the walk

The finite trace at C = D = 0 is followed from the first read of q. Let T be the start column of density.txt, measured in steps from contact. The checker follows T + 12·104 steps and verifies every read lies in the window. For k = −64 and k = 64 it records all directed crossings between rows k−1 and k. Their x coordinates and directions agree in sequence with those at k+4. The start and finish lie outside the band.

To copy an upper band keep the part y < k+4 of the trace and interleave it with the part y ≥ k shifted by four rows upwards. Switch sides on successive crossing edges. The equality of the lists supplies each side with exactly its expected next position and incoming heading. Each side has the same initial coloring and local flip history, so the construction gives the true walk by induction over crossings. For the lower band translate the combined construction down by four, leaving the center fixed. The two boundary lists still match after copying. The bands are disjoint and each operation preserves the other band's crossings in the central frame. Iteration proves the finite trace for all C,D. All used sites stay in the corresponding enlarged window.

Finally the last 12 blocks of 104 moves lie together in one of the three exterior regions of the two bands. They are translated as a unit by the insertions. The drift w between blocks has local real part 2 and imaginary part ±2. Let f be the least local x of any read in the last block. Every position before T has x < f, and f > 16. The entire half-plane x ≥ f was white at contact. Before and after the last block the checker verifies equal headings, displacement w, and equality of the pre-block black set at x ≥ f translated by w with the post-block black set at x ≥ f+2. This equality survives insertion because only the common translate of the last 12 blocks can affect this half-plane. Induction gives perpetual translation. There is no restriction on which y bands the future highway might cross.

## Counting

All certified positions are distinct because each one is a first read at a distinct time. For each n ≥ 82 every family contributes a+bn−c₀−d₀ positions. Their sum is 11n−696. Every double lap through floor((R−28)/4) lies in [−R,R]². Summing from 82 gives 11R²/32 + O(R) positions. Division by (2R+1)² gives the claimed bound.

## Reproduction

Use Python 3.9 or later with assertions enabled in this folder.

    python3 -B exceptions.py
    python3 -B density.py > result.txt
    cmp density.txt result.txt

Besides the parametric checks, direct replays the entire pre-contact history for three parameter pairs per family and compares the resulting local colors against the copied pattern. These 27 diagnostic runs take most of the time. The infinite argument uses the endpoint, crossing and half-plane checks.
