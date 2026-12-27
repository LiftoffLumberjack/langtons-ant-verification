# Nine families of single-cell escapes

The lower bound uses an ant moving in a strip of variable length. All offsets in this note refer to pre-move reads. The whole argument can be checked using the 9 rows in CASES in strips.py. The entries in each row are the block, step, outward heading in N/E/S/W order numbered from 0, the two position constants and the sign of the tangential shift.

## Pre-contact board

Let A and B be the two copy coefficients of the selected block. Its copies are numbered from 0. Use c ≥ 100, d ≥ 101, c+d+1 = A+Bn. Thus n ≥ 98. The marked cell has outward coordinates (4n + x₀, −4n + y₀ + 4c). Subtract this point to get the frame for the comparison.

Each of the 1,688 families from the main proof is a point of a fixed word or an indexed step in consecutive copies of V. Before subtracting the marked point, all have the form

    (x + Xl + vz, y + Yl + wz)

where l is the lap index and z the copy index. For a fixed word z = 0. Otherwise z ranges from 0 through a + bl − 1. The two endpoint slopes along each axis are in {−4,0,4}. Empty families may be ignored. The checker also bounds both formal endpoints even where the copy count could vanish.

1. Each full family has maximum outward position at an endpoint. The difference from the trigger's outward position is at most the endpoint intercept minus x₀ minus 4(n−l). The program confirms this is below −40 for n−l ≥ 23. Prefix positions and seed cells are also below −40. The value called high bounds the largest relative outward coordinate of any old cell.
2. Set l = n−j for j from 0 through 22. On the current lap include just the earlier blocks. For the contact block include all copies before c and just the steps before m of copy c. Their upper endpoint relative to the trigger is y−y₀ or y−y₀−4.
3. For any remaining full family, discard it if the greatest relative x at n = 98 is below −40. All slopes of this difference are nonpositive. For a vertical run the program checks that the surviving column is independent of n. For a horizontal run intersect each of the 81 columns separately. A possible copy index z is affine in n with integer coefficients because |v| = 4. Test z ≥ 0 and a−1+b(n−j)−z ≥ 0. For each needed inequality the value at 98 and the slope certify that its truth value stays fixed.
4. The absolute row of each remaining endpoint is Y'n + e, where Y' is −4, 0 or 4. Subtracting the marked row gives −4c + e−y₀ when Y' = −4, and 4d + e−y₀ + 4(1−A) when Y' = 4(B−1). The checker excludes every other possibility except endpoints strictly above the window when B = 1. Those endpoints are clipped to the highest allowed row of the correct residue modulo four. Each piece is now a singleton or an inclusive progression of stride four whose endpoints have offsets at most 100 from −4c, 0 or 4d.
5. Each occurrence contributes a toggle on its progression. Zero prior occurrences at the marked point are verified. This condition, tested on the base instance, persists since the inserted rows are away from row zero. The triggered local board consists of the odd-occurrence set plus the mark. No assumptions about unvisited colors outside the window are required.

## Growing the two gaps

The endpoint bands each have radius 100. At c = 100, d = 101 the two gaps include the cuts just below rows −120 and −116, and rows 120 and 124. A progression is either absent throughout a gap or covers a whole residue class there. Extending c by one inserts a four-row segment in the lower gap, moving the bottom end downward. Extending d by one inserts such a segment in the upper gap, moving the top upward. The pointwise parity rule is unchanged on either retained half. Intermediate stretched boards can be treated as abstract finite rectangles whether or not their lengths yield integral n. We only use the conclusion when n is integral.

The simulation produces a finite trace stopping after twelve repeated blocks. For each gap, cut the trace across the two parallel lines four units apart. Each crossing records the outward column and the sign of the vertical step, in temporal order. Both cuts produce the identical list. To insert a segment, retain everything below the higher cut and everything above the lower cut. Translate one piece by four to join the halves. Keep the origin fixed. The start and the end each lie outside the inserted band.

Each half receives exactly the same sequence of entrances as before. To see this, run the half containing the start to the first crossing. The opposing half then begins at its prescribed entry column with its prescribed heading. No change made on one half affects a square of the other half. Repeating the argument through all crossings also reproduces the final partial excursion. Each duplicated slab contributes its own number of reads. Both copies of that slab have the needed crossing lists for another insertion. The two gaps are disjoint, so the insertions can be repeated in either order.

The twelve translated repeats stay on one side of both cuts individually. Their position translates as a unit if an insertion shifts that end of the trace. Their outward coordinate never changes during an insertion. The last repeat has a minimum outward coordinate strictly greater than the maximal outward coordinate of the old board, the entire transition and the first repeat. The unchanged displacement by two means that the next copy only sees the corresponding translated recent copies, with any overlap from the oldest one excluded. Induction gives perpetual escape. Only the finite checked trace has to fit inside the rectangle.

The lower bound counts unique first reads across all nine families. It concerns the lower limit of proportions in centered boxes. It gives no estimate of how fast those proportions converge, or even whether they converge.
