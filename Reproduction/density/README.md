# A second check of the lower bound

Proposition 6 counts **placements** of one new mark. Its 3/32 bound concerns the lower limit of that proportion as the radius grows. It is a different assertion from zero density for the **sites** visited by any one of the escaping walks. The following argument uses Python and finite certificates outside the Lean proof.

## Running the checks

Use the commands below in this directory or run `python3 verify_all.py --suite density` one directory above it. The wrapper builds in temporary storage and compares both transcripts.

    python3 Verify-Density.py --replay
    c++ -std=c++17 -O3 Check-Samples.cpp -o check-samples
    ./check-samples

The principal program uses the same 15 cells, schedule and nine families as the paper. It computes another certificate, with shorter strips, a different calculation of the original board and a check of colors on an entire forward half-plane. The two implementations share mathematical inputs and both were developed with AI. These are internal checks.

## 1. Reconstruct the undisturbed walk

Starting after 2,118 moves, write the nth double lap as 12 blocks. Each uses a 32-letter word V raised to a + bn copies, followed by one of four fixed words. The function decode recovers those words from the first double lap. geometry checks the motion of the pose symbolically. Each copy advances four units along the incoming direction. Each of 1,688 labeled letters has a singleton or a stride-four segment of sites, with endpoints affine in n.

Use a fold F on lattice coordinates. In the first coordinate keep the integers from −12 through 8 fixed. Add 4 below this band and subtract 4 above it. In the second coordinate do the same with the band from −18 through 7. For every label, verify_baseline checks that its sites on lap n + 1 form exactly the inverse image under F of its sites on lap n, starting at n = 3. On each axis this is a comparison of endpoint residues and outward slopes. The checked slopes preserve the endpoints’ positions relative to the band or move them farther outside it. Each repeated label moves along one coordinate axis. Within one block, folding a fixed site changes the copy index of each repeated letter there by the same amount, since the block origin shifts uniformly and each copy advances by the same vector. The order by block, copy and letter is therefore preserved. The fixed ending always follows the copies.

Let B be the black set before lap 3 and B′ the set after that lap. Comparing B′ with the inverse image of B produces 174 discrepancies. Every positive iterate of F sends these discrepancies away from all sites of lap 3, as checked by following the orbits until they repeat. The program records 207 distinct safe images. If a discrepancy persisted to a later read, folding that read back to lap 3 would give one of these forbidden intersections. Specifically, the board error after each lap is the original discrepancy set combined by symmetric difference with the inverse images of previous errors, because the lap’s toggle set itself pulls back. Thus all read colors pull back correctly. The program also tests the prefix and each lap through lap 3 by direct simulation.

## 2. Bound the pre-contact history

Use the coordinates of Table 3, translated to the candidate mark. Set c = 40 + C and d = 41 + E with C,E nonnegative. With A,B the two copy coefficients, c + d + 1 = A + Bn. For B = 2 only C + E even is used. Work in the region

    x ≥ −12       −4c − 48 ≤ y ≤ 4d + 48.

Every earlier lap has absolute coordinate bounds 19 + 4 times its index. Relative to this mark, all laps at least six earlier therefore lie to the left of x = −12. The prefix and starting cells are also excluded. Every pre-contact site lies at x ≤ 8. The current and five preceding laps suffice. The program keeps only earlier letters on the current lap, including the partial last copy.

In each retained column, clip each progression of rows to the window. A triple (v,s,t) stands for v + sC + tE. The function clip compares endpoints coefficient by coefficient and checks the step-four residues, including the parity restriction above. Each surviving endpoint is fixed near the center, moves down by 4C or moves up by 4E. No endpoint interrupts either four-row insertion band. Each occurrence toggles its site. The marked site has no earlier occurrence, so this is a genuine first contact.

## 3. Extend the finite computation

At the smaller starting pair (40,41), the cuts just before rows −64 and −60 have equal ordered lists of crossings, including column and direction. So do the cuts before 64 and 68. The number of departures from each intervening four-row band is L or 76, respectively. Each insertion duplicates one band while keeping the marked site fixed. The two half-walks exchange exactly the same entrances after a duplication. Since writes on one side leave all cells on the other side unchanged, induction over the crossings reproduces the excursions. The resulting copies admit further insertions. See [the strip argument](../computational/Strips.md) for the general construction.

For the shorter starting pair, the predicted offset is D − 60L − 60 × 76. The program checks 12 consecutive translated blocks of length 104 following that offset. They lie in a single region outside the insertion bands. All move together as the strip changes. Before the last block, let f be its minimum outward coordinate. This f exceeds both 8 and every coordinate reached before the repeats. The program compares colors for x ≥ f before the last block with those for x ≥ f + 2 after it, translated by the drift. All unrecorded cells there are white. Only writes from the repeated segment can contribute in this half-plane. The comparison therefore survives the insertions. The identical heading and translated position force another block, and induction gives perpetual motion. This is the forward half-plane test in the spirit of Cao Hu, Proposition 8.1, reference [4] of the manuscript.

## 4. Count and challenge the result

The nine families have distinct coordinate residues modulo four. Within one family the outward coordinate fixes n and then the tangential coordinate fixes c. The longer thresholds give 12n − 1,793 distinct sites for n ≥ 202. The shorter ones give 12n − 713 for n ≥ 82. Both have the same leading term. The direction weights for NE, NW, SE and SW are 4, 3, 2 and 3. Dividing each by 128 and adding gives 3/32.

With --replay the program compares 27 entire contact windows, after 10,818,653 ordinary steps in one baseline run. Check-Samples.cpp tests 5,442,912 first contacts and 73,383 sampled escapes using 3,263,339,626 branch moves. The sample checks can expose a wrong formula. The steps from finite calculations to all parameters rely on the preceding arguments, especially ordering under the fold, the clipping inequalities, insertion and the translated half-plane.
