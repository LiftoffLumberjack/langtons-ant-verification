# All first contacts on the two-hole spiral

Use the eleven initial marks S from [Single.md](Single.md) and the walk from [TurnWords.md](TurnWords.md). The two points (−3,3) and (−2,9) are never read. For every other point outside S, placing one extra initial mark there first changes the walk at its first read.

**First-contact partition.** From double lap 64 onward, every first read lies in exactly one of 128 two-parameter families or 8,720 rays. Every double lap n ≥ 0 contributes exactly 128n + 656 first reads. All sites with maximum norm greater than 280 occur in this partition, since the prefix and preceding laps have smaller or equal maximum norm. This classifies the locations and times of the first changes. It does not assert anything about the outcome after the change.

Run the following with Python 3.9 or later, with assertions enabled and the companion files `joins.py`, `exceptions.py` and `receipt.txt` in the same directory.

    python3 -B exceptions.py
    python3 -B FirstReads.py > repeat.txt
    cmp first-reads.txt repeat.txt

The first command checks the baseline argument. The second reconstructs the templates and proves the uniform first-read tests. It outputs the 8,720 ray anchors and strides.

## Earlier contacts and total counts

The function `early` verifies the first 6,076 reads touch 1,386 distinct sites including all eleven original marks. It then verifies the same linear discovery count by direct replay for laps 0 through 63. In total 301,418 distinct sites are read before lap 64. Consequently, for any integer n ≥ 0 the number of distinct sites read before the start of lap n is exactly

    1,386 + 64n² + 592n.

The corresponding number of elapsed moves is 6,076 + 256n² + 2,584n. The proportion of reads which discover a new site thus tends to one quarter. This limit holds at intermediate times as well because a single double lap adds only 2,840 + 512n moves.

## Parameterization

Index double laps n, rows j, copies c and offsets m from zero. Row j contains a+bn copies of V and then one fixed word. In the following formulas let lo and hi be independent integers at least 32, and put n = lo + hi.

* If b = 1, take s = −1 for an even row index, +1 for an odd one.
* If b = 2 take each sign s separately.
* Set f = 1 if b = 2 or s = −1, and f = 0 otherwise. Take c = f n + s lo.
* The first reads in these copies are exactly the offsets 0, 1, 2, 10, 11, 12, 15 and 21.

This gives 16 choices of row and sign and eight offsets per choice. At fixed n, each contributes n−63 distinct copies. In particular the formula remains valid in a subfamily obtained by increasing lo and hi in any positive integer strides.

The remaining V copies have indices in the following inclusive intervals. The middle interval occurs only when b = 2.

    [0,31]       [n−31,n+31]       [bn−31,bn+a−1]

Indeed for b = 1 the main interval is [32,n−32]. For b = 2 the two main intervals are [32,n−32] and [n+32,2n−32]. This partitions all copy indices even at n = 64. The remaining indices are affine in n, as are the positions in every fixed word.

The table gives the row, a fixed-word flag (1 for fixed, 0 for V), offset, copy number at lap 64, increment per lap, coordinates at lap 64 and displacement per lap. The letter at offset m in a fixed word uses the dummy copy number zero. For any nonnegative integer t the indicated read at lap 64+t occurs at (x64+t dx, y64+t dy). Of these rays, 8,448 are from V copies and 272 from fixed words.

## Why the first read is guaranteed

A first-read check is necessary even when the cell has the correct white color. Any even number of earlier visits would restore white.

The checker uses two independent nonnegative integers i and j′. In the main families take lo = 32+i and hi = 32+j′. For each remaining ray take n = 64+i and disregard j′. In both cases the proposed location is the template’s starting point plus n times the lap displacement plus c times the copy displacement. Both slopes in each coordinate are multiples of four. The code verifies a coordinate is outside the prefix and seed bound and can only move farther away or stay fixed.

Keep the fixed residues of x,y modulo four. Divide the remaining parts by four. At any other template with those residues, the inverse normal and tangent formulas from TurnWords.md give the only possible lap index and copy number. Each is an affine form z + a i + b j′. The feasibility tests are that the lap is nonnegative and either the copy is in range or, for a fixed word, the tangential residual is zero.

The function `nonneg` accepts a sign comparison only if the constant and both slopes force it on the whole quadrant. The function `zero` requires either all three coefficients to vanish or a strictly signed constant with both slopes weakly of the same sign. If neither test resolves a comparison the checker stops. It compares the valid event keys in lexicographic order (lap, row, fixed flag, copy, offset) by the same method, verifies the specified event occurs exactly once, and keeps it precisely when no earlier event exists.

Every template at every relevant index is checked, including the offsets that are not first reads. The accepted positions cannot duplicate one another, since they would then be two distinct first-read times at one point. Summing the main and residual counts gives 128(n−63) + 8,720 = 128n + 656.
