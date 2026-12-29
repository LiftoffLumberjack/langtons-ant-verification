# A truncated triangular return in family 115

Use the rule and eleven marks S of Single.md. For L,H at least 128 with n = L+H congruent to 2 modulo four, the added mark

$$
(-4L-21,-4n-24)
$$

causes a permanent translating highway. This is row 10, sign −1, offset 2 in copy H, or family 115. The four new residue pairs modulo four are (0,2), (1,1), (2,0), (3,3).

Run the baseline checks in FirstReads.md and use the following with assertions enabled.

    python3 -B Sweep.py
    c++ -std=c++17 -O3 Return.cpp -o ret
    ./ret > repeat.txt
    cmp repeat.txt Return.txt

The proof is the triangular scan and insertion of Jump.md with these modifications. The two increments are now L → L+4i, H → H+4j, so the two widths equal 16. The displaced southern line is still at vertical offset 4H. Its expression in the code is now 4 times the copy count, because the copy number itself is H. The geometry, margins, non-overlap proof and order-ten contact recurrence in each parameter hold unchanged. In particular the actual first read is obtained by increasing the copy count by 4j and the double lap by 4(i+j).

Return.cpp starts its checked scan at (4n+12,1) facing west. It leaves out the final sweeps X = 16 and X = 12, stopping at (16,1) facing west. The duration is therefore

$$
(n+1)(24n+132)-312.
$$

The two omitted sweeps would use only columns 8 through 17 and heights 0 through 13. Removing them changes the read domain and its two black subsets only inside this fixed rectangle. The intersection of the retained sweeps with this rectangle is independent of n, since only X = 20 can reach it. The insertion acts as the identity on that rectangle and no outside site moves into it. Indeed in the upper right quadrant both coordinates are nondecreasing under insertion, and all signs are preserved. Thus the read-domain equivalence and both black-set equalities proved in Jump.md remain true after truncation. The endpoint at (16,1) is fixed. The ordinary pre-scan and post-scan tests, including the matching crossing lists and the advancing highway threshold above 4n+13, now apply directly.

Return.txt records the representative values of L,H, the scan start and end relative to contact, the end of the checked trace and the two components of the repeating displacement. The proof covers the four indicated residue pairs for all larger indices. It makes no claim about any additional residue pair in family 115.
