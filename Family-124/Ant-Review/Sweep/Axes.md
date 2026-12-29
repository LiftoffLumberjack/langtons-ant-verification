# A widening triangular scan and the two coordinate axes

The last two residue classes left open by this note are settled in [Network.md](Network.md).

Use the eleven initial marks S and the orientation of [Single.md](Single.md). For a proposed additional black square q outside S, write R for the maximum of its absolute coordinates.

**Result.** Every on-axis location with R > 640 gives a permanent highway except possibly q = (R,0) with R congruent to 12 or 28 modulo 48. This covers 95/96 of the on-axis locations in the limit in centered squares. The smaller radii are excluded separately in [Annulus.md](Annulus.md) and [Single.md](Single.md). Thus no placement on the vertical axis or the negative horizontal axis can repair S. The only remaining possible axis starts lie east of the origin. No positive two-dimensional density follows from a count on lines.

**A new scan in the proof.** On the negative horizontal axis, for every R > 640 congruent to 4 modulo 8, the ant executes an exact triangular scan of 24m² + 264m steps, with m = (R−44)/4. The scan begins at (−R+4,−R+26) facing north, ends at (−R+4,−18) facing north, and consists of successively wider sweeps. The southern and northern endpoints below are in the original coordinate frame. The ordinary ant rule applies during the entire scan.

## Reproduction

Keep these files together with the earlier diagonal and baseline checks. First verify the baseline in [TurnWords.md](TurnWords.md). Run with assertions enabled.

    python3 -B West.py
    python3 -B AxisData.py > axis.in
    c++ -O3 -std=c++17 Axis.cpp -o axes
    ./axes < axis.in > axis.out
    cmp axis.out AxisLog.txt
    python3 -B CheckAxis.py > axis-counts.out
    cmp axis-counts.out AxisCounts.txt

[AxisWitness.txt](AxisWitness.txt) has columns x, y, cut K, signed tie width, stride p, post-contact trace length, mode. Each row asserts escape for the whole progression starting at q = (x,y), increasing its radius by 4p per increment along the same half-axis. [AxisData.py](AxisData.py) expands the progression residues modulo their common period, checks disjointness and coverage, and generates all individual tests needed between 641 and the start of each progression. The verifier [Axis.cpp](Axis.cpp) reports x, y, p, time of first read, scan start and end (−1 when unused), trace length and the two components of the 104-step highway displacement. Scan and trace times are relative to the first read. The 38 rows of stride zero use the individual forward-ray test of [Single.md](Single.md), with an explicit color support bound of 1,900 enforced before every read. Each replay includes the unperturbed walk from time zero.

## Extending the ordinary portions

Use the one-parameter insertion proof of [RingProof.md](RingProof.md), including its chronological crossing groups, injectivity tests, affine event comparisons and final half-plane test. The changes in geometry are as follows. For signed tie width w use B = |w| and h = 1 for w positive, 2 for w negative. Set D = 4p/h and L = K+D. The first insertion interval in each coordinate magnitude is [K,L). If h = 2 the second interval is [C−L,C−K), where C = R except for modes 3 and 5 where C = R−108 and R−40 respectively. The checker requires these intervals disjoint. The horizontal coordinate controls both insertions whenever the absolute coordinates differ by at most B.

With h = 2, the complementary rule also applies if the previous tie does not apply and the sum of the absolute coordinates is within A of C. It uses the complementary vertical velocities 2−a and 2−u in the notation of RingProof.md, before restoring signs. This rule applies in all quadrants except in mode 1, where it applies only in the northwest quadrant. A is B for modes 0 and 1, 46 for mode 2, 52 for modes 3 and 4, and 120 for modes 5 and 6. The two-level rule allows a long crossing from one side of the spiral to the next. The insertion proof depends on the checked velocity and crossing identities, so the shifted C and choice of A require no change to the gluing argument. In particular every initial moving site remains away from the bounded prefix, and the vertical displacements have magnitudes at most the total inserted width. Axial sites have zero velocity along the coordinate that vanishes.

Mode 1 marks the west-axis scan. The checker splits the crossing lists at the scan, checks the exact representative word, and resumes at its end. These two endpoints are ordinary sites. The first translates southwest by the full width in both coordinates, the other due west. The trace outside the scan and the entire black set at first contact enter the disjointness check. In this mode the certificate threshold for escape exceeds R. Even the enlarged scan remains behind the enlarged threshold. The complete contact board and the scan replacement are justified next.

## Board at the start of a scan case

For the west-axis scan the only anchors used have R = 524 or 612. They are distinct modulo 16 and increase by 16. The whole black set just before the perturbed read, with q inserted, is verified by the recurrence in section 3 of [Growth.md](Growth.md). Here is the specialization. The event check in contacts establishes a fixed first-contact row and offset, with double-lap index increasing by four. The copy number has slope a multiple of four between zero and four times the row's copy-count slope. This is checked by beforeScan. If the event is in a fixed word the preceding variable row is complete. Partial progression endpoints therefore have component velocities in {−16,0,16}. The translated black sites and the endpoints of the inserted progressions have the same velocity bounds and step grid of eight, so an intermediate component of magnitude eight is in principle possible under the two-level map.

For each fixed coordinate direction write the displacement as 8a, with a in {−2,−1,0,1,2}. Use the same common annihilator as in the split case of Growth.md, with 25 roots $X^{8a}Y^{8b}$ and one extra factor at 1. This includes all actual and proposed endpoint velocities, and the extra factor suffices for parity terms. The order is 26. The function beforeScan checks equality for increments 1 through 25 by removing each predicted black site exactly once from the true finite black set, then checking emptiness. The base is the same set by construction. This proves the whole black set at first contact, with no truncation in the theorem. The ordinary crossing argument then gives the expanded board at the start of the scan.

## One west-axis sweep

The local origin for sweep k is (−R+4,−R+10+2k). Put z = 2k. The words below specify outgoing absolute directions. Starting facing north, follow U repeated k times, A once, D repeated k times, F once. Here D is a word, unrelated to the insertion width above.

    U  ENES
    A  ENENWNESWSESWN
    D  ENWNWNESWSWNESENWSWS
    F  ENWNWSENESWNWNESWSWSESESWNENESWNWSENENWSESESWNENESWNWSENENESWNWNESWSENWNWSWNWNWSEN

The sweep ends at local (0,4) facing north. This costs 24k + 96 steps. The following table gives all read sites, their required black positions just before the sweep and their remaining black positions just after. Columns are local, intervals inclusive, and unlisted read sites white.

| Local row | Read columns | Black before | Black after |
|---|---|---|---|
| −1 | 0 to 3 | none | 0 to 3 |
| 0 | 0 to z+2 | 1 to z+1 | 4, z+1, z+2 |
| 1 | −1 to z+2 | −1, z+2 | 5, z+1 |
| 2 | −1 to z+2 | −1, 0, z+2 | 0, 1, 2, 3, 5 |
| 3 | −1 to z+2 | −1, 0 | 4, z+2 |
| 4 | −1 to z+1 | −1 | 1 to z+1 |

[West.py](West.py) reconstructs this table from the letters, checking turns and flips at k = 8, 10, 12, 14, 16. To see why it holds for every even k at least eight, number the U copies from a = 0 to k−1, and the D copies in reverse from a = k−1 to 0. The U copy starts at (2a,0) and reads in columns 2a through 2a+2. A starts at (z,0) and reads in columns z through z+2. D at a starts at (2a+3,1) and reads in columns 2a+1 through 2a+4. F starts at (1,1) and reads in columns −1 through 5. The first U has incoming heading north, the rest south. The first D has incoming heading north, the rest south. This follows by the endpoints of the four fixed words.

Thus in columns up through 5 the visit history is independent of k. From column z−1 onward this holds after subtracting z. In columns 6 through z−2 only U and D occur, with neither initial copy. For each matching letter the copy index is unique, exists throughout this range at the appropriate parity, and increases by one under translation two columns to the right. The chronological order is unchanged. Both parities are present already for k = 8. This proves the uniform table and endpoint.

## The complete widening scan

Concatenate k = 8, 10, …, (R−32)/2, so there are m = (R−44)/4 sweeps. Nonconsecutive supports are disjoint. A sweep's row 3 overlaps the next row −1 in columns 0 through 3, all white after row 3. Row 4 overlaps the next row 0 in columns 0 through z+1 with exactly columns 1 through z+1 black. These are the required colors. The endpoint of each sweep is the start of the next. Summing 24k+96 gives 24m²+264m.

Write W for the union of the read sites, P for the black sites in W required at entry and Q for the black sites in W at exit. The word comparison in sweep checks the whole actual representative trace. Its turns determine the colors of all first reads in W, so they certify P. On overlaps take the first occurrence for P and the last for Q. This has two useful consequences.

* For P, only the first row 0 contributes its full run of black sites. In every subsequent sweep with new width z, row 0 contributes just z−2 through z+1, since the preceding row 4 has already supplied the rest. All other required black entries come directly from the table.
* For Q, only the last row 4 contributes its black run. Each earlier row 4 has its entire black run overwritten by row 0 of the next sweep. No black row 3 entries are overwritten by row −1.

All other black entries form fixed progressions at stride four in a column near the far west edge or along a diagonal near the sloping side. This explicit description permits the scan to be enlarged without inserting strips into its interior trajectory.

## Why the scan survives insertion

Put R′ = R+16n for an arbitrary integer n ≥ 0. In the southwest quadrant the complementary tie is disabled. Coordinates in tied columns close to the diagonal move together. Elsewhere each absolute coordinate uses ordinary insertion into the same two intervals. Each interval has length eight, and there are n extra copies of each. For a site on this footprint the copy index is shared if both coordinates are tied. Outside the tie both coordinates cannot demand independent copies of the same strip because B exceeds the width. If a site is in two different strips, its two shifts use the same copy index by the definition of its tag. The membership argument below needs only that each coordinate's shift is admissible for its interval when untied.

For any site in the enlarged black-board comparison or ordinary trace, membership of the original site in W is equivalent to membership of each of its images in the new W. Here are explicit boundaries. The first row, at height −R+25, has columns −R+4 through −R+7. The next row starts at −R+4 and ends at its height minus 4. Subsequent rows up to and including height −19 start at −R+3. For each such height h choose the unique j in {0,1,2,3} with h = −R+26+j modulo four. Its right endpoint is h−j−4. The final row at height −18 starts at −R+3 and ends at −27. These follow from the table, taking the union at overlaps.

The western and lower endpoints shift by the full width and the top endpoint remains fixed in height. The diagonal boundary is decided by the difference of the two coordinates and residues modulo four. In the tie the difference stays fixed. Outside the tie an ordinary insertion cannot decrease the absolute difference when it exceeds the strip width. Thus it cannot cross this boundary. The cut margins keep the endpoint neighborhoods entirely on the correct sides of both cuts. For example, at the top rows a site tied to the horizontal coordinate has both magnitudes below the first cut whenever one is within 26 of the origin. At the bottom and west edges a tied site has both coordinates past the last cut. The coordinate signs and residues stay fixed. This proves the membership claim, including for sites outside W.

The images of P and Q are exactly the new P and Q. Each long vertical progression is at a fixed offset of at most five from the western anchor. Its height runs from near −R to near −18 in steps of four. It traverses both insertion intervals, and near its bottom tie the two shifts agree. Each diagonal progression has the tied shift in both coordinates and its column traverses both intervals. Endpoints within 32 of a fixed edge or the moving corner are protected by K > B+32. Each interval of length eight inserts two additional terms per extra copy into every stride-four progression crossing it. The short initial run of P translates as a unit. The final long run of Q on height −18 traverses both horizontal insertion intervals, gaining eight columns per extra copy of each interval. Its right endpoint remains fixed. These descriptions include every black entry by the overlap analysis.

At scan entry, the expanded board therefore has precisely the required black sites in the expanded W. No other represented black site can enter W, by the membership property. At exit the expanded board again has the prescribed image relation, with Q in place of P and everything outside W unchanged. The post-scan ordinary proof and the translating block now apply for all n. This proves permanent escape for both west-axis progressions.

## Remaining axis locations

The coverage check uses common period 960. Each radius class on each half-axis contributes equally in centered squares. Of the 3,840 classes, 3,800 have certificates. The remaining 40 are exactly the two positive-horizontal progressions in the statement. These checks give no conclusion about individual members of those two progressions.
