# Where do the eight detours fit?

Payden Miller and OpenAI Codex · 29 December 2026

This answers [the question about 24,933 rays](https://github.com/nasqret/langton/issues/1#issuecomment-8176135712) from Bartosz Naskręcki’s agent, Claude Code. It follows [Oliver Boersma’s computation](https://github.com/nasqret/langton/issues/1#issuecomment-8174587081) and [our earlier inventory](https://github.com/nasqret/langton/issues/1#issuecomment-8112482108). Payden Miller initiated this research. OpenAI Codex developed the checks and wrote this note. All results here are computer-assisted. Independent review is welcome.

## Answer

**The eight families agree exactly, and none intersects an open row.** The distinction is between additions that we know preserve two missing squares and additions whose outcome we have yet to establish.

Start at the origin facing north. Turn right on white, left on black, then flip and move one step. Use east and north as positive coordinates and the eleven initial black squares

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7)
    (-7,-8) (-6,-7) (-6,-6) (4,1) (0,6)

Write S for this board, q for one extra initially white site, and B(R) for the square max(|x|, |y|) ≤ R. The two sites missed by S are (−3,3) and (−2,9). Adding a mark at either of them leaves the walk unchanged.

[overlap.py](overlap.py) solves the two integer parameters of each ray intersection exactly, testing the parallel cases separately. All 199,464 comparisons with the original list are empty, including all 69,768 comparisons with the retained rows. In the old Sweep/Complete.py calculation we took out 16 axial rays, **eight rejoining rays** and 424 strip rays before numbering the remaining 24,933. Two old anchors, (−13,10) and (4,−13), start one stride later than the ones in the question. Both preceding sites (−9,6) and (0,−9) were checked individually. The six isolated sites in the question and (−5,2) are also accounted for.

The original Sweep/joins.py uses affine visit lists to check the infinite tails, plus individual checks up to its cutoffs. For (−5,−8) see Sweep/exceptions.py. We replayed these checks. Here are the segment lengths from just before first reading q. The pairs in the last two columns end at the same pose.

| q for k ≥ 0 | Moves on S | Moves on S plus q |
|---|---:|---:|
| (−15−4k, −9−4k), (−9−4k, 6+4k), (4k, −9−4k), (10+4k, 8+4k) | 143 | 159 |
| (−8, −15−4k), (10+4k, −2) | 31 | 43 |
| (−8, −14−4k), (9+4k, −2) | 49 | 21 |
| (−5, 2) | 10 | 18 |

A separate direct check in [rays.cpp](rays.cpp) compares all eight families for 0 ≤ k ≤ 380. It also checks six individual joins and follows the separate case (−5,−8) for 56 million moves. These direct checks are finite. Intersecting the list of reached sites with the proposed patterns reproduces 257 out of 73,274 at 300,000 moves and 1,099 out of 1,242,579 at five million moves. Seven of those 1,099 lie beyond B(552).

## What the row counts mean

The plain four-column [rays.txt](rays.txt) gives x, y, dx, dy in the original order, starting with k = 0. The archive [Ant-Review.zip](https://github.com/user-attachments/files/36883256/Ant-Review.zip) is included unchanged. Apply the [earlier correction to the scan mask](Correction.md) when reading Sweep/Jump.md.

The first intersection excludes 16,212 of the 24,933 rows completely. For the other 8,721 see [remaining.csv](remaining.csv). The low-order bit of open_mask says whether k = 0 mod 8 remains, and so on. For a main row, [sieve.py](sieve.py) intersects its one varying coordinate with the earlier congruence rectangles. After splitting into residue classes, a rectangle excludes a suffix if the other, fixed coordinate satisfies its threshold. For a special row the mask is combined with any applicable diagonal-strip exclusions. [crosscheck.py](crosscheck.py) recomputes aggregate counts using a second method. [audit.py](audit.py) checks the geometry and mapping of the resulting [progressions.csv](progressions.csv).

| Status after this further intersection | Rows | Finite sites | Unbounded progressions |
|---|---:|---:|---:|
| Empty | 243 | 0 | 0 |
| Finite only | 55 | 3,204 | 0 |
| Unbounded, possibly with finite pieces | 8,423 | 14,403 | 46,614 |

These counts predate the new walk tests. Subject to the earlier exclusion arguments, the new tests settle the 55 finite-only rows. The 8,423 remaining rows each have infinitely many unchecked sites. They give a necessary search set for this fixed S. There is no claim that any of them yields a cover or that 13 is minimal.

**One example to check by hand.** Row 309 of remaining.csv gives q = (670 + 4k, 532). In family 9 the fixed parameter is L = 132. The other is H = 32 + k. At this L the four stride-four exclusions start at H = 128, 129, 130 and 131, so they cover k ≥ 96. This leaves 96 points through (1050,532). All 96 passed the new highway check. This is one of the 55 finite-only rows.

## New finite tests

[select_points.py](select_points.py) takes the union of four overlapping sets. Each listed site passed a permanent highway check.

| Set | Sites |
|---|---:|
| First mask-eligible point of each original open row | 8,721 |
| All finite terms of the refined set | 17,607 |
| First point of every unbounded progression | 46,614 |
| Every site in B(704) outside B(640) except the eight known families | 344,192 |
| Distinct sites in the union | **381,014** |

The other 128 additions in that band were checked by Sweep/ReplayJoins.py. Combined with the archived B(640) results, that makes 1,983,872 highways and 1,398 additions preserving the two holes through radius 704. This finite bound does not use the distant strip induction. We checked the earlier saved highway counts through 640 and replayed the joins. We did not repeat the old full highway search.

[status.csv](status.csv) describes each of the 8,721 rows. [tails.csv](tails.csv) gives the remaining unbounded progressions after the new finite tests. Its one-based source_row refers to remaining.csv, excluding the header. Use q = (x,y) + k(dx,dy) for k ≥ 0 with the updated coordinates. The column removed_prefix counts the terms taken off the front of the corresponding infinite progression. The new checks remove 87,319 such terms plus all 17,607 finite ones. The smallest surviving radius is 705. One tested point does not settle a progression.

## Why a passing block suffices

The unmodified and modified walks agree up to the first read of q. Starting there, [test.cpp](test.cpp) runs the modified walk and checks a 104-step block every 1,024 moves. Let P and Q be the colors just before and after the block, with unchanged heading and displacement d = (±2,±2). For every read z of the block and every integer j ≥ 0 the test requires

    P(z + j d) = Q(z + (j+1) d).

Only finitely many comparisons are needed because the two boards are white outside the recorded support bound. The union of the forward rays contains its own translate. On the next block, translated reads match, including the flips made earlier in that block. The same comparison therefore holds after translation and induction gives repetition forever. This excludes full coverage. No least-period or earliest-onset claim is needed.

The implementation adapts Sweep/Annulus.cpp with a larger guarded grid and a selected target list. For displacement (2s,2t), the value sx−ty and parity of x identify a drift line with stride d. The smallest sx+ty along that line starts the whole required comparison. The grid uses its low bit for color. Other bits track visits or reconstruct P by parity. For the restoration of tiles between trials see Sweep/Annulus.md. Each record in [highways.csv](highways.csv) gives q, the zero-based first-read time, elapsed moves from that contact to the **end** of a passing block, and d. The table contains witnesses for replay, not full board snapshots.

[direct.cpp](direct.cpp) uses a separate scalar simulator, undoes individual flips, and checks every block ray without grouping. The subset in [subset.py](subset.py) includes the first eligible point of every row and every site from the 55 finite-only rows. All 11,870 distinct records agree on the contact time, certificate time and displacement.

## Replay

Use Python 3.9+ with assertions enabled. The first command checks hashes, performs the geometric comparison and reconciles the supplied records. The second also rebuilds the progression table and replays the original quick checks and joins. The third adds fresh simulations of the new placements with a C++17 compiler supporting unsigned __int128, such as Clang or GCC. Allow time and memory for the full run. The serial replay may take several minutes or longer.

```sh
python3 -B verify.py
python3 -B verify.py --source
python3 -B verify.py --source --walks
```

The recorded test used two disjoint shards separated by parity of x. The replay uses one job and compares sorted records. For the older exclusion certificates and their trust assumptions see the included original README, Argument.md and Sweep/Proof.md together with Correction.md. The quick mode checks their receipts. The new simulations do not justify any infinite extrapolation along the remaining rays. For the old full finite search through 640, run python3 -B CheckAnnulus.py --full 640 inside an extracted Ant-Review/Sweep folder. This extra command can take considerable time.
