# Removing the timing limits after the ten-mark opening

**Claim.** Among starts that agree with the covering 13-mark example through the turn at time 1,231 inclusive, the exact minimum for full coverage is 13. This result allows arbitrarily late changes after that opening. It leaves different openings unresolved.

The positions of the first ten marks are specified in Last.md. The proof starts with that note's exhaustive checks for first contacts through time 6,500 and its highway proof for ten marks alone. For times 6,501 through 11,999, Next.cpp uses the same proof with 88 additional periods and checks 825 first contacts, 2,427,005 second-contact representatives, including 18,150 infinite families.

## Reproduction

Run the check in Last.md, then run these commands in this directory. The final Python step is necessary. It handles entries that Beyond.cpp leaves for a further check. Each C++ program must exit successfully.

    c++ -O3 -std=c++17 Next.cpp -o Next
    ./Next 11999 88
    c++ -O3 -std=c++17 Beyond.cpp -o Beyond
    ./Beyond 88 > Beyond.txt 2>defer.log
    c++ -O3 -std=c++17 Order.cpp -o Order
    ./Order 88 > Order.txt 2>order.log
    c++ -O3 -std=c++17 QuickRepair.cpp -o QuickRepair
    python3 VerifyFinal.py

## The first extra mark

Let A and B denote the two additional initially black marks in chronological order of first encounters, when those encounters occur. An unseen mark has no effect. The ten-mark baseline has already entered a southwest highway before time 12,000. Its certificate compares colors and prior visits. Its 22 fresh reads at times 12,000 through 12,103 are therefore representatives of all subsequent possible first encounters with A. Their translates have displacements that are nonnegative multiples of d = (−2,−2). Set U = −x−y, so translating by d adds four to U. Every original mark and the origin have U at most 15.

For a cut at k, split the plane into U less than k and U at least k. Record each crossing in order by direction and transverse coordinates at the two endpoints. As explained in [Bands.md](Bands.md), matching lists at k and k+4 allow insertion of a copy of the initially white band at k through k+3. All points at or above k+4 move by d. A rigorous check of the infinite tail requires a certified final block on one exterior side with drift pointing outward or parallel. The routine cut checks these conditions. Inserting bands is valid whenever the representative trajectory passes the checks. The exact crossing lists of the new trajectory are obtained by keeping those below the insertion and translating those above it. A copied band duplicates its own ordered local visits.

For each representative A the eleven-mark board has matching lists at 88 and 92. The crossing lists also match up to arrival at A. Thus any number of bands can be inserted here. The resulting trajectory reaches A translated by the required multiple of d. This proves escape even for arbitrarily distant A when B is absent or never read.

The pre-contact list check is important. On duplication the paths before and after contact correspond separately. Consequently the fresh positions available for B after A in a walk with n bands inserted are exactly the following transforms of the fresh positions of the representative walk.

* A point with U below 88 stays fixed.
* A point at U of 92 or greater moves by n d.
* A point with U from 88 through 91 has one copy at each shift j d with 0 ≤ j ≤ n.

In particular no fresh position on the return leg is lost.

## The second extra mark

For each eleven-mark representative, enumerate the possible second contacts, with the same single-band proof as Next.cpp for the reference block. Write e for the translation of this eleven-mark highway. The second contacts in that reference block may thus also move by arbitrary nonnegative multiples of e. If e = d, the representative must have U at least 92. If e = −d, it must have U below 88. If e is perpendicular to d, it leaves U unchanged. The checker verifies these alternatives.

For each resulting twelve-mark walk, the verifier checks one or both of the following band insertions in the U coordinate. The bands here are allowed to differ from the one used to enumerate the positions.

* For U(B) below 92 it finds a cut of level k at least 100 with k+4 at most U(A). Inserting a band shifts A alone.
* For U(B) at least 88 it finds a cut of level k between 17 and 84 inclusive. Inserting a band shifts both A and B.

If both apply, the cuts are separated. One can insert the required number of upper bands first, then lower bands. The upper insertions do not change the lower crossing lists. This realizes all the shifts in the middle region.

## Why independent insertions are compatible

For a reference B, insert bands in the e direction first. If e is parallel to d, the e band is beyond the U cuts on the appropriate side. The U lists remain unchanged. If e is perpendicular to d, call the two levels of the e cut h and h+4. Both endpoints of every crossing at either U cut must lie below h or both at or above h+4. No U crossing belongs to the band that is copied.

Order.cpp rechecks all 484 reference cases with an extra requirement for perpendicular directions. For each U crossing it includes both counts of earlier crossings of e cuts h and h+4 in the compared records. Thus the U lists agree **within each exterior excursion**. Indeed, corresponding U crossings have the same e coordinates because their endpoints differ by d. The count for h indexes the low exterior excursions, and the count for h+4 indexes the high exterior excursions.

After inserting any number of e bands, each exterior sees exactly its old sequence of excursions, with the same flips in each excursion. In the high exterior, translate the positions by the total e displacement. Even if the two exterior sequences interleave differently after insertion, in each excursion the two U lists are equal under translation by d. The copies of the band contribute no U crossings. Concatenating in the new chronological order therefore gives equal U lists. The e insertion preserves the needed U tail condition, since it either leaves U unchanged or moves the tail farther outward.

## Deferred checks

Some twelve-mark trajectories escape but lack one or more suitable U bands at the first trial. Beyond.cpp identifies 529 of these. Order.cpp identifies the same two deferred reference families among the 484 cases where the extra order check matters. VerifyFinal.py checks this agreement. It passes only explicit cut failures to QuickRepair.cpp, which directly rechecks each deferred case including its unshifted placement.

Use indices i and j for the numbers of A-only and joint shifts, respectively. A moves by (i+j)d and B moves by jd. For initial U(B) below 88 allow only i, for U(B) at least 92 allow only j, and for the middle band allow both. QuickRepair.cpp starts at (0,0). At each tested index pair, certify the highway directly by forward rays, including all initial marks in the bounds. For a reference family, also prove the e band and its compatibility. In these two deferred reference families e is perpendicular to d.

For an A-only shift find a U cut k strictly above B and at least 17, with k+4 no higher than A. For a joint shift find a cut at least 17 with k+4 no higher than either mark. If both are needed and found, the cuts are disjoint and cover the full quadrant of remaining indices. If only one is found, all increments in that coordinate alone are settled. The verifier then queues the immediate next pair along each required coordinate whose cut was missing. For any target pair at or above the current one, it is either covered by the available insertions or lies above a queued successor. Induction on the index distance to the target proves coverage of every required case. The checker stops unsuccessfully if the proof would need an index sum above 120.

## Audit details

The two finite ranges use 729 + 825 first contacts, and the infinite range uses 22 representatives. In the three ranges there are respectively 1,246,649, 2,427,005 and 66,017 second-contact tests. They total 3,739,671. The independent order check repeats the final 484 families. The final repair run verifies 529 deferred records using 2,848 tests and reaches a maximum shift-index sum of 29. Shifting by one period always changes both coordinates by two units in magnitude.

The band argument can also be phrased as interleaving lists of excursions. At a join the two half-traces have the same ordered crossing list. Starting in the prescribed exterior, each crossing sends control to the other half with exactly the next incoming edge on its list. The terminal exterior uses the whole crossing list, so the other side has also used all its entries and has no unconsumed excursion. This applies to a finite prefix ending in an exterior as well as to a walk ending in an exterior highway. It justifies tracking first reads on both sides of the encounter with A when the first band is repeated.

## Additional cross-check

The slower Second.cpp uses the pre/post half-plane and prior-visit certificate on each deferred trial. It also checks the perpendicular cut order by using the relevant exterior's own crossing count. The output agrees on the 529 records, 2,848 tests, and maximum depth 29. This rerun shares enumeration logic with the other checker. To reproduce it in a fresh copy of this folder, compile Second.cpp to the executable name QuickRepair instead of compiling QuickRepair.cpp. Then run VerifyFinal.py against the same two logs and two receipts. The Python driver captures progress printed to standard error. This additional check is optional.
