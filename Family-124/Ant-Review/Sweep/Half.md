# Completing the large-parameter part of family 124

Apply the rule and the eleven-mark start S of [Single.md](Single.md). The twelfth mark has coordinates

$$
q=(4L-1,-4(L+H)-24).
$$

**Theorem.** For every L,H at least 144 the modified ant eventually follows a permanent translating highway. It misses infinitely many squares. [Jump.md](Jump.md) covers H even or L odd. The mode 3 proof in [Growth.md](Growth.md) covers L congruent to 2 modulo 4, H odd, starting at (134,127) and (134,129). This note proves the remaining two residue pairs, L divisible by four and H odd.

In these last two classes the earliest perpetual translation of the poses by (−2,−2) every 104 steps begins exactly

$$
T = 4622L + 5586H + 436587
$$

steps after first contact, at (−4(L+H)−39,123). The reference time is the instant just before reading q. The ant first reads q in row 11, copy L, offset 10 of double lap L+H by [FirstReads.md](FirstReads.md). The certificate for these two classes has a linear length after first contact. The quadratic sweep in [Jump.md](Jump.md) occurs in the even-H branch.

## Reproduction

Compile with assertions enabled. [Half.cpp](Half.cpp) uses two base cases and checks the strip construction below. Its output is [half.txt](half.txt).

    c++ -O3 -std=c++17 Half.cpp -o half
    ./half > actual.txt
    cmp actual.txt half.txt

## Expansion

The representatives are (l,h) = (144,145) and (144,147). Increase l by 4i and h by 4j for arbitrary nonnegative integers i,j. A site z receives two velocity vectors A and B, and possibly one additional vector D with a type 0 or 1. Its images are

$$
z+8iA+8jB+8kD.
$$

Without a type set k=0. For type 0 take every k from 0 through i, and for type 1 take every k from 0 through j.

The construction uses a different primary coordinate on either side of the vertical axis. In the strict left half-plane use the signed horizontal coordinate. In the closed right half-plane use the signed vertical coordinate. The other coordinate is called secondary. On the absolute value of each primary coordinate, use four disjoint intervals of width 8, listed in increasing order.

| Half-plane | Starts of primary intervals | Types |
|---|---|---|
| Left | l, 2l+h, 2l+3h, 4l+4h−250 | 0,1,1,0 |
| Right | h, 3h, 4h+l, 4h+3l | 1,1,0,0 |

Every corresponding interval is copied i or j additional times according to type. Positions past it shift outward by the same total width. In `tag`, each primary interval uses this rule irrespective of the branches for diagonals, displaced diagonals and opposite slopes. In these branches the secondary motion is tied to the primary, sometimes with the opposite sign. Elsewhere it can have independent insertion intervals. The displacement for each branch is specified exactly in the function, with 85 as the main tolerance and asymmetric bounds for the opposite slopes. These tests operate only at the two representatives. On the extreme left edge the first secondary start is changed to 240. On the outer lower right edge a single horizontal interval of width 16 replaces the two type-0 secondary intervals. Its copy direction D has horizontal component 2. A site requiring two independent copy indices is rejected.

## Why these checks suffice

* **No collisions.** The checker visits all black sites at contact and all sites of the representative path through its endpoint. Horizontal displacement is nonpositive on the left and nonnegative on the right, so the images of the halves are disjoint. In each half the primary insertion rule separates distinct primary coordinates. A primary image fixes the primary copy index whenever one is needed. The function `separate` now sorts each column or row by the signed secondary coordinate. For neighbors with different tags it checks order of secondary shifts coefficientwise, testing both endpoints of any shared index and the adverse extrema for independent indices. Equal-tag sites shift together except in an independent secondary band. Within such a band their absolute secondary coordinates lie in one interval of width 8 or 16 as checked in the code, with sign fixed by the direction. Their distinct residues modulo that width keep them apart, including across copies. This is the disjointness argument of [Growth.md](Growth.md) applied to two half-planes.
* **Initial board.** For both parameters all starting and ending velocity components are in −2 through 2, in units of 8. The recurrence proof of [Growth.md](Growth.md) therefore uses 25 possible monomial roots and one extra factor for the constant root, in each parameter. The true board's increments are multiples of 16 and are among those velocities. The program verifies the full black support, position and heading over the entire 26 by 26 array for each representative. The base case is immediate. Both recurrences then give exact equality for every i,j. Samples fit in the checked 4096 by 4096 grid and do not restrict the size of the conclusion.
* **Trace.** At an interface `level` stores twice the cut plus a bit selecting the signed coordinate. This coordinate increases by 8 in the strip direction per copy, or by 16 for the double horizontal band. The code checks the correct adjacent velocities, that each crossing straddles the appropriate cut, and that the two lists of directed crossing records agree after translating by 8D. It does so separately for each chronological group with the same band. In the double band the normalized direction has unit horizontal component and the width is 16. The ordered crossing argument in [Growth.md](Growth.md) thus applies directly. Each ordinary visit is retained once and every band visit occurs once in each copy. The order of visits at each image site is unchanged.
* **Tail.** The eventual 104-step block passes the forward-ray color equality and translation test of [Growth.md](Growth.md). The final part of the walk is on the far left. The leftward shift of the last block is 16i+16j, the largest available, and the entire region of relevant reads shifts with it. This region begins beyond the contact support. No site outside it can interfere with the shifted block. Its translation therefore persists forever.
* **Exact onset.** Starting with this certified tail, `onset` checks the poses backwards against their translates 104 steps later until equality first fails. It verifies the displayed formula and location in the representative. Every pose from the failing one through the last block has the same ordinary translation. Consequently that same failure and every subsequent success are preserved, with no inserted step in the suffix. The earlier part includes exactly 18,488 visits in type-0 bands and 22,344 in type-1 bands. The duration therefore increases by 18,488i+22,344j. The position moves left by 16i+16j. This proves both formulas, including minimality for the indicated 104-step translation of poses.
