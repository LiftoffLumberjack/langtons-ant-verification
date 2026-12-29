# Why the choices are independent

## Start the ant

A move begins with a read of the current site. Turn right on white or left on black, flip the site, and walk one unit in the new direction. Time t counts completed moves just before the next read. East and north are positive. The ant starts at (0,0) facing north. The [reference board](Thirteen/Core.lean) has these black sites.

    (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7) (-7,-8)
    (-6,-7) (-6,-6) (4,1) (-4,8) (2,9) (-2,8)

A slot is a pair of nonnegative integers (i,j). Set X = 24 + 4i and Y = 52 + 4(i+j). Choose a bit b in {0,1} independently for each selected slot. At time zero add these three black squares.

    (X+b,Y), (X+b,Y+1), (X+b+1,Y+1)

All other sites begin white. This construction uses phase zero of the parent proof. The general composition theorem permits any list of its patches with disjoint ten-site footprints.

## One detour

The [reference chart](Region.lean) supplies the entrance time

    s = 51,517 + 7,304i + 7,336j + 256(i+j)².

At time s the ant is at (X+1,Y) heading west. In the following table, each letter gives a turn at time s through s+7, in order. The slot with b = 0 begins to differ at s+1 and rejoins at s+8. The choice b = 1 differs at s and rejoins at s+7. Each detour lasts seven moves.

| Walk | Eight turns | Last turn in this window |
| --- | --- | --- |
| Reference | RRRRLLLL | L |
| b = 0 | RLLLLRRR | R |
| b = 1 | LLLRRRRL | L |

During this window the positions read in each of the three walks are among ten sites, listed relative to (X,Y).

    y =  1     x = 0, 1, 2
    y =  0     x = 0, 1, 2, 3
    y = −1     x = 1, 2, 3

The reference and each modified walk agree everywhere in time outside the window on the pose and current read. The [single-window calculation](Window.lean) and [permanent agreement proof](Forever.lean) also show that the modified walk is a full cover. The three lasting differences from the reference are at offsets (1+b,−1), (2+b,−1), (2+b,0).

## Why the proof scales

The footprints fit inside [X,X+3] × [Y−1,Y+1]. Different i give disjoint horizontal intervals. Equal i and different j give disjoint vertical intervals. Only one slot can own any site. This is checked in [Slots.lean](Slots.lean).

To each lattice site z assign the isolated walk for the patch containing z. Assign the reference walk to all remaining sites. This function is called **owner** in [Composition.lean](Composition.lean). The initial color at each z is its owner’s initial color. At time t, call the owner of the reference ant’s position the active walk.

The central induction **compose** simultaneously proves two statements for every time t.

1. The combined ant has the active walk’s position, heading and read.
2. At every z the combined ant has exactly the number of visits made to z by its owner up to time t.

The difficult case is a change of active walk. An isolated walk can disagree with the reference only while both positions are in its own footprint. Consequently the incoming walk agrees with the reference on the preceding step, and the departing walk agrees with it upon arrival at the new site. Their poses coincide at the transition. For visit counts, **visits** proves that the active walk is at z exactly when the owner of z is at z. Thus precisely the correct counter increments. At the new position the initial color and counter together give the correct next read.

This proof handles every finite disjoint list at once. It requires no assumption that the combined walk has covered the plane or that the detours occur in a prescribed order. Since each site inherits its owner’s visit count at every time, it inherits its final bound from one of the already proved walks. See [Consequences.lean](Consequences.lean). The sites (−3,3) and (−1,−4) attain one and twelve visits respectively.

## Counting, synchronization and the grid

[Population.lean](Population.lean) counts the initial additions and final differences as disjoint unions. The 13 seed marks lie below all footprints. Hence there are 13+3k distinct initial black sites and eventually exactly 3k persistent color differences from the reference. The latter are never visited again after the common cutoff.

At time s+7 the actual turn recovers the slot’s bit, with R for zero and L for one. For a fixed ordered list of slots, **decode_ok** recovers the entire input word. The [catalogue](Catalogue.lean) contains all binary words of the required length exactly once and maps them to distinct boards. Its length is 2ᵏ. Even after agreement begins, two distinct boards must still differ in color somewhere since the joint evolution of pose and full grid is reversible.

For two assignments to the same slots, agreement from T onward is equivalent to s+8 ≤ T for every slot on which they differ. Necessity follows from the differing turns at s+7. Sufficiency follows from agreement on equal slots and the return to the reference for completed slots. This is proved for both turn-only and full movement observations in [PairClock.lean](PairClock.lean). Identical assignments have cutoff zero.

## The displayed collection

Define n as in the README. Enumerate rows m = i+j from n down to 0 and, within a row, take i from 0 up to m with j = m−i. Stop after k slots. The [triangle proof](Triangle.lean) counts (n+1)(n+2)/2 possible positions and bounds every finish time by 51,525 + 7,336n + 256n². For k > 0 the first chosen slot (0,n) attains that time. Its two orientations disagree on the preceding turn, making the common cutoff sharp. For zero choices the collection is the reference alone.

For example the first two slots for k = 2 are (0,1) and (1,0). The two windows start at 59,109 and 59,077. Four boards each start with 19 black sites. Their first common cutoff is 59,117 completed moves.
