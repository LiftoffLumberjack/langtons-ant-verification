# One extra square on the eleven-mark spiral, beyond radius 128

Use the eleven black squares $S$ in [Single.md](Single.md). The initial position is the origin, heading north. White means turn right, black means turn left. Flip the current square, then step. The baseline misses precisely $A=(-3,3)$ and $B=(-2,9)$, as established in [TurnWords.md](TurnWords.md). Write $r(q)=\max(|x|,|y|)$.

The result through radius 128 has two separate parts. The C++ program scan.cpp certifies 65,792 permanent highways. Among the other 246 placements, two marks are never reached, and the rest are proved to leave exactly the same omissions. The proof uses the visit formulas of exceptions.py and joins.py.

## Extend the box one annulus at a time

Each pair of radii $L,R$ with $R-L=64$ specifies $L<r(q)\le R$. On the original board, the verifier follows the ant until every one of the $4(R-L)(R+L+1)$ sites has appeared for the first time. All these sites are initially white. A Boolean array records first visits so a site cannot be counted twice. The verifier fails if the run reaches the array or time limit before exhaustion.

Exactly 128 sites in each such annulus belong to the eight infinite rays in Single.md. Those additions have already been proved to preserve both omissions. The independent script ReplayJoins.py also checks every individual site numerically using exact visit lists. It replays both short segments for each addition, checks the matching exit pose and parity at every site of the continuation, and verifies no extra omission appears. It checks the count and distinctness of the exceptional sites. These are the same eight anchor and stride pairs as in Annulus.cpp. Every other site is sent to the highway verifier.

## Exact shared-prefix simulation

At the first read of $q$ the modified ant is in exactly the baseline pose with one color switched. The program simulates only what happens from this point on. Trials are interleaved in independent workspaces. The speed optimization never uses a similarity between two walks as a reason to accept a certificate.

The master board advances in order of first contact. To reset a workspace for a new trial, take its previous contact time $s$ and the next contact time $t$. Replay the baseline flips between $s$ and $t$ by XOR. Any cell outside the old trial's touched region now has exactly the correct color. For the touched region copy the actual colors from the master at $t$. This restores the whole board. The extra square itself was the first read in that region. Initially all workspaces and the master start with $S$.

To bound the touched region, divide the board into tiles of 64 rows and columns. Each 64-move interval alternates the horizontal and vertical axes, so neither coordinate can change by more than 32. A 65-site interval on an axis intersects at most two aligned tiles. At each interval start the checker records all four tiles in the Cartesian product. Contiguous recorded tiles may be copied together. Each interval also contributes a bound on the greatest radius of any read. The radius bound includes the seed, all baseline reads before contact and all modified reads through certification. Coordinate guards are checked before every interval and leave room for the two-cell ray lookahead.

## Certification for all future time

Every 1,024 moves after first contact the program examines the final 104-step block. It requires equal entering and exiting headings and displacement $d=(2s,2t)$ with $s,t\in\{-1,1\}$. The entering heading is the incoming step immediately preceding the block. For its read positions $p$, form the union of rays $p+kd$ with integer $k\ge0$. The program compares the pre-block color at $z$ to the post-block color at $z+d$ everywhere on that union.

For a fixed transverse coordinate $sx-ty$ and parity of $x$, all sites on that line belong to one progression of step $d$. Its relevant half-ray starts at the least $sx+ty$ among reads of that class. The difference in transverse coordinate between the first and any other block read is at most 103, so the table of 211 entries is sufficient. The program walks each distinct ray up to the radius bound. Once it leaves, neither color can be black farther out, since the coordinates then recede along the same ray outside a convex square. Bit zero holds the color and bit two the parity of the block's flips, recovered by toggling once per read. This handles repeat visits exactly.

The translated block therefore encounters exactly the colors needed to make the same moves. Its flips are translated identically, and translating the union of rays forward keeps it inside itself. Induction proves permanent repetition. The transverse coordinate has finite range on the full walk. Infinitely many squares are missed. Reaching a simulation deadline is a failure to certify, never an escape criterion.

## Reading the receipts

Bit one of the workspace is a separate observer flag, set on $A$, $B$ and the origin just before the modified trajectory begins, then cleared on reading. The turn update reduces $h+1+2c$ modulo four, so this flag cannot influence the walk. The receipts encode hits by weights 1 for $A$, 2 for $B$ and 4 for the origin. Thus mask 7 means the ant visits the origin again and reaches both old holes after meeting the extra square. This is measured through the end of its first successful certificate check. Absent flags make no claim about later visits. The highway proof does not depend on these statistics.

Each receipt gives the largest post-contact time needed at the chosen checking frequency, with an example placement. This is an upper bound for obtaining a certificate and need not be the earliest highway onset. The CPU time and lane order are immaterial. Runs used four or five lanes and two array row pitches. The supplied reference implementation uses four lanes and pitch 4,160 for a logical 4,096-square grid. Padding is only a memory-layout optimization.

Use Python 3.9 or later with assertions enabled. CheckAnnulus.py verifies the saved counts and repeats the exception proofs. Its full mode recompiles the C++17 checkers and compares all receipts. The full check can take tens of minutes. Set CXX to choose a compiler.

```sh
python3 -B CheckAnnulus.py 640
python3 -B CheckAnnulus.py 640 --full
```
