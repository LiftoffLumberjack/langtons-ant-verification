# The diagonal step is forced

The hypothesis in `Discovery.md` can be weakened. Allow the passage translations to be \((t_i,t_i)\), where the \(t_i\) are **any strictly increasing infinite sequence of integers**. All other assumptions remain the same. Then eventually \(t_{i+1}-t_i=2\). The classification in `Discovery.md` applies after shifting the origin to a late passage.

Run `python3 Spacing.py` to reproduce `spacing.txt`. This first runs the corner checks. For the spacing argument only the passage enumeration and signatures from that calculation are used. The assertion that each raw passage returns a signature ensures all 1,876 possibilities are available independently of any spacing constraint.

Index every integer translation \(t\), inserting empty records at the missing translations. Use single levels \(M=t+3\), restricted to \(|d|\le5\). Only translation \(t\) or later can contribute. The contribution at translation \(t+j\) consists of the reads with untranslated maximum coordinate \(3-j\). These masks are obtained by splitting the previous double layers in two and selecting the eleven central diagonals. There are 16 distinct signatures and one additional empty signature.

Apply the same white-start and pruning tests as in `Discovery.md`, stopping at length five. This gives necessary conditions using just the first five possible contributing translations at a level. Later contributions cannot invalidate the need for each earlier read to have its required color. The final 235 edges have only these four occupancy patterns in their last three positions, with 1 marking a passage.

\[
(0,0,0),\quad (0,1,0),\quad (1,0,0),\quad (1,0,1).
\]

Thus two consecutive empty positions sufficiently far along would force all subsequent positions empty. This contradicts infinitely many passages. Consecutive occupied positions are likewise excluded by the list. Occupancy therefore eventually alternates, proving the claim.
