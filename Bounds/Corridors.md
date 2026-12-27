# The exact common width for deletions

Use the thirteen points W in the order in [boards.txt](boards.txt), last line. The ant is at (0,0) facing north. It turns right on white, left on black, flips and advances. For a site p = (x,y) set

$$
w(p)=\min(|x+y|,|x-y|).
$$

**Result.** Across the entire infinite walks of all 8,191 proper subsets of W, the maximum w of any read site is **107**. In particular, after any nonempty deletion, adding any finite number of marks with both |x+y| > 107 and |x−y| > 107 leaves the walk unchanged. None of these changes can restore coverage. A first differing turn would require reading a changed site, which never happens. The number 107 is sharp for preserving every one of these walks. This does not prove that placing an extra mark at width 107 can restore coverage.

## Proof and witness

Run the following in this directory with assertions enabled.

    c++ -std=c++17 -O3 Corridors.cpp -o Corridors
    ./Corridors > strips.out
    cmp strips.out corridors.txt
    python3 -B compare.py

The bit of weight 2 to the power i selects point i, starting at zero. For each mask 0 through 8190 the checker computes a prefix, then certifies a translating block by a half-plane comparison as in [Bands.md](Bands.md). The finite support comparison uses the initial marks and all reads as candidates, and removes duplicate coordinates. All other cells are known white. The 2,048-square scratch board has a checked safety margin. The sum of the prefix lengths was 43,192,240. The longest prefix used was 93,912 steps.

All finite reads are scored directly. For each read in the final block write its highway displacement as (2s,2t) and set u = sx+ty and v = sx−ty. On its entire future ray the scores are

$$
\min(|u+4j|,|v|),\qquad j=0,1,2,\ldots.
$$

Their maximum is exactly |v|. A witness is any j ≥ 0 with u+4j ≥ |v|. This accounts for every future read without a cutoff. The overall maximum 107 is attained at (107,0) at time 74,361 on mask 2,860. The separate unbounded-coordinate Python walk in [compare.py](compare.py) reproduces that read.

## How sparse is the union?

Beyond the finite prefixes, [corridors.txt](corridors.txt) lists 1,128 distinct rays after merging overlapping rays pointing in the same direction. The five columns give s, t, v, the residue of u modulo four and the least u. Each row gives exactly one ray by increasing u in steps of four. Different rays have at most a finite intersection. For parallel rays in one direction, an infinite intersection would force identical keys in the first four columns, which are merged. Oppositely directed rays overlap at most in a finite segment, and nonparallel lines meet at most once.

In the square [−R,R]², the identity |u|+|v| = 2 max(|x|,|y|) shows that each ray contributes R/2 + O(1) sites. Thus the exact leading term for the number of sites **ever** read by at least one of the 8,191 walks is

$$
564R+O(1).
$$

Their union has density zero. The complementary set of marks that are individually invisible to every such walk therefore has density one. This site count concerns the union, not the fraction of randomly chosen boards that cover the plane.

This is a C++ computer-assisted proof with a separate witness check. The Lean verification in [Lean.md](Lean.md) has its own width bound and does not certify the exact value 107 or this counting argument.
