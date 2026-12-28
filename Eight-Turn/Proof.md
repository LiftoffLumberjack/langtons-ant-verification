# Why both phases work and how to tell them apart

## Statement and parameters

Let w = 38 + 2n for n ≥ 0. To the fixed 13 sites add

```
(w−26, w+28), (w−25, w+30), (w−21, w+33).
```

Their x coordinates are distinct and greater than 9. The base lies within radius 9. The largest absolute coordinate is w+33. The radius claim and count follow by solving 71+2n ≤ R for n. The theorem on coverage concerns the infinite plane, however small the initial box.

There are two phases. Write w = 4z + d where z ≥ 10, with d = 0 for Even or d = −2 for Odd. These names refer to the parity of w/2. In the zero-based index n, the parity is reversed. Each phase has its own table of visits. The logical proof that a table is sufficient is shared. Comparing the two tables within a common theorem is important. Proving separately that each phase gives different walks would still allow a walk from one phase to share an infinite ending with a walk from the other.

## From proposed visits to the real ant

A chart proposes a finite list for each point. Each visit specifies time, incoming direction and the color before the flip. Core.lean proves the following criterion.

* Times at a site are nonnegative and strictly increasing. Colors start at the specified initial color and alternate.
* Time zero occurs at the origin, facing north.
* Every later entry has the correct immediate predecessor at the neighboring point and every entry has a correct successor there after its turn and step.

The successor rule keeps the actual walk going. The predecessor rule excludes spurious entries. Induction gives agreement at every time, including each earlier visit count. Thus the eventual count at any point equals the length of its list. No finite observation horizon is assumed.

## Why the computation is exhaustive

For a site (x,y), set X = floor(x/4), Y = floor(y/4), retaining both residues modulo 4. The table key clips X, Y, X+Y, X−Y to [−6,6] and X−z, Y−z, −X−z, −Y−z to [−13,13]. For each of the 16 pairs of residues a tile supplies visit times of the form

```
a + bX + cY + eX² + fY² + gz.
```

Coefficients, colors and directions were fitted from finite walks. Nothing in the proof assumes that the fitting method works. Grid.lean sorts |X|, |Y| and z in all six orders, retaining both signs of each coordinate. Split the smallest value and the two successive gaps into fifteen cases each, namely 0 through 13 or 14 plus an unrestricted nonnegative integer. A case with z below 10 may be skipped only when z is constant. This covers every point and every parameter, with harmless repetitions at ties.

In each resulting case, the site and z are affine expressions in three independent nonnegative integers. The stability test proves the clipped key and residues are fixed, including at each neighbor used by a link. A second test handles the base and translated black sites. Times become quadratics, including mixed terms. Equal coefficients prove equal times. Componentwise nonnegative differences suffice for ordering. Sound.lean proves all these symbolic tests imply the local requirements in Core.lean. The time-zero checks and the sharp visit counts use the four values z = 10 through 13 and the single unrestricted expression 14 + u.

| Phase | Keys | Tiles | Symbolic site tests | Visit entries in the tests |
| --- | ---: | ---: | ---: | ---: |
| Even | 11,112 | 4,273 | 874,240 | 3,628,326 |
| Odd | 11,112 | 4,411 | 874,240 | 3,628,763 |
| Total | 22,224 | 8,684 | 1,748,480 | 7,257,089 |

Counts come from the separate C++ arithmetic audit. It recomputes time polynomials by evaluating them at ten points in the Newton basis. Each basis function is nonnegative on nonnegative integer inputs. The two phases' key counts are added with their phase labels. Each symbolic case can cover many boards. The Lean proof separately verifies the required universal predicates.

## What changed in the nine-visit argument

The key is to use two different heights when necessary. Far north means y is greater than x+100, −x+100 and w+100. There the symbolic tests imply three facts.

1. Sites with nine visits lie between columns −3 and w−21, inclusive.
2. Column −3 attains nine visits at every such height y ≡ 3 (mod 4).
3. Column w−21 attains nine visits at every such height y ≡ w+3 (mod 4).

In the shifted phase the last residue is **1**, so demanding both endpoints at the old common height would fail. In each of the other three directions, all far nine-visit sites have transverse coordinate in [−8,8]. The northern width is w−18 = 20+2n. Even the smallest width exceeds 16.

If two turn sequences agree after independently chosen cuts, their future positions agree up to a fixed translation and quarter-turn rotation. By going sufficiently far, both finite prefixes avoid each chosen point and its image. Thus the total visit counts at corresponding points agree. The two extremal northern columns must map into one of the four directional bands. Their transverse separation is independent of the chosen heights. Only the north can fit them, so the first width cannot exceed the second. Reversing the comparison yields equality. This recovers w across both tables.

Once w is fixed the two extreme columns also force zero horizontal translation. Different cut times would make the horizontal coordinates repeat periodically after a finite prefix, confining the walk to a bounded set of columns. That contradicts coverage. Thus the indices and the cut times both coincide. Moving the cuts together arbitrarily late proves infinitely many disagreements in every other case.

## Forgetting the names of the turns

Record one bit at each time, according to whether the next turn repeats the current one. Two identical bit streams with one matching turn produce matching subsequent turns by induction. The only other possibility is that the turns always disagree.

Mirror.lean rules that possibility out for two finite initial black sets whenever the first walk covers the plane. Opposite turns would make the future paths mirror images up to rotation and translation. Pick a site so distant that it and its image are outside the initial black sets and both finite prefixes. The first walk eventually reaches this site by coverage. Since the motion is one-to-one, the second walk reaches its image at the same relative time for the first time. Both first reads must be white, a contradiction. Thus the same/switch stream suffices, even without left and right labels. This is an infinite-tail uniqueness theorem. It supplies no uniform finite observation length.

## Checking the boundary

A separate certificate proves failure for two nearby placements. Fast.drive executes the finite prefix using a hash set for the current black sites. Escape.lean proves this model agrees with the ant in Highway.lean and proves that its positions equal those in Core.lean. The period check includes the board colors on every forward ray of the 104 read sites. Beyond a certified strip the rays are white. Induction yields a permanent translation by (2,2) every 104 moves and a bound on the transverse coordinate for the whole walk. This excludes coverage.

| w | Extra sites | Permanent highway certified from time |
| ---: | --- | ---: |
| 36 | (10,64), (11,66), (15,69) | 122,731 |
| 39 | (13,67), (14,69), (18,72) | 147,627 |

These times are sufficient. No claim about the first possible time is needed. The first row, combined with coverage for every even w ≥ 38, proves that for any integer k, all placements w = 2j with j ≥ k cover the plane if and only if k ≥ 19. The second row excludes a blanket guarantee for every unit step beginning at w = 38.

## Identifying a walk from a single pattern

[Word.md](Word.md) gives a second route to the uniqueness of the walk and recording time. It uses the actual times of eight-turn matches and the same certified visit tables. The adjacent-turn and single-pattern arguments have different inputs.

## Trust boundary

No sample extrapolation is used in the mathematical conclusion. The finite Lean computations use native_decide and depend on Lean.ofReduceBool. They trust the compiler and runtime. The external programs are optional corroboration. The comparisons at lag 32 in Measurements.md are empirical and logically separate.
