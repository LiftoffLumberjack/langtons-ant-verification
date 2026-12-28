# How the proof works

## 1. Prove the infinite walk from local lists

Write z = 14 + i. The added black sites are (4z−26, 4z+28), (4z−25, 4z+30), (4z−21, 4z+33). The first 13 sites are fixed. In Marks.lean the new coordinates are proved distinct and outside the original set.

At each lattice site a proposed list describes every visit by its time, incoming heading and color. The entries must be strictly ordered, start in the correct color and alternate. There must be an event at the origin at time zero. Each event other than the start must have a matching predecessor and every event must have a matching successor, including the correct step and heading. These obligations are the fields of Valid in Core.lean.

Induction on time proves that the actual ant follows the lists. A predecessor is essential because checking successors alone could leave a second, fictitious trajectory in the lists. Valid.fits proves uniqueness at each time and equality of all prior hit counts. Valid.locate recovers the time at which each listed visit actually occurs. Valid.eventually proves that the cumulative count at each site eventually equals the length of its list. Thus nonempty lists prove coverage, and their lengths give total visit counts.

## 2. Check every site and every parameter

For a point (x,y) use Euclidean quotients X = floor(x/4), Y = floor(y/4) and keep both residues. Each list is selected by the residues and an eight-component key. The first four entries are X, Y, X+Y, X−Y clipped to [−6,6]. The next four are X−z, Y−z, −X−z, −Y−z clipped to [−13,13]. Data.lean contains 7,281 keys sharing 3,018 tiles. Each tile supplies a list for each of the 16 residue pairs.

The proposed visit times have the form

    a + bX + cY + dX² + eY² + fz.

The formulas are guesses. The theorem works for any table passing the checks.

Grid.lean sorts |X|, |Y| and z. It uses three nonnegative gaps, the smallest magnitude and the two successive differences. For each gap there are fifteen cases, 0 through 13 and 14 plus an unrestricted nonnegative integer. The six orders, two signs for each coordinate and sixteen residue pairs give a finite check. Repeated cases at ties do no harm. When z is below 14 the checker requires that it be constant before skipping the case. This leaves 619,520 site tests, counting repetitions.

The resulting coordinates are affine in three independent nonnegative variables. Atlas.forms_ok proves that a successful stability check makes the tile and residues constant throughout the case. This includes cases extending arbitrarily far in space and across infinitely many family members. Neighboring points must pass their own stability tests. The time formulas become quadratic polynomials in the three gap variables, including their pairwise products. A componentwise bound on their coefficients suffices to prove the required time inequalities. Matching coefficients prove exact equalities. Sound.lean transfers the finite tests to the original ant.

## 3. Recognize the family member by the positions of nine-visit sites

A northern site means y exceeds each of x+100, −x+100 and 4z+100. Define eastern, western and southern sites by exchanging and negating coordinates as in Sound.lean. The visit lists prove three facts.

* In the north, sites visited exactly nine times lie in columns −3 through 4z−21.
* At sufficiently large y congruent to 3 modulo 4, both boundary columns have exactly nine visits.
* In the other three directions, sites with nine visits have transverse coordinate between −12 and 12.

The two northern columns are 4z−18 units apart. For z ≥ 14 this is at least 38, exceeding the other directions’ width of 24.

Suppose two infinite turn sequences agree after arbitrary independent cuts. Motion.lean proves that the corresponding positions then agree under one translation and a quarter-turn rotation, possibly the identity. A finite prefix can affect only a bounded region. For sites far enough from both prefixes the total visit counts therefore agree under that same rigid motion.

Choose two nine-visit sites in the first walk on the boundary columns at the same sufficiently large height. If the rotation sends north to any other direction, their images cannot both fit inside the width of 24. If it preserves north, the first width must fit into the second. Interchanging the walks gives equality of widths and hence equality of z. Distinct.lean implements this argument without needing to align the starts of laps.

## 4. Recover the time offset

For equal parameters an agreement must preserve north and both horizontal boundaries. Hence there is no horizontal translation. If the two time offsets differed, the horizontal coordinates would repeat with a positive period after a finite prefix. The walk would stay within a bounded range of columns, contradicting coverage. Period.lean and Refinements.lean show that the two cuts must also be at the same time.

## 5. Check the evidence separately

The C++ tool reads Data.lean and reevaluates each quadratic at ten points to obtain coefficients in the Newton basis. Those basis functions are nonnegative at nonnegative integer arguments. The tool checks the visit order, colors, links, coverage and nine-visit conditions using these coefficients. This is an arithmetic cross-check by the same project, with a different implementation. The formal proof does not call it.

The generator in tools/guess.cpp simulates a bounded collection of walks and fits candidate coefficients. Neither the completeness of the simulations nor the accuracy of floating-point fitting is a premise of the theorem. The delivered Lean proof checks integer coefficients against all symbolic cases. The fresh-process audit reports the precise trust assumptions.
