# Thirteen black squares suffice for Langton’s ant to visit every lattice point

**Research note · 26 December 2026**

Payden Miller, project initiator · OpenAI Codex, research, proof, code and writing

[Standalone Lean proof](ThirteenCover.lean) · [Interactive viewer](Thirteen-Squares.html) · [Second argument](TurnWords.md) · [Restrictions on 12-square starts](changes/Changes.md)

## The result

On the infinite square grid start at (0,0) facing north, with east and north positive. The ant reads the current square, turns right on white or left on black, flips the square, and advances one unit in the new direction. Time zero is the initial read. Color exactly these 13 squares black and every other square white.

    (-3,-2)  (-4,-2)  (-5,-1)  (-3, 1)
    (-9,-6)  (-8,-7)  (-7,-8)  (-6,-7)  (-6,-6)
    ( 4, 1)  (-4, 8)  ( 2, 9)  (-2, 8)

**Every lattice point is visited at least once and at most 12 times.** Both bounds are attained. This gives an upper bound of 13 on the minimum number of initial black squares needed to cover the plane. Whether a different start with 12 or fewer black squares covers the plane remains unresolved here.

| Point | Visits | Significance |
| --- | ---: | --- |
| (−3, 3) | 1 | The minimum, reached at step 2,058 |
| (0, 0) | 8 | Includes the initial read |
| (−1, −4) | 12 | The maximum |
| (−10, −2) | 4 | The only point missed by the earlier 13-square start. Here the exact times are 960, 964, 972 and 980. |

## How to verify the main result

Use [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and run the following from this directory. The single file imports only Std. No additional packages, simulations or network services are needed once the toolchain is installed.

    lean ThirteenCover.lean

Check the exit status and compare the output with [ThirteenCover.log](ThirteenCover.log). Read `Ant.turn`, `Ant.step`, `Ant.run`, `Ant.marks` and `Ant.seed` to check the model. The central statement is `Ant.thirteen_cover`. It asserts the existence of a list of exactly 13 distinct points such that every integer pair occurs as the ant’s position at some natural-number time. `Ant.every_square` gives coverage for the specific list above. `Ant.exact_visits` gives the bounds and eventual stabilization of the visit counter at each point. `Ant.once_attained`, `Ant.sharp_attained` and `Ant.old_gap_times` supply the particular witnesses.

Lean checks cardinality and distinctness with `decide` and reports no axioms for that statement. The coverage proof uses `native_decide` for the concrete certificate tests. Its reported dependencies are `propext`, `Classical.choice`, `Lean.ofReduceBool` and `Quot.sound`. This includes trust in Lean’s compiler and native evaluator. Independent peer review and priority have yet to be established.

## Why the proof covers an infinite grid

The proof supplies a list of proposed visits at each lattice point. A visit records a time, an incoming heading and the color read. Write a point as (4X + r, 4Y + s) with residues from 0 through 3. Clip X, Y, X + Y and X − Y individually to [−6, 6]. These four values select one of 337 rows. The residues select a list in the row. Each time has the form a + bX + cY + dX² + eY².

The program `atlas.py` proposes the formulas by interpolation. Lean checks them independently of how they were obtained. It proves an exhaustive partition by coordinate signs, the order of magnitudes, and the smaller magnitude and the gap. Each magnitude parameter is a constant from 0 through 7 or 8 plus an arbitrary natural number. With residues, this gives 10,368 symbolic cases, with overlaps allowed. Within each case Lean checks the stability of the row choices and proves polynomial equalities and inequalities for all parameter values.

The lists begin with the correct initial colors, alternate, and are strictly ordered with nonnegative times. Every event has a valid successor. Every positive-time event has a predecessor that leads to it. The start appears, and every time-zero event agrees with the start. Induction on time proves that the actual walk follows these lists and that each listed event occurs. Each list has length between 1 and 12, including at arbitrarily distant points.

## Other ways to check

Open `Thirteen-Squares.html` locally in a browser. Choose **Old gap** under the map to see the walk at step 960, or select **13 marks** to see the starting board. The map simulates up to 72,000 moves. The lookup uses exact integer arithmetic and the coefficients of the Lean chart for coordinates of up to 80 digits per axis. The JavaScript viewer is outside Lean.

A second computer-assisted argument builds the walk from a prefix of 5,972 moves followed by expanding double laps. See [TurnWords.md](TurnWords.md) for the finite reduction to 138,384 representative points. It uses the starting marks and a separate construction of the walk, with no chart data. With Python 3.9 or later, run

    python3 check13.py

For the integrity checks, cross-file comparison, chart regeneration, Lean build and second argument, run

    python3 verify.py

Use `--lean /absolute/path/to/lean` when Lean is outside PATH. The option `--suite python` skips Lean. With a C++17 compiler, the command below also tests a direct 20-million-step replay and all supplemental exclusion certificates. The replay reports 4,981,790 distinct points including every point of [−1111,1111]². It is a finite consistency test.

    python3 verify.py --suite all

## What changed

The [previous 14-square Board A](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Fourteen) developed from [offroad-ant’s 11-square examples](https://github.com/gtjmpaamgdgtpdj/langton-ant-97#eleven-black-squares). Simply removing (−12,−1) from A produced a 13-square board with one permanent gap. The new board retains eight marks of A, shown in the first and last rows of the list above. The middle row replaces the six marks

    (-8,-6)  (-6,-9)  (-8,-11)  (-13,-6)  (-4,-15)  (-12,-1).

The search retained the first 140 moves and varied the unvisited marks in the southwest. Instead of testing all coordinate combinations, it chose a cell’s initial color when the ant first reached it. It kept partial walks matching A’s crossings of the region boundary at x = −1 or y = 3. The five new marks are first read at steps 165, 171, 197, 199 and 200. The changed walk follows a different expanding spiral. The proof starts from time zero and makes no assumptions about these search choices.

## What this tells us about 12

The [supplement](changes/Changes.md) uses C++ and Python outside Lean. All 8,191 proper subsets of this board eventually enter a repeating highway. The same is true if any two marks are removed and a single black mark is placed anywhere else on the infinite grid. Consequently, with the same initial ant pose, a 12-square covering start would have to put at least two marks outside this set. The proof of coverage with 13 stands on its own.

The verification code is adapted from the project's [MIT-licensed repository](https://github.com/LiftoffLumberjack/langtons-ant-verification). See [LICENSE](LICENSE). All checks in this package were produced within the same AI project.
