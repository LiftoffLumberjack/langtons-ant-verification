module

/-!
# The definitions

The ant, the highway, lines and crossing lists, copies of a strip, clean values and the families
of the books. The text is the one of `Challenge.lean`, except for `SameList`, `shift`, `Empty` and `copies`:
these are the case `x + y` of `SameListAlong`, `shiftAlong`, `EmptyAlong` and `copiesAlong` in `Sides.lean`.
-/

public section

namespace AntSurgery

/-! ## The ant -/

/-- A square `(x, y)`; north is `(0, 1)`, east is `(1, 0)`. -/
abbrev Square := Int × Int

/-- The unit step for the headings 0 north, 1 east, 2 south, 3 west. -/
@[expose] def unit : Fin 4 → Square
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, 0)

/-- The sum of two squares as vectors. -/
@[expose] def plus (z v : Square) : Square := (z.1 + v.1, z.2 + v.2)

/-- The ant with its grid. -/
structure World where
  pos : Square
  dir : Fin 4
  black : Square → Bool

/-- One step: right on white, left on black, flip the square, one step forward. -/
@[expose] def step (a : World) : World :=
  let d := if a.black a.pos then a.dir + 3 else a.dir + 1
  ⟨plus a.pos (unit d), d, fun z => if z = a.pos then !a.black z else a.black z⟩

/-- `n` steps. -/
@[expose] def run : Nat → World → World
  | 0, a => a
  | n + 1, a => run n (step a)

/-- The ant on `(0, 0)`, facing north, with the black squares `S`. -/
@[expose] def start (S : List Square) : World := ⟨(0, 0), 0, fun z => decide (z ∈ S)⟩

/-- The colour that the ant reads in step `n`, `true` for black. -/
@[expose] def reads (a : World) (n : Nat) : Bool := (run n a).black (run n a).pos

/-- The ant ends on the highway: from some step on it reads what the ant on the empty grid reads
from step 9,977 on. -/
@[expose] def Highway (a : World) : Prop :=
  ∃ T, ∀ i, reads a (T + i) = reads (start []) (9977 + i)

/-! ## Lines and crossing lists (Section 3) -/

/-- The value of a square along the axis `a = x + y`. -/
@[expose] def val (z : Square) : Int := z.1 + z.2

/-- Step `n` crosses the line `w`: it goes from `a ≤ w - 1` to `a ≥ w` or back. -/
@[expose] def Crosses (a : World) (w : Int) (n : Nat) : Prop :=
  ¬(val (run n a).pos < w ↔ val (run (n + 1) a).pos < w)

instance (a : World) (w : Int) (n : Nat) : Decidable (Crosses a w n) :=
  inferInstanceAs (Decidable (¬ _))

/-- What the crossing list records: the heading of the crossing and `x - y` of the square left. -/
@[expose] def mark (a : World) (n : Nat) : Fin 4 × Int :=
  ((run (n + 1) a).dir, (run n a).pos.1 - (run n a).pos.2)

/-- The crossings of the line `w` in the first `n` steps, in their order. -/
@[expose] def crossings (a : World) (w : Int) (n : Nat) : List (Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (Crosses a w i)).map (mark a)

/-- `C(w) = C(w')`, and the lists are finite. -/
@[expose] def SameList (a : World) (w w' : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → crossings a w n = crossings a w N ∧ crossings a w' n = crossings a w' N ∧
    crossings a w N = crossings a w' N

/-! ## Taking a strip out, or repeating it -/

/-- Everything at or above the value `w` moves by `j (2, 2)`. -/
@[expose] def shift (w j : Int) (z : Square) : Square :=
  if w ≤ val z then plus z (2 * j, 2 * j) else z

/-- The strip `w ≤ a < w + 4k` contains no black square of the start. -/
@[expose] def Empty (S : List Square) (w : Int) (k : Nat) : Prop :=
  ∀ z ∈ S, ¬(w ≤ val z ∧ val z < w + 4 * k)

/-- The start with `m` copies of the strip instead of one. For `m = 0` the strip is taken out. -/
@[expose] def copies (S : List Square) (w : Int) (k m : Nat) : List Square :=
  S.map (shift w (((m : Int) - 1) * k))

/-! ## Clean values (Section 4) -/

/-- The steps `i, …, j - 1` repeat after 104 steps, moved by `s (2, 2)`; `s` is 1 or -1. -/
@[expose] def Passage (a : World) (s : Int) (i j : Nat) : Prop :=
  ∀ n, i ≤ n → n + 104 < j →
    (run (n + 104) a).pos = plus (run n a).pos (2 * s, 2 * s) ∧ (run (n + 104) a).dir = (run n a).dir

/-- The value `c` is clean: every step on a square with this value lies in a passage that begins at
least 104 steps before it and ends at least 104 steps after it. -/
@[expose] def Clean (a : World) (c : Int) : Prop :=
  ∀ n, val (run n a).pos = c →
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∃ i j, i + 104 ≤ n ∧ n + 104 < j ∧ Passage a s i j

/-! ## The books (Section 7) -/

/-- One settled family: some numbers are fixed, the others run in steps from a first value, and some
sums of them have a lower limit. -/
structure Family (n : Nat) where
  first : Fin n → Nat
  /-- The step; 0 means that the number is fixed. -/
  by_ : Fin n → Nat
  limits : List (List (Fin n) × Nat)

/-- The points of a family. -/
@[expose] def Family.Has {n : Nat} (A : Family n) (x : Fin n → Nat) : Prop :=
  (∀ a, ∃ t, x a = A.first a + t * A.by_ a) ∧ ∀ l ∈ A.limits, l.2 ≤ (l.1.map x).sum

/-! ## The end of a walk (Section 8) -/

end AntSurgery
