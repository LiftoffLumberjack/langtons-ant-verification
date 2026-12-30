module

public import AntSurgery.NoContact
import all AntSurgery.NoContact
import all AntSurgery.Windows
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import all AntSurgery.Contact
import all AntSurgery.Tree
import AntSurgery.Walk
import AntSurgery.Records
import AntSurgery.Period

/-!
# Gaps without contact and clean zones together

A start `S` has several gaps. Some of them are changed without contact, those with an earlier square `q` first; after them the gaps
with clean zones are changed. All conditions speak of the walks of `S` and of the starts before it, not of the changed starts: a
gap without contact stays one after a change of another one, and clean zones stay clean.
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-- A gap that is changed without contact. Its part is the clean zone, `before` is the number of squares of the start that stand
before the square `q`, which lies above the strip (`up`) or below it, and the strip gets `copies` copies. -/
structure FreeGap extends Gap where
  copies : Nat
  up : Bool
  before : Nat
  deriving DecidableEq, Repr

/-- The move of the side of `q`. -/
@[expose] def FreeGap.shift (c : FreeGap) : Square := periods c.s c.t (move c.width c.copies c.up)

/-- The start is `S = P ∪ {q} ∪ R`, in this order. The change is one without contact for `P`, `q` and `R`, and also if some of
the last squares of `R` are left out: the walks of the starts between `P ∪ {q}` and `S` stay on the side of `q` as well. -/
@[expose] def FreeGap.Holds (c : FreeGap) (S : List Square) : Prop :=
  ∃ P q R T, S = P ++ q :: R ∧ P.length = c.before ∧
    ∀ Q, Q <+: R → NoContact P q Q c.s c.t c.low (c.high - 1) c.line c.width c.copies T c.up

/-- A gap that is changed after `c` and lies along the same axis lies on the side of `q`. -/
@[expose] def FreeGap.Beside (c : FreeGap) (g : Gap) : Prop :=
  (g.s = c.s → g.t = c.t → if c.up then c.line + 4 * c.width ≤ g.low else g.high ≤ c.line) ∧
    (g.s = -c.s → g.t = -c.t → c.up = false)

/-- The gap `d` after the change of `c`. -/
@[expose] def FreeGap.next (c d : FreeGap) : FreeGap := { d with toGap := c.toGap.after c.copies d.toGap }

end

/-! ## The end of a walk after a change -/

/-- Late in the walk the ant stays on one side of the strip, and the new walk is the old one, moved with this side. -/
theorem late_moved {S : List Square} {s t w : Int} {k : Nat} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (below : 0 < w)
    (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m N : Nat) : ∃ n u, N ≤ n ∧
      ((∀ d, along s t (run (n + d) (start S)).pos < w ∧
          (run (u + d) (start (copiesAlong S s t w k m))).pos = (run (n + d) (start S)).pos) ∨
        ∀ d, w + 4 * k ≤ along s t (run (n + d) (start S)).pos ∧
          (run (u + d) (start (copiesAlong S s t w k m))).pos = plus (jump s t (((m : Int) - 1) * k)) (run (n + d) (start S)).pos) := by
  obtain ⟨n, hn, _, park⟩ := late hs ht below same N
  obtain ⟨n₀, u₀, hn₀, all⟩ := late_matches hs ht below free same m n
  have known := all 0
  rw [Nat.add_zero, Nat.add_zero] at known
  have park' : (∀ i, along s t (run (n₀ + i) (start S)).pos < w) ∨ ∀ i, w + 4 * k ≤ along s t (run (n₀ + i) (start S)).pos := by
    obtain ⟨e, rfl⟩ := Nat.le.dest hn₀
    rcases park with p | p
    · exact Or.inl fun i => by rw [Nat.add_assoc]; exact p _
    · exact Or.inr fun i => by rw [Nat.add_assoc]; exact p _
  have copy := known.rest park'
  refine ⟨n₀, u₀, by omega, ?_⟩
  rcases park' with p | p
  · refine Or.inl fun d => ⟨p d, ?_⟩
    have low := p d
    obtain ⟨I, one, here⟩ := copy_move.mp (copy d)
    unfold Move InStrip at one
    have : I = 0 := by rcases one with ⟨_, e⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rw [here, this, still]
  · refine Or.inr fun d => ⟨p d, ?_⟩
    have high := p d
    obtain ⟨I, one, here⟩ := copy_move.mp (copy d)
    unfold Move InStrip at one
    have : I = ((m : Int) - 1) * k := by
      rcases one with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e⟩
      · omega
      · omega
      · exact e
    rw [here, this]

theorem last_moved {a b : World} {s t w D : Int} {v : Square} {n u : Nat} (value : ∀ z, along s t (plus v z) = along s t z + D)
    (walk : ∀ d, (run (u + d) b).pos = plus v (run (n + d) a).pos) (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong a s t w n) :
    ∃ N, ∀ n, N ≤ n → ¬CrossesAlong b s t (w + D) n := by
  obtain ⟨N, last⟩ := last
  refine ⟨u + N, fun x hx cross => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, x = u + d := ⟨x - u, by omega⟩
  refine last (n + d) (by omega) ?_
  have one := value (run (n + d) a).pos
  have two := value (run (n + (d + 1)) a).pos
  rw [← walk] at one two
  unfold CrossesAlong at cross ⊢
  rw [Nat.add_assoc] at cross ⊢
  omega

/-! ## How the other gaps move -/

/-- The gap `g` moves by `D` values when `c` is changed. -/
structure Moved (c : FreeGap) (g : Gap) (D : Int) : Prop where
  after : c.toGap.after c.copies g = { g with line := g.line + D, low := g.low + D, high := g.high + D }
  value : ∀ z, along g.s g.t (plus c.shift z) = along g.s g.t z + D
  which : (g.s = c.s ∧ g.t = c.t ∧ D = 4 * move c.width c.copies c.up ∧
      if c.up then c.line + 4 * c.width ≤ g.low else g.high ≤ c.line) ∨
    (g.s = -c.s ∧ g.t = -c.t ∧ c.up = false ∧ D = 0) ∨ (g.s * g.t = -(c.s * c.t) ∧ D = 0)

theorem FreeGap.moves {c : FreeGap} {g : Gap} (hc : (c.s = 1 ∨ c.s = -1) ∧ (c.t = 1 ∨ c.t = -1))
    (hg : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)) (beside : c.Beside g)
    (inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high) : ∃ D, Moved c g D := by
  have none : ({ g with line := g.line + 0, low := g.low + 0, high := g.high + 0 } : Gap) = g := by
    simp only [Int.add_zero]
  rcases four_ways hc.1 hc.2 hg.1 hg.2 with ⟨es, et⟩ | ⟨es, et⟩ | other
  · have far := beside.1 es et
    refine ⟨4 * move c.width c.copies c.up, ?_, fun z => ?_, Or.inl ⟨es, et, rfl, far⟩⟩
    · unfold Gap.after
      cases up : c.up with
      | true =>
        rw [up] at far
        simp only [ite_true] at far
        rw [case_yes ⟨es, et, by omega⟩]
        simp only [move, ite_true]
      | false =>
        rw [up] at far
        simp only [Bool.false_eq_true, ite_false] at far
        by_cases h : g.s = c.s ∧ g.t = c.t ∧ c.line + 4 * c.width ≤ g.line
        · have : c.width = 0 := by omega
          rw [case_yes h]
          simp only [move, Bool.false_eq_true, ite_false, this, Int.natCast_zero, Int.mul_zero]
        · rw [case_no h]
          simp only [move, Bool.false_eq_true, ite_false, Int.mul_zero]
          exact none.symm
    · rw [es, et]
      exact along_moved hc.1 hc.2 _ z
  · have up := beside.2 es et
    refine ⟨0, ?_, fun z => ?_, Or.inr (Or.inl ⟨es, et, up, rfl⟩)⟩
    · unfold Gap.after
      rw [case_no (by rcases hc.1 with h | h <;> omega), none]
    · unfold FreeGap.shift
      rw [up]
      show along _ _ (plus (jump _ _ 0) _) = _
      rw [still, Int.add_zero]
  · refine ⟨0, ?_, fun z => ?_, Or.inr (Or.inr ⟨other, rfl⟩)⟩
    · unfold Gap.after
      rw [case_no ?_, none]
      rintro ⟨es, et, _⟩
      rw [es, et] at other
      rcases hc.1 with h | h <;> rcases hc.2 with h' | h' <;> rw [h, h'] at other <;> omega
    · rw [Int.add_zero]
      exact still_value hc.1 hc.2 hg.1 hg.2 other _ z

section moved

variable {c : FreeGap} {g : Gap} {D : Int} (moved : Moved c g D) (hc : (c.s = 1 ∨ c.s = -1) ∧ (c.t = 1 ∨ c.t = -1))
  (hg : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)) (below : 0 < c.line) (low : 0 < g.low)

include moved hc hg below low

omit hc hg in
/-- The gap stays on the positive side. -/
theorem Moved.positive : 0 < g.low + D := by
  rcases moved.which with ⟨_, _, e, far⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩
  · cases up : c.up with
    | true =>
      rw [up] at e far
      simp only [move, ite_true] at e far
      have : 0 ≤ (c.copies : Int) * c.width := Int.mul_nonneg (by omega) (by omega)
      have : ((c.copies : Int) - 1) * c.width = c.copies * c.width - c.width := by rw [Int.sub_mul, Int.one_mul]
      omega
    | false =>
      rw [up] at e
      simp only [move, Bool.false_eq_true, ite_false] at e
      omega
  · omega
  · omega

/-- A square outside of the strip that is changed and outside of an interval in the other gap stays outside of this interval. -/
theorem Moved.off {x y : Int} (hx : g.low ≤ x) (hy : y ≤ g.high) {z : Square}
    (out : ¬(c.line ≤ along c.s c.t z ∧ along c.s c.t z < c.line + 4 * c.width))
    (off : ¬(x ≤ along g.s g.t z ∧ along g.s g.t z < y)) :
    ¬(x + D ≤ along g.s g.t (shiftAlong c.s c.t c.line (((c.copies : Int) - 1) * c.width) z) ∧
      along g.s g.t (shiftAlong c.s c.t c.line (((c.copies : Int) - 1) * c.width) z) < y + D) := by
  have value := along_moved hc.1 hc.2 (((c.copies : Int) - 1) * c.width) z
  have pos : 0 ≤ (c.copies : Int) * c.width := Int.mul_nonneg (by omega) (by omega)
  have split : ((c.copies : Int) - 1) * c.width = c.copies * c.width - c.width := by rw [Int.sub_mul, Int.one_mul]
  have place : (along c.s c.t z < c.line ∧ shiftAlong c.s c.t c.line (((c.copies : Int) - 1) * c.width) z = z) ∨
      (c.line + 4 * c.width ≤ along c.s c.t z ∧ shiftAlong c.s c.t c.line (((c.copies : Int) - 1) * c.width) z =
        plus (jump c.s c.t (((c.copies : Int) - 1) * c.width)) z) := by
    by_cases h : along c.s c.t z < c.line
    · exact Or.inl ⟨h, shift_low h⟩
    · exact Or.inr ⟨by omega, shift_high (by omega)⟩
  rcases moved.which with ⟨es, et, e, far⟩ | ⟨es, et, _, e⟩ | ⟨other, e⟩
  · rw [es, et] at off ⊢
    cases up : c.up with
    | true =>
      rw [up] at e far
      simp only [move, ite_true] at e far
      rcases place with ⟨h, p⟩ | ⟨h, p⟩ <;> rw [p] <;> omega
    | false =>
      rw [up] at e far
      simp only [move, Bool.false_eq_true, ite_false] at e far
      rcases place with ⟨h, p⟩ | ⟨h, p⟩ <;> rw [p] <;> omega
  · rw [es, et, flip_value] at off ⊢
    rcases place with ⟨h, p⟩ | ⟨h, p⟩ <;> rw [p] <;> omega
  · rcases place with ⟨h, p⟩ | ⟨h, p⟩ <;> rw [p]
    · omega
    · rw [still_value hc.1 hc.2 hg.1 hg.2 other]
      omega

omit hc in
/-- The clean values of the gap, if `c` is changed without contact. -/
theorem Moved.takes {P Q : List Square} {q : Square} {T : Nat}
    (h : NoContact P q Q c.s c.t c.low (c.high - 1) c.line c.width c.copies T c.up) (v : Int) (hv : g.low ≤ v) (hv' : v < g.high)
    (clean : RepeatsAlong (start (P ++ q :: Q)) g.s g.t v) :
    Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) c.s c.t c.line c.width c.copies)) g.s g.t v (v + D) := by
  have takes := h.takes
  rcases moved.which with ⟨es, et, e, far⟩ | ⟨es, et, up, e⟩ | ⟨other, e⟩
  · rw [es, et, e]
    refine takes.2 v ?_
    cases up : c.up <;> rw [up] at far <;> simp only [Bool.false_eq_true, ite_true, ite_false] at far ⊢ <;> omega
  · rw [es, et, e, Int.add_zero]
    have := takes.2 (-v) (by rw [up]; simp only [Bool.false_eq_true, ite_false]; omega)
    rw [up, show move c.width c.copies false = 0 from rfl, Int.mul_zero, Int.add_zero] at this
    refine flip_takes ?_
    rwa [Int.neg_neg, Int.neg_neg]
  · rw [e, Int.add_zero]
    exact takes.1 g.s g.t hg.1 hg.2 other v clean

/-- The same for a change by surgery alone. -/
theorem Moved.repeats {S : List Square} (free : EmptyAlong S c.s c.t c.line c.width)
    (zone : ∀ v, c.low ≤ v → v ≤ c.high - 1 → RepeatsAlong (start S) c.s c.t v) (wide : c.low + 4 ≤ c.high - 1)
    (inside : c.low ≤ c.line ∧ c.line + 4 * c.width ≤ c.high)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) c.s c.t c.line n) (v : Int) (hv : g.low ≤ v) (hv' : v < g.high)
    (clean : RepeatsAlong (start S) g.s g.t v) :
    RepeatsAlong (start (copiesAlong S c.s c.t c.line c.width c.copies)) g.s g.t (v + D) := by
  have both := repeats_copies S c.s c.t hc.1 hc.2 c.low (c.high - 1) zone wide c.line c.width inside.1 (by omega) below free last c.copies
  rcases moved.which with ⟨es, et, e, far⟩ | ⟨es, et, up, e⟩ | ⟨other, e⟩
  · rw [es, et] at clean ⊢
    refine both.2 v _ clean ?_
    cases up : c.up with
    | true =>
      rw [up] at e far
      simp only [move, ite_true] at e far
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    | false =>
      rw [up] at e far
      simp only [move, Bool.false_eq_true, ite_false] at e far
      exact Or.inl ⟨by omega, by omega⟩
  · rw [es, et] at clean ⊢
    rw [e, Int.add_zero]
    have := both.2 (-v) (-v) (flip_repeats.mp (by rwa [Int.neg_neg])) (Or.inl ⟨by omega, rfl⟩)
    have := flip_repeats.mpr this
    rwa [Int.neg_neg] at this
  · rw [e, Int.add_zero]
    exact both.1 g.s g.t hg.1 hg.2 other v clean

/-- A line in the gap that is crossed finitely often stays so, after a change by surgery alone. -/
theorem Moved.last {S : List Square} (free : EmptyAlong S c.s c.t c.line c.width)
    (same : SameListAlong (start S) c.s c.t c.line (c.line + 4 * c.width)) {v : Int} (hv : g.low ≤ v) (hv' : v ≤ g.high)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) g.s g.t v n) :
    ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start (copiesAlong S c.s c.t c.line c.width c.copies)) g.s g.t (v + D) n := by
  have value := along_moved hc.1 hc.2 (((c.copies : Int) - 1) * c.width)
  have pos : 0 ≤ (c.copies : Int) * c.width := Int.mul_nonneg (by omega) (by omega)
  have split : ((c.copies : Int) - 1) * c.width = c.copies * c.width - c.width := by rw [Int.sub_mul, Int.one_mul]
  have zero : ∀ z : Square, plus (jump c.s c.t 0) z = z := still c.s c.t
  -- A line that lies on one side of the whole end of the walk is not crossed there.
  have away : ∀ u : Nat, (∀ d, v + D ≤ along g.s g.t (run (u + d) (start (copiesAlong S c.s c.t c.line c.width c.copies))).pos) ∨
      (∀ d, along g.s g.t (run (u + d) (start (copiesAlong S c.s c.t c.line c.width c.copies))).pos < v + D) →
        ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start (copiesAlong S c.s c.t c.line c.width c.copies)) g.s g.t (v + D) n := by
    intro u side
    refine ⟨u, fun x hx cross => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.le.dest hx
    unfold CrossesAlong at cross
    rw [Nat.add_assoc] at cross
    rcases side with side | side
    · have := side d
      have := side (d + 1)
      omega
    · have := side d
      have := side (d + 1)
      omega
  obtain ⟨n, u, _, walk⟩ := late_moved hc.1 hc.2 below free same c.copies 0
  rcases moved.which with ⟨es, et, e, far⟩ | ⟨es, et, _, e⟩ | ⟨other, e⟩
  · cases up : c.up with
    | true =>
      rw [up] at e far
      simp only [move, ite_true] at e far
      rcases walk with walk | walk
      · exact away u (Or.inr fun d => by rw [(walk d).2, es, et]; have := (walk d).1; omega)
      · exact last_moved (v := jump c.s c.t (((c.copies : Int) - 1) * c.width)) (fun z => by rw [es, et, value, e])
          (fun d => (walk d).2) last
    | false =>
      rw [up] at e far
      simp only [move, Bool.false_eq_true, ite_false] at e far
      rcases walk with walk | walk
      · exact last_moved (v := jump c.s c.t 0) (fun z => by rw [zero, e]; omega) (fun d => by rw [zero]; exact (walk d).2) last
      · exact away u (Or.inl fun d => by rw [(walk d).2, es, et, value]; have := (walk d).1; omega)
  · rcases walk with walk | walk
    · exact last_moved (v := jump c.s c.t 0) (fun z => by rw [zero, e]; omega) (fun d => by rw [zero]; exact (walk d).2) last
    · exact away u (Or.inr fun d => by rw [(walk d).2, es, et, flip_value, value]; have := (walk d).1; omega)
  · rcases walk with walk | walk
    · exact last_moved (v := jump c.s c.t 0) (fun z => by rw [zero, e]; omega) (fun d => by rw [zero]; exact (walk d).2) last
    · exact last_moved (v := jump c.s c.t (((c.copies : Int) - 1) * c.width))
        (fun z => by rw [still_value hc.1 hc.2 hg.1 hg.2 other]; omega) (fun d => (walk d).2) last

end moved

/-! ## The next gap without contact -/

theorem zone_positive {a : World} {s t lo hi w : Int} (start : a.pos = (0, 0)) (below : 0 < w) (high : w ≤ hi + 1) (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c) : 0 < lo := by
  refine Int.lt_of_not_ge fun h => ?_
  have := (zone 0 h (by omega) 0 (by rw [show run 0 a = a from rfl, start]; unfold along; simp)).1
  omega

/-- The conditions for `d`, put together after the change of `c`. The start is `P`, the square `q` is the one of `d`. -/
theorem carry {c d : FreeGap} {D : Int} {P Q : List Square} {q : Square} {T T' : Nat} (moved : Moved c d.toGap D)
    (hc : (c.s = 1 ∨ c.s = -1) ∧ (c.t = 1 ∨ c.t = -1)) (below : 0 < c.line)
    (h : NoContact P q Q d.s d.t d.low (d.high - 1) d.line d.width d.copies T d.up)
    (out : EmptyAlong P c.s c.t c.line c.width)
    (zone : ∀ v, d.low ≤ v → v < d.high → RepeatsAlong (start (copiesAlong P c.s c.t c.line c.width c.copies)) d.s d.t (v + D))
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start (copiesAlong P c.s c.t c.line c.width c.copies)) d.s d.t (d.line + D) n)
    (new : plus c.shift q ∉ copiesAlong P c.s c.t c.line c.width c.copies)
    (first : First (start (copiesAlong P c.s c.t c.line c.width c.copies)) (plus c.shift q) T')
    (later : ∀ z ∈ Q, ∀ n, n ≤ T' → (run n (start (copiesAlong P c.s c.t c.line c.width c.copies))).pos ≠ plus c.shift z)
    (list : copiesAlong (P ++ q :: Q) c.s c.t c.line c.width c.copies =
      copiesAlong P c.s c.t c.line c.width c.copies ++ (q :: Q).map (plus c.shift))
    (walk : ∀ i, (run (T' + i) (start (copiesAlong (P ++ q :: Q) c.s c.t c.line c.width c.copies))).pos =
      plus c.shift (run (T + i) (start (P ++ q :: Q))).pos) :
    NoContact (copiesAlong P c.s c.t c.line c.width c.copies) (plus c.shift q) (Q.map (plus c.shift)) (c.next d).s (c.next d).t
      (c.next d).low ((c.next d).high - 1) (c.next d).line (c.next d).width (c.next d).copies T' (c.next d).up := by
  have next : c.next d = { d with line := d.line + D, low := d.low + D, high := d.high + D } := by
    unfold FreeGap.next
    rw [moved.after]
  rw [next]
  have low := h.low
  have high := h.high
  have wide := h.wide
  have positive := zone_positive (a := start P) rfl h.below (by omega) h.zone
  have positive' := moved.positive below positive
  have zone' : ∀ v, d.low + D ≤ v → v ≤ d.high + D - 1 →
      RepeatsAlong (start (copiesAlong P c.s c.t c.line c.width c.copies)) d.s d.t v := by
    intro v one two
    have := zone (v - D) (by omega) (by omega)
    rwa [Int.sub_add_cancel] at this
  refine ⟨⟨h.signs, ?_, ?_, ?_, new, first, ?_, ?_, ?_⟩, ?_, zone', ?_, ?_⟩
  · show 0 < d.line + D
    omega
  · intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    have := moved.off hc h.signs below positive low (show d.line + 4 * d.width ≤ d.high by omega) (out z hz) (h.free z hz)
    show ¬(d.line + D ≤ _ ∧ _ < d.line + D + 4 * (d.width : Int))
    rwa [show d.line + D + 4 * (d.width : Int) = d.line + 4 * d.width + D by omega]
  · exact same_of_repeats _ d.s d.t h.signs.1 h.signs.2 (d.low + D) (d.high + D - 1) zone' (by omega) (d.line + D) d.width (by omega)
      (by omega) last
  · intro y hy n hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact later z hz n hn
  · intro y hy
    rw [← List.map_cons] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have near := h.near z hz
    have value := moved.value z
    unfold OnSide at near ⊢
    simp only at near value ⊢
    cases up : d.up <;> rw [up] at near <;> simp only [Bool.false_eq_true, ite_true, ite_false] at near ⊢ <;> omega
  · intro i
    have stay := h.stays i
    rw [← List.map_cons, ← list, walk]
    have value := moved.value (run (T + i) (start (P ++ q :: Q))).pos
    unfold OnSide oldLine at stay ⊢
    simp only at stay value ⊢
    cases up : d.up <;> rw [up] at stay <;> by_cases m : d.copies = 0 <;>
      simp only [m, Bool.false_eq_true, ite_true, ite_false] at stay ⊢ <;> omega
  · show d.low + D + 4 ≤ d.high + D - 1
    omega
  · show d.low + D ≤ d.line + D
    omega
  · show d.line + D + 4 * (d.width : Int) ≤ d.high + D - 1 + 1
    omega

/-- The squares of `S` lie outside of the strip. -/
theorem OneSide.empty {P Q : List Square} {q : Square} {s t w : Int} {k m T : Nat} {up : Bool} (h : OneSide P q Q s t w k m T up) :
    EmptyAlong (P ++ q :: Q) s t w k := by
  intro z hz
  rcases List.mem_append.mp hz with g | g
  · exact h.free z g
  · have near := h.near z g
    unfold OnSide at near
    cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at near <;> omega

public section

/-- **Another gap without contact with the same square `q`.** -/
theorem NoContact.next_same {c d : FreeGap} {P Q : List Square} {q : Square} {T T' : Nat}
    (h : NoContact P q Q c.s c.t c.low (c.high - 1) c.line c.width c.copies T c.up)
    (h' : NoContact P q Q d.s d.t d.low (d.high - 1) d.line d.width d.copies T d.up) (beside : c.Beside d.toGap)
    (first : First (start (copiesAlong P c.s c.t c.line c.width c.copies)) (plus c.shift q) T') :
    NoContact (copiesAlong P c.s c.t c.line c.width c.copies) (plus c.shift q) (Q.map (plus c.shift)) (c.next d).s (c.next d).t
      (c.next d).low ((c.next d).high - 1) (c.next d).line (c.next d).width (c.next d).copies T' (c.next d).up := by
  have low := h.low
  have high := h.high
  have wide := h.wide
  have low' := h'.low
  have high' := h'.high
  have wide' := h'.wide
  have positive := zone_positive (a := start P) rfl h'.below (by omega) h'.zone
  obtain ⟨D, moved⟩ := FreeGap.moves h.signs h'.signs beside ⟨low', by omega⟩
  obtain ⟨list, U, first', _, _, later, on⟩ := h.matched
  obtain rfl : U = T' := first'.unique first
  refine carry moved h.signs h.below h' h.free ?_ ?_ ?_ first later list fun i => (on i).pos
  · exact fun v hv hv' => moved.repeats h.signs h'.signs h.below positive h.free h.zone (by omega) ⟨low, by omega⟩ (last_of_same h.same)
      v hv hv' (h'.zone v hv (by omega))
  · exact moved.last h.signs h'.signs h.below positive h.free h.same low' (by omega) (last_of_same h'.same)
  · intro g
    exact h.new ((side_black h.signs.1 h.signs.2 h.free c.copies c.up q (near_old _ (h.near q List.mem_cons_self))).mp g)

/-- **A gap without contact with a later square `r`.** The walk of `P ∪ {q} ∪ Q`, the start before `r`, stays on the side of `q` as
well: this is the hypothesis `h`. -/
theorem NoContact.next_later {c d : FreeGap} {P Q R : List Square} {q r : Square} {T U U' : Nat}
    (h : NoContact P q Q c.s c.t c.low (c.high - 1) c.line c.width c.copies T c.up)
    (all : NoContact P q (Q ++ r :: R) c.s c.t c.low (c.high - 1) c.line c.width c.copies T c.up)
    (h' : NoContact (P ++ q :: Q) r R d.s d.t d.low (d.high - 1) d.line d.width d.copies U d.up) (beside : c.Beside d.toGap)
    (first : First (start (copiesAlong (P ++ q :: Q) c.s c.t c.line c.width c.copies)) (plus c.shift r) U') :
    NoContact (copiesAlong (P ++ q :: Q) c.s c.t c.line c.width c.copies) (plus c.shift r) (R.map (plus c.shift)) (c.next d).s
      (c.next d).t (c.next d).low ((c.next d).high - 1) (c.next d).line (c.next d).width (c.next d).copies U' (c.next d).up := by
  have low' := h'.low
  have high' := h'.high
  have wide' := h'.wide
  have positive := zone_positive (a := start (P ++ q :: Q)) rfl h'.below (by omega) h'.zone
  obtain ⟨D, moved⟩ := FreeGap.moves h.signs h'.signs beside ⟨low', by omega⟩
  obtain ⟨list, _⟩ := h.matched
  obtain ⟨list', T₀, first₀, _, _, later₀, _⟩ := all.matched
  obtain ⟨T', first', until', _, _, on⟩ := h.visits
  obtain ⟨T'', first'', _, _, _, on'⟩ := all.visits
  obtain rfl : T₀ = T' := first₀.unique first'
  obtain rfl : T'' = T₀ := first''.unique first₀
  -- The square `r` is visited after `q`.
  have away : ∀ z ∈ q :: Q, ∀ n, n < T → (run n (start P)).pos ≠ z := by
    intro z hz n hn
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.first.2 n hn
    · exact h.later z hz n (by omega)
  have late : T < U := by
    refine Nat.lt_of_not_le fun g => ?_
    exact all.later r (List.mem_append_right _ List.mem_cons_self) U g
      ((until_squares P (q :: Q) T away U g).1.symm.trans h'.first.1)
  obtain ⟨i, rfl⟩ : ∃ i, U = T + i := ⟨U - T, by omega⟩
  have now := ((on i).2.2.2 r).mpr h'.first
  rw [← plus_turn] at now
  obtain rfl : T'' + i = U' := now.unique first
  have join : P ++ q :: (Q ++ r :: R) = (P ++ q :: Q) ++ r :: R := by simp
  rw [join] at list' on'
  refine carry moved h.signs h.below h' h.empty ?_ ?_ ?_ first ?_ ?_ ?_
  · exact fun v hv hv' => (moved.takes h'.signs h.below positive h v hv hv' (h'.zone v hv (by omega))).repeats
      (h'.zone v hv (by omega))
  · refine last_moved moved.value (n := T) (u := T'') (fun e => ?_) (last_of_same h'.same)
    rw [(on e).1, plus_turn]
    rfl
  · intro g
    rw [list] at g
    rcases List.mem_append.mp g with g | g
    · exact h'.new (List.mem_append_left _ ((side_black h.signs.1 h.signs.2 h.free c.copies c.up r
        (near_old _ (all.near r (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))))).mp g))
    · obtain ⟨z, hz, e⟩ := List.mem_map.mp g
      exact h'.new (List.mem_append_right _ (plus_cancel.mp e ▸ hz))
  · intro z hz n hn e
    by_cases early : n ≤ T''
    · exact later₀ z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)) n early ((until' n early).symm.trans e)
    · obtain ⟨j, rfl⟩ : ∃ j, n = T'' + j := ⟨n - T'', by omega⟩
      rw [(on j).1, plus_turn] at e
      exact h'.later z hz (T + j) (by omega) (plus_cancel.mp e)
  · rw [list', list, List.append_assoc]
    exact congrArg _ (by simp [FreeGap.shift])
  · intro j
    rw [Nat.add_assoc, (on' (i + j)).1, plus_turn, Nat.add_assoc]
    rfl

end

/-- **After a change without contact the next gaps without contact still are such gaps.** -/
theorem FreeGap.Holds.next {c d : FreeGap} {S : List Square} (h : c.Holds S) (h' : d.Holds S) (order : c.before ≤ d.before)
    (beside : c.Beside d.toGap) : (c.next d).Holds (copiesAlong S c.s c.t c.line c.width c.copies) := by
  obtain ⟨P, q, R, T, e, size, all⟩ := h
  obtain ⟨P', r, R', U, e', size', all'⟩ := h'
  have prefixes : ∀ {L : List Square} {v : Square} {Q' : List Square}, Q' <+: L.map (plus v) →
      ∃ Q, Q <+: L ∧ Q' = Q.map (plus v) := by
    intro L v Q' h
    refine ⟨L.take Q'.length, List.take_prefix _ _, ?_⟩
    rw [List.map_take]
    exact List.prefix_iff_eq_take.mp h
  have whole := all R (List.prefix_refl _)
  obtain ⟨list, T', first, _⟩ := whole.matched
  by_cases same : c.before = d.before
  · -- The same square.
    obtain ⟨rfl, rest⟩ := List.append_inj (e.symm.trans e') (by omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj rest
    have whole' := all' R (List.prefix_refl _)
    obtain rfl := whole.first.unique whole'.first
    refine ⟨copiesAlong P c.s c.t c.line c.width c.copies, plus c.shift q, R.map (plus c.shift), T', ?_, ?_, ?_⟩
    · rw [e, list]
      rfl
    · unfold copiesAlong
      rw [List.length_map]
      exact size'
    · intro Q' hQ'
      obtain ⟨Q, hQ, rfl⟩ := prefixes hQ'
      exact (all Q hQ).next_same (all' Q hQ) beside first
  · -- A later square.
    obtain ⟨Q₀, rfl, rfl⟩ : ∃ Q₀, P' = P ++ q :: Q₀ ∧ R = Q₀ ++ r :: R' := by
      have eq := e.symm.trans e'
      rcases List.append_eq_append_iff.mp eq with ⟨X, one, two⟩ | ⟨X, one, two⟩
      · cases X with
        | nil => rw [List.append_nil] at one; rw [one] at size'; omega
        | cons x X =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj two
          exact ⟨X, one, rfl⟩
      · rw [one, List.length_append] at size
        omega
    have part := all Q₀ (List.prefix_append _ _)
    have whole' := all' R' (List.prefix_refl _)
    obtain ⟨list₀, _⟩ := part.matched
    obtain ⟨T₁, first₁, _, _, _, on⟩ := part.visits
    have away : ∀ z ∈ q :: Q₀, ∀ n, n < T → (run n (start P)).pos ≠ z := by
      intro z hz n hn
      rcases List.mem_cons.mp hz with rfl | hz
      · exact part.first.2 n hn
      · exact part.later z hz n (by omega)
    have late : T < U := by
      refine Nat.lt_of_not_le fun g => ?_
      exact whole.later r (List.mem_append_right _ List.mem_cons_self) U g
        ((until_squares P (q :: Q₀) T away U g).1.symm.trans whole'.first.1)
    obtain ⟨i, rfl⟩ : ∃ i, U = T + i := ⟨U - T, by omega⟩
    have now := ((on i).2.2.2 r).mpr whole'.first
    rw [← plus_turn] at now
    refine ⟨copiesAlong (P ++ q :: Q₀) c.s c.t c.line c.width c.copies, plus c.shift r, R'.map (plus c.shift), T₁ + i, ?_, ?_, ?_⟩
    · rw [e, list, list₀, List.append_assoc]
      exact congrArg _ (by simp [FreeGap.shift])
    · unfold copiesAlong
      rw [List.length_map]
      exact size'
    · intro Q' hQ'
      obtain ⟨Q, hQ, rfl⟩ := prefixes hQ'
      refine part.next_later (all (Q₀ ++ r :: Q) ?_) (all' Q hQ) beside now
      exact (List.prefix_append_right_inj _).mpr (List.cons_prefix_cons.mpr ⟨rfl, hQ⟩)

/-! ## Clean zones after a change without contact -/

theorem FreeGap.Holds.signs {c : FreeGap} {S : List Square} (h : c.Holds S) : c.toBand.Fits := by
  obtain ⟨P, q, R, T, _, _, all⟩ := h
  have whole := all R (List.prefix_refl _)
  exact ⟨whole.signs.1, whole.signs.2, whole.below⟩

theorem FreeGap.Holds.empty {c : FreeGap} {S : List Square} (h : c.Holds S) : EmptyAlong S c.s c.t c.line c.width := by
  obtain ⟨P, q, R, T, rfl, _, all⟩ := h
  exact (all R (List.prefix_refl _)).empty

theorem FreeGap.Holds.inside {c : FreeGap} {S : List Square} (h : c.Holds S) :
    c.low ≤ c.line ∧ c.line + 4 * c.width ≤ c.high := by
  obtain ⟨P, q, R, T, rfl, _, all⟩ := h
  have whole := all R (List.prefix_refl _)
  have := whole.low
  have := whole.high
  omega

/-- A clean zone stays clean. -/
theorem FreeGap.Holds.clean {c : FreeGap} {g : Gap} {S : List Square} (h : c.Holds S) (clean : g.Clean S) (beside : c.Beside g) :
    (c.toGap.after c.copies g).Clean (copiesAlong S c.s c.t c.line c.width c.copies) := by
  have empty := h.empty
  obtain ⟨P, q, R, T, rfl, _, all⟩ := h
  have whole := all R (List.prefix_refl _)
  have inside := clean.inside
  have wide := clean.wide
  obtain ⟨D, moved⟩ := FreeGap.moves whole.signs clean.signs beside inside
  obtain ⟨T', _, _, _, _, on⟩ := whole.visits
  rw [moved.after]
  refine ⟨clean.signs, moved.positive whole.below clean.below, ?_, clean.some, ?_, ?_, ?_, ?_⟩
  · show g.low + D ≤ g.line + D ∧ g.line + D + 4 * (g.width : Int) ≤ g.high + D
    omega
  · show g.low + D + 5 ≤ g.high + D
    omega
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    exact moved.off whole.signs clean.signs whole.below clean.below (Int.le_refl _) (Int.le_refl _) (empty y hy) (clean.free y hy)
  · intro v lo hi
    simp only at lo hi
    have := (moved.takes clean.signs whole.below clean.below whole (v - D) (by omega) (by omega)
      (clean.zone _ (by omega) (by omega))).repeats (clean.zone _ (by omega) (by omega))
    rwa [Int.sub_add_cancel] at this
  · refine last_moved moved.value (n := T) (u := T') (fun e => ?_) clean.last
    rw [(on e).1, plus_turn]
    rfl

theorem Moved.same_shift {c : FreeGap} {g h : Gap} {D E : Int} (one : Moved c g D) (two : Moved c h E) (es : h.s = g.s)
    (et : h.t = g.t) : D = E := by
  have p := one.value (0, 0)
  have q := two.value (0, 0)
  rw [es, et] at q
  omega

/-- The other conditions on two gaps speak of their distance only. -/
theorem apart_again {c : FreeGap} {g h : Gap} {D E : Int} (one : Moved c g D) (two : Moved c h E) (apart : g.Apart h) :
    (c.toGap.after c.copies g).Apart (c.toGap.after c.copies h) := by
  rw [one.after, two.after]
  intro es et
  have := one.same_shift two es et
  have := apart es et
  show g.high + D < h.low + E ∨ h.high + E < g.low + D
  omega

theorem beside_again {c d : FreeGap} {g : Gap} {D E : Int} (one : Moved c d.toGap D) (two : Moved c g E) (beside : d.Beside g) :
    (c.next d).Beside (c.toGap.after c.copies g) := by
  have next : c.next d = { d with line := d.line + D, low := d.low + D, high := d.high + D } := by
    unfold FreeGap.next
    rw [one.after]
  rw [next, two.after]
  refine ⟨fun es et => ?_, beside.2⟩
  have eq := one.same_shift two es et
  have := beside.1 es et
  show if d.up then d.line + D + 4 * (d.width : Int) ≤ g.low + E else g.high + E ≤ d.line + D
  cases up : d.up <;> rw [up] at this <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega

theorem disjoint_of_beside {c : FreeGap} {g : Gap} (beside : c.Beside g) (inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high) :
    c.toBand.Disjoint g.toBand := by
  intro es et
  have := beside.1 es et
  cases up : c.up <;> rw [up] at this <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-! ## The squares that are entered late -/

/-- Step `N` is the last one on which a square of the start is entered for the first time. The start may have squares that are
never visited. -/
def LastAt (S : List Square) (N : Nat) : Prop :=
  (∃ r ∈ S, First (start S) r N) ∧ ∀ y ∈ S, ∀ n, First (start S) y n → n ≤ N

/-- A square outside of the start that is entered for the first time after step `N`. -/
def Late (S : List Square) (N : Nat) (z : Square) : Prop := z ∉ S ∧ ∃ n, N < n ∧ First (start S) z n

theorem first_upto {a : World} {z : Square} {n : Nat} (h : (run n a).pos = z) : ∃ l, l ≤ n ∧ First a z l := by
  obtain ⟨l, hl⟩ := first_exists h
  exact ⟨l, Nat.le_of_not_lt fun g => hl.2 n g h, hl⟩

theorem last_of_complete {S : List Square} {N : Nat} (all : Complete S N) (some : S ≠ []) : LastAt S N := by
  have bound : ∀ y ∈ S, ∀ n, First (start S) y n → n ≤ N := by
    intro y hy n first
    obtain ⟨m, hm, e⟩ := all.1 y hy
    exact Nat.le_trans (Nat.le_of_not_lt fun g => first.2 m g e) hm
  refine ⟨?_, bound⟩
  cases N with
  | zero =>
    cases S with
    | nil => exact absurd rfl some
    | cons y S =>
      obtain ⟨m, hm, e⟩ := all.1 y List.mem_cons_self
      obtain rfl : m = 0 := by omega
      exact ⟨y, List.mem_cons_self, e, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N =>
    obtain ⟨z, hz, not⟩ := all.2 N (Nat.lt_succ_self N)
    obtain ⟨m, hm, e⟩ := all.1 z hz
    refine ⟨z, hz, ?_, fun n hn => not n (by omega)⟩
    have : m = N + 1 := by
      refine Nat.le_antisymm hm (Nat.lt_of_not_le fun g => not m g e)
    exact this ▸ e

theorem complete_last {S : List Square} {M N : Nat} (all : Complete S M) (last : LastAt S N) : M = N := by
  obtain ⟨⟨r, hr, first⟩, bound⟩ := last
  obtain ⟨m, hm, e⟩ := all.1 r hr
  have one : N ≤ m := Nat.le_of_not_lt fun g => first.2 m g e
  refine Nat.le_antisymm (Nat.le_of_not_lt fun g => ?_) (by omega)
  obtain ⟨z, hz, not⟩ := all.2 N g
  obtain ⟨m, _, e⟩ := all.1 z hz
  obtain ⟨l, _, hl⟩ := first_upto e
  exact not l (bound z hz l hl) hl.1

theorem late_of_new {S : List Square} {N : Nat} {z : Square} (last : LastAt S N) (new : New S z) : Late S N z := by
  obtain ⟨⟨r, hr, first⟩, _⟩ := last
  obtain ⟨out, n, firstz, before⟩ := new
  obtain ⟨m, hm, first'⟩ := before r hr
  exact ⟨out, n, by rw [first.unique first']; exact hm, firstz⟩

theorem new_of_late {S : List Square} {N : Nat} {z : Square} (all : Complete S N) (late : Late S N z) : New S z := by
  obtain ⟨out, n, hn, first⟩ := late
  refine ⟨out, n, first, fun y hy => ?_⟩
  obtain ⟨m, hm, e⟩ := all.1 y hy
  obtain ⟨l, hl, firsty⟩ := first_upto e
  exact ⟨l, by omega, firsty⟩

/-- A square on the side of `q` moves with `q`. On the strip it goes to the copy that is next to `q`. -/
theorem side_move {s t w : Int} {k m : Nat} {up : Bool} {z : Square} (side : OnSide up s t (oldLine w k m up) z) :
    Band.Moves ⟨s, t, w, k⟩ m z (move k m up) := by
  unfold OnSide oldLine at side
  unfold Band.Moves Band.In InStrip
  show (along s t z < w ∧ move k m up = 0) ∨ ((w ≤ along s t z ∧ along s t z < w + 4 * k) ∧ ∃ j : Nat, j < m ∧ move k m up = (j : Int) * k) ∨
    (w + 4 * k ≤ along s t z ∧ move k m up = ((m : Int) - 1) * k)
  cases up with
  | true =>
    have e : move k m true = ((m : Int) - 1) * k := rfl
    by_cases high : w + 4 * k ≤ along s t z
    · exact Or.inr (Or.inr ⟨high, e⟩)
    · by_cases zero : m = 0
      · rw [case_yes rfl, case_yes zero, case_yes rfl] at side
        exact absurd side high
      · rw [case_yes rfl, case_no zero, case_yes rfl] at side
        exact Or.inr (Or.inl ⟨⟨side, by omega⟩, m - 1, by omega, by
          rw [e, show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega]⟩)
  | false =>
    have e : move k m false = 0 := rfl
    by_cases low : along s t z < w
    · exact Or.inl ⟨low, e⟩
    · by_cases zero : m = 0
      · rw [case_no Bool.false_ne_true, case_yes zero, case_no Bool.false_ne_true] at side
        exact absurd side low
      · rw [case_no Bool.false_ne_true, case_no zero, case_no Bool.false_ne_true] at side
        exact Or.inr (Or.inl ⟨⟨by omega, side⟩, 0, by omega, by rw [e, Int.natCast_zero, Int.zero_mul]⟩)

/-- After a change without contact the late part of the walk only moves. -/
theorem FreeGap.Holds.late {c : FreeGap} {S : List Square} (h : c.Holds S) {N : Nat} (last : LastAt S N) :
    ∃ N', LastAt (copiesAlong S c.s c.t c.line c.width c.copies) N' ∧
      (run N' (start (copiesAlong S c.s c.t c.line c.width c.copies))).pos = plus c.shift (run N (start S)).pos ∧
        ∀ z', Late (copiesAlong S c.s c.t c.line c.width c.copies) N' z' → ∃ z, Late S N z ∧ z' = plus c.shift z ∧
          c.toBand.Moves c.copies z (move c.width c.copies c.up) := by
  obtain ⟨P, q, R, T, rfl, _, all⟩ := h
  have whole := all R (List.prefix_refl _)
  obtain ⟨list, _⟩ := whole.matched
  obtain ⟨T', _, _, first, _, on⟩ := whole.visits
  have old := ((on 0).2.2.2 q).mp first
  have le : T ≤ N := last.2 q (List.mem_append_right _ List.mem_cons_self) _ old
  obtain ⟨i, rfl⟩ := Nat.le.dest le
  have place : ∀ j, (run (T' + j) (start (copiesAlong (P ++ q :: R) c.s c.t c.line c.width c.copies))).pos =
      plus c.shift (run (T + j) (start (P ++ q :: R))).pos := fun j => by rw [(on j).1, plus_turn]; rfl
  have firsts : ∀ j z, First (start (copiesAlong (P ++ q :: R) c.s c.t c.line c.width c.copies)) (plus c.shift z) (T' + j) ↔
      First (start (P ++ q :: R)) z (T + j) := fun j z => by rw [plus_turn]; exact (on j).2.2.2 z
  -- The squares of the start on the side of `q`.
  have member : ∀ j, plus c.shift (run (T + j) (start (P ++ q :: R))).pos ∈
      copiesAlong (P ++ q :: R) c.s c.t c.line c.width c.copies ↔ (run (T + j) (start (P ++ q :: R))).pos ∈ P ++ q :: R := by
    intro j
    rw [list, List.mem_append, List.mem_append]
    refine or_congr (side_black whole.signs.1 whole.signs.2 whole.free c.copies c.up _ (whole.stays j)) ?_
    rw [List.mem_map]
    exact ⟨fun ⟨z, hz, e⟩ => plus_cancel.mp e ▸ hz, fun hz => ⟨_, hz, rfl⟩⟩
  refine ⟨T' + i, ⟨?_, fun y hy n firsty => ?_⟩, place i, fun z' ⟨out, n, hn, firstz⟩ => ?_⟩
  · obtain ⟨r, hr, firstr⟩ := last.1
    have e := firstr.1
    subst e
    exact ⟨_, (member i).mpr hr, (firsts i _).mpr firstr⟩
  · by_cases early : n ≤ T'
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j, n = T' + j := ⟨n - T', by omega⟩
      have e := firsty.1
      rw [place] at e
      subst e
      have := last.2 _ ((member j).mp hy) _ ((firsts j _).mp firsty)
      omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = T' + j := ⟨n - T', by omega⟩
    have e := firstz.1
    rw [place] at e
    subst e
    refine ⟨_, ⟨fun g => out ((member j).mpr g), T + j, by omega, (firsts j _).mp firstz⟩, rfl, ?_⟩
    exact side_move (whole.stays j)

/-! ## The theorem -/

public section

/-- What a clean zone needs for the new squares: the turns of the highway, one value of the zone on each side of the strip, and a
distance of 9 values on the side of the square that is visited last, at step `N`. -/
structure Gap.Margins (g : Gap) (S : List Square) (N : Nat) : Prop where
  zone : ∀ c, g.low ≤ c → c < g.high → CleanAlong (start S) g.s g.t c
  inside : g.low < g.line ∧ g.line + 4 * g.width < g.high
  margin : (along g.s g.t (run N (start S)).pos < g.low ∧ g.low + 9 ≤ g.line) ∨
    (g.high ≤ along g.s g.t (run N (start S)).pos ∧ g.line + 4 * g.width + 9 ≤ g.high)

/-- The reasons of a start, of the kinds "no contact" and "clean zone". The gaps without contact stand in the order of their squares
`q`. A gap that is changed after a gap without contact and lies along the same axis lies on the side of its square `q`. -/
structure Reasons (S : List Square) (cs : List FreeGap) (gs : List Gap) : Prop where
  free : ∀ c ∈ cs, c.Holds S
  order : cs.Pairwise fun c d => c.before ≤ d.before ∧ c.Beside d.toGap
  beside : ∀ c ∈ cs, ∀ g ∈ gs, c.Beside g
  zones : ∀ g ∈ gs, g.Clean S
  apart : gs.Pairwise Gap.Apart

/-- The strips of the gaps without contact, with the numbers of their copies. -/
@[expose] def strips (cs : List FreeGap) : List (Band × Nat) := cs.map fun c => (c.toBand, c.copies)

/-- All moves without contact together. -/
@[expose] def shifts : List FreeGap → Square
  | [] => (0, 0)
  | c :: cs => plus c.shift (shifts cs)

end

theorem Gap.Margins.again {c : FreeGap} {g : Gap} {S : List Square} (h : c.Holds S) (clean : g.Clean S) (beside : c.Beside g)
    {N N' : Nat} (margins : g.Margins S N)
    (place : (run N' (start (copiesAlong S c.s c.t c.line c.width c.copies))).pos = plus c.shift (run N (start S)).pos) :
    (c.toGap.after c.copies g).Margins (copiesAlong S c.s c.t c.line c.width c.copies) N' := by
  obtain ⟨P, q, R, T, rfl, _, all⟩ := h
  have whole := all R (List.prefix_refl _)
  obtain ⟨D, moved⟩ := FreeGap.moves whole.signs clean.signs beside clean.inside
  have value := moved.value (run N (start (P ++ q :: R))).pos
  have inside := margins.inside
  have margin := margins.margin
  rw [moved.after]
  refine ⟨fun v lo hi => ?_, ?_, ?_⟩
  · simp only at lo hi
    have := (moved.takes clean.signs whole.below clean.below whole (v - D) (by omega) (by omega)
      (clean.zone _ (by omega) (by omega))).clean (margins.zone _ (by omega) (by omega))
    rwa [Int.sub_add_cancel] at this
  · show g.low + D < g.line + D ∧ g.line + D + 4 * (g.width : Int) < g.high + D
    omega
  · rw [place]
    show (along g.s g.t _ < g.low + D ∧ g.low + D + 9 ≤ g.line + D) ∨
      (g.high + D ≤ along g.s g.t _ ∧ g.line + D + 4 * (g.width : Int) + 9 ≤ g.high + D)
    omega

/-- The copies of a moved square. -/
theorem copies_moved {c : FreeGap} (L : List (Band × Nat)) (moved : ∀ b ∈ L, ∃ g : Gap, ∃ D, g.toBand = b.1 ∧ Moved c g D) {z z' : Square}
    (copy : CopyIn (L.map fun b => (c.toBand.after c.copies b.1, b.2)) (plus c.shift z) z') :
    ∃ y, CopyIn L z y ∧ z' = plus c.shift y := by
  induction L generalizing z' with
  | nil => exact ⟨z, rfl, copy⟩
  | cons b L ih =>
    obtain ⟨b, m⟩ := b
    obtain ⟨y', J, copy, move, rfl⟩ := copy
    obtain ⟨y, hy, rfl⟩ := ih (fun b hb => moved b (List.mem_cons_of_mem _ hb)) copy
    obtain ⟨g, D, e, here⟩ := moved _ List.mem_cons_self
    simp only at e
    subst e
    refine ⟨plus y (periods g.s g.t J), ⟨y, J, hy, ?_, rfl⟩, ?_⟩
    · have value := here.value z
      have after := congrArg Gap.toBand here.after
      rw [band_after] at after
      simp only at move
      rw [after] at move
      unfold Band.Moves Band.In InStrip at move ⊢
      simp only at move ⊢
      rw [value] at move
      rcases move with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
      · exact Or.inl ⟨by omega, e⟩
      · exact Or.inr (Or.inl ⟨by omega, e⟩)
      · exact Or.inr (Or.inr ⟨by omega, e⟩)
    · have after := congrArg Gap.toBand here.after
      rw [band_after] at after
      simp only
      rw [after]
      exact plus_assoc _ _ _

theorem Reasons.next {c : FreeGap} {S : List Square} {cs : List FreeGap} {gs : List Gap} (reasons : Reasons S (c :: cs) gs) :
    Reasons (copiesAlong S c.s c.t c.line c.width c.copies) (cs.map c.next) (gs.map (c.toGap.after c.copies)) := by
  have h := reasons.free c List.mem_cons_self
  have fits := h.signs
  have others : ∀ d ∈ cs, d.Holds S := fun d hd => reasons.free d (List.mem_cons_of_mem _ hd)
  obtain ⟨one, rest⟩ := List.pairwise_cons.mp reasons.order
  have mine := reasons.beside c List.mem_cons_self
  have moves : ∀ g : Gap, g.toBand.Fits → c.Beside g → (g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high) → ∃ D, Moved c g D :=
    fun g hg beside inside => FreeGap.moves ⟨fits.1, fits.2.1⟩ ⟨hg.1, hg.2.1⟩ beside inside
  have moves₁ : ∀ d ∈ cs, ∃ D, Moved c d.toGap D := fun d hd =>
    moves d.toGap (others d hd).signs (one d hd).2 (others d hd).inside
  have moves₂ : ∀ g ∈ gs, ∃ D, Moved c g D := fun g hg => by
    have clean := reasons.zones g hg
    exact FreeGap.moves ⟨fits.1, fits.2.1⟩ clean.signs (mine g hg) clean.inside
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    exact h.next (others d hd) (one d hd).1 (one d hd).2
  · rw [List.pairwise_map]
    refine rest.imp_of_mem fun {d e} hd he both => ⟨both.1, ?_⟩
    obtain ⟨D, m₁⟩ := moves₁ d hd
    obtain ⟨E, m₂⟩ := moves₁ e he
    exact beside_again m₁ m₂ both.2
  · intro d' hd' g' hg'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨D, m₁⟩ := moves₁ d hd
    obtain ⟨E, m₂⟩ := moves₂ g hg
    exact beside_again m₁ m₂ (reasons.beside d (List.mem_cons_of_mem _ hd) g hg)
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact h.clean (reasons.zones g hg) (mine g hg)
  · rw [List.pairwise_map]
    refine reasons.apart.imp_of_mem fun {g k} hg hk both => ?_
    obtain ⟨D, m₁⟩ := moves₂ g hg
    obtain ⟨E, m₂⟩ := moves₂ k hk
    exact apart_again m₁ m₂ both

theorem shifts_next (c : FreeGap) (cs : List FreeGap) : shifts (cs.map c.next) = shifts cs := by
  have each : ∀ d : FreeGap, (c.next d).shift = d.shift := by
    intro d
    have same : ∀ g h : Gap, (g.after c.copies h).s = h.s ∧ (g.after c.copies h).t = h.t ∧ (g.after c.copies h).width = h.width := by
      intro g h
      unfold Gap.after
      split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨e, e', e''⟩ := same c.toGap d.toGap
    show periods (c.toGap.after c.copies d.toGap).s (c.toGap.after c.copies d.toGap).t
      (move (c.toGap.after c.copies d.toGap).width d.copies d.up) = _
    rw [e, e', e'']
    rfl
  induction cs with
  | nil => rfl
  | cons d cs ih => rw [List.map_cons, shifts, shifts, each, ih]

/-- The two theorems below at once. -/
theorem reasons_walk (S : List Square) (cs : List FreeGap) (gs : List Gap) (reasons : Reasons S cs gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) :
    (Highway (start (varied S (strips cs ++ L))) ↔ Highway (start S)) ∧
      ∀ N, LastAt S N → (∀ g ∈ gs, g.Margins S N) → ∀ z', New (varied S (strips cs ++ L)) z' →
        ∃ z y, Late S N z ∧ CopyIn L z y ∧ z' = plus (shifts cs) y ∧ CopyIn (strips cs ++ L) z z' := by
  generalize size : cs.length = r
  induction r generalizing S cs gs L with
  | zero =>
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero size
    refine ⟨highway_of_clean S gs reasons.zones reasons.apart L which, fun N last margins z' new => ?_⟩
    have decides := decides_of_clean S gs reasons.zones reasons.apart (fun M all g hg => by
      obtain rfl := complete_last all last
      have m := margins g hg
      exact g.even_last S (reasons.zones g hg).signs m.zone m.inside M m.margin) L which
    obtain ⟨z, new, copy⟩ := (decides.2 z').mp new
    exact ⟨z, z', late_of_new last new, copy, (zero_plus _).symm, copy⟩
  | succ r ih =>
    match cs, size with
    | c :: cs, size =>
      have h := reasons.free c List.mem_cons_self
      have fits := h.signs
      obtain ⟨one, _⟩ := List.pairwise_cons.mp reasons.order
      have mine := reasons.beside c List.mem_cons_self
      -- The strips that are left.
      have rest : ∀ b ∈ strips cs ++ L, ∃ g : Gap, g.toBand = b.1 ∧ g.toBand.Fits ∧ c.Beside g ∧
          (g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high) := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
          have hd' := reasons.free d (List.mem_cons_of_mem _ hd)
          exact ⟨d.toGap, rfl, hd'.signs, (one d hd).2, hd'.inside⟩
        · have : b.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hb
          obtain ⟨g, hg, e⟩ := List.mem_map.mp this
          have clean := reasons.zones g hg
          have := clean.below
          have := clean.inside
          exact ⟨g, e, ⟨clean.signs.1, clean.signs.2, by omega⟩, mine g hg, clean.inside⟩
      have next := ih (copiesAlong S c.s c.t c.line c.width c.copies) (cs.map c.next) (gs.map (c.toGap.after c.copies)) reasons.next
        (L.map fun b => (c.toBand.after c.copies b.1, b.2))
        (by
          rw [List.map_map, List.map_map]
          have one : L.map (Prod.fst ∘ fun b : Band × Nat => (c.toBand.after c.copies b.1, b.2)) =
              (L.map Prod.fst).map (c.toBand.after c.copies) := by
            rw [List.map_map]
            rfl
          rw [one, which, List.map_map]
          exact List.map_congr_left fun g _ => (band_after c.toGap c.copies g).symm)
        (by rw [List.length_map]; exact Nat.succ.inj size)
      have start_ : varied S (strips (c :: cs) ++ L) = varied (copiesAlong S c.s c.t c.line c.width c.copies)
          (strips (cs.map c.next) ++ L.map fun b => (c.toBand.after c.copies b.1, b.2)) := by
        have := varied_cons (b := c.toBand) fits h.empty c.copies (L := strips cs ++ L) (fun b hb => by
          obtain ⟨g, e, hg, beside, inside⟩ := rest b hb
          rw [← e]
          exact ⟨hg, disjoint_of_beside beside inside⟩)
        refine this.trans ?_
        rw [List.map_append]
        congr 2
        unfold strips
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun d _ => Prod.ext (band_after c.toGap c.copies d.toGap).symm rfl
      have shift := shifts_next c cs
      rw [start_]
      refine ⟨next.1.trans ?_, fun N last margins z' new => ?_⟩
      · obtain ⟨P, q, R, T, rfl, _, all⟩ := h
        exact (no_contact (all R (List.prefix_refl _)).toOneSide).2.1
      · obtain ⟨N', last', place, late⟩ := h.late last
        obtain ⟨z₁, y₁, hz₁, copy, e, whole⟩ := next.2 N' last' (fun g' hg' => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
          exact (margins g hg).again h (reasons.zones g hg) (mine g hg) place) z' new
        obtain ⟨z, hz, rfl, move⟩ := late z₁ hz₁
        have moves : ∀ b ∈ strips cs ++ L, ∃ g : Gap, ∃ D, g.toBand = b.1 ∧ Moved c g D := by
          intro b hb
          obtain ⟨g, e, hg, beside, inside⟩ := rest b hb
          obtain ⟨D, moved⟩ := FreeGap.moves ⟨fits.1, fits.2.1⟩ ⟨hg.1, hg.2.1⟩ beside inside
          exact ⟨g, D, e, moved⟩
        obtain ⟨y, hy, rfl⟩ := copies_moved L (fun b hb => moves b (List.mem_append_right _ hb)) copy
        have strips_ : strips (cs.map c.next) ++ L.map (fun b => (c.toBand.after c.copies b.1, b.2)) =
            (strips cs ++ L).map fun b => (c.toBand.after c.copies b.1, b.2) := by
          rw [List.map_append]
          congr 1
          unfold strips
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun d _ => Prod.ext (band_after c.toGap c.copies d.toGap) rfl
        rw [strips_] at whole
        obtain ⟨x, hx, e'⟩ := copies_moved (strips cs ++ L) moves whole
        refine ⟨z, y, hz, hy, ?_, x, _, hx, move, ?_⟩
        · rw [e, shift, ← plus_assoc, plus_turn (shifts cs)]
          rfl
        · rw [e', plus_turn]
          rfl

public section

/-- **Gaps without contact and clean zones together: the end of the walk** (`prop:settled`, part 1, without lists). Each strip gets
the number of copies that its reason names, the strips of the clean zones any numbers. All strips are read off from `S`. The ant ends on
the highway exactly if it does so from `S`. -/
theorem highway_of_reasons (S : List Square) (cs : List FreeGap) (gs : List Gap) (reasons : Reasons S cs gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Highway (start (varied S (strips cs ++ L))) ↔ Highway (start S) :=
  (reasons_walk S cs gs reasons L which).1

/-- **Gaps without contact and clean zones together: the new squares** (`prop:settled`, part 2, without lists). Let the walk of `S`
visit all squares of `S`, the last one at step `N`. Every new square of the changed start is a copy of a new square of `S`: in a clean
zone it has one copy in each copy of the strip, and the changes without contact move it with their squares `q`. If it lies on a
strip that is repeated without contact, it goes to the copy next to `q`; so it is a copy in the sense of all strips. -/
theorem new_of_reasons (S : List Square) (cs : List FreeGap) (gs : List Gap) (reasons : Reasons S cs gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) (N : Nat) (all : Complete S N) (margins : ∀ g ∈ gs, g.Margins S N) (some : S ≠ [])
    (z' : Square) (new : New (varied S (strips cs ++ L)) z') :
    ∃ z y, New S z ∧ CopyIn L z y ∧ z' = plus (shifts cs) y ∧ CopyIn (strips cs ++ L) z z' := by
  obtain ⟨z, y, late, copy, e, whole⟩ :=
    (reasons_walk S cs gs reasons L which).2 N (last_of_complete all some) margins z' new
  exact ⟨z, y, new_of_late all late, copy, e, whole⟩

/-- **The next squares.** A new square of a changed start gives the start `S` with a new square `z` of `S`, changed by a list in
which the strips that contain `z` are split. -/
theorem children_of_reasons (S : List Square) (cs : List FreeGap) (gs : List Gap) (reasons : Reasons S cs gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) (N : Nat) (all : Complete S N) (margins : ∀ g ∈ gs, g.Margins S N) (some : S ≠ [])
    (z' : Square) (new : New (varied S (strips cs ++ L)) z') : ∃ z L', New S z ∧ SplitAt z (strips cs ++ L) L' ∧
      varied S (strips cs ++ L) ++ [z'] = varied (S ++ [z]) L' := by
  obtain ⟨z, _, new, _, _, copy⟩ := new_of_reasons S cs gs reasons L which N all margins some z' new
  obtain ⟨L', split, e⟩ := split_child S z z' (strips cs ++ L) (fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact (reasons.free c hc).empty
    · have : b.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hb
      obtain ⟨g, hg, e⟩ := List.mem_map.mp this
      have := (reasons.zones g hg).lists.empty
      rw [← e]
      exact this) copy
  exact ⟨z, L', new, split, e⟩

end

end AntSurgery
