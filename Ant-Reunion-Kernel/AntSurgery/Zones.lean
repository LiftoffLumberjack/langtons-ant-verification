module

public import AntSurgery.Many
public import AntSurgery.Trail
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import all AntSurgery.Contact
import AntSurgery.Walk
import AntSurgery.Period

/-!
# Clean zones on both axes

The lemmas `lem:ends`, `lem:cleanorder` and `lem:persist` of the article, for both axes and both directions. A value is
clean if the ant is on it only in the middle of 209 steps of the highway along this axis. Two lines of a clean zone have
equal lists; if the lines keep a distance of 9 values from one end of the zone, they have been crossed equally often
whenever the ant is beyond this end; and a change in a clean zone of one axis does not destroy the clean values of the
other axis. So clean zones can be used in `many` like strips with equal lists. Only the statement on the order uses the
turns of the highway. For the other two it is enough that the steps repeat after 104 steps with a diagonal shift.

The matching of the crossings of two lines, one period at a time, follows the proof of the Codex agent in the files `Clock`
and `CleanZone`.
-/

namespace AntSurgery

open Walk CutProof Sides Trail

public section

/-- The value `c` of the axis with the signs `s, t` is clean: whenever the ant stands on it, say after `n` steps, the
steps `n - 104, …, n + 104` have the directions of 209 steps of the highway that runs along this axis. -/
@[expose] def CleanAlong (a : World) (s t c : Int) : Prop :=
  ∀ n, along s t (run n a).pos = c → 104 ≤ n ∧ ∃ (h : Fin 4) (p : Nat),
    (drift h = (2 * s, 2 * t) ∨ drift h = (-(2 * s), -(2 * t))) ∧
      ∀ e, e < 209 → (run (n - 104 + e + 1) a).dir = (trail h (p + e + 1)).2

/-- The same without the turns of the highway: whenever the ant stands on the value `c`, say after `n` steps, the steps
`n - 104, …, n` are made again 104 steps later, moved by `±(2s, 2t)`. -/
@[expose] def RepeatsAlong (a : World) (s t c : Int) : Prop :=
  ∀ n, along s t (run n a).pos = c → 104 ≤ n ∧ ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧
    ∀ i, n ≤ i + 104 → i ≤ n + 1 → (run (i + 104) a).pos = plus (run i a).pos (2 * s * σ, 2 * t * σ)

end

/-! ## One period earlier and later -/

/-- What is used of the 209 steps around step `n`: 104 steps later the ant makes the same step, moved by `σ (2s, 2t)`. -/
structure Inner (a : World) (s t σ : Int) (n : Nat) : Prop where
  sign : σ = 1 ∨ σ = -1
  late : 104 ≤ n
  same : ∀ i, n ≤ i + 104 → i ≤ n + 1 → (run (i + 104) a).pos = plus (run i a).pos (2 * s * σ, 2 * t * σ)
  head : ∀ i, n ≤ i + 104 → i ≤ n → (run (i + 104 + 1) a).dir = (run (i + 1) a).dir

theorem inner_of_repeats {a : World} {s t c : Int} (clean : RepeatsAlong a s t c) {n : Nat}
    (on : along s t (run n a).pos = c) : ∃ σ, Inner a s t σ n := by
  obtain ⟨late, σ, sign, same⟩ := clean n on
  refine ⟨σ, sign, late, same, fun i lo hi => ?_⟩
  have one := same i lo (by omega)
  have two := same (i + 1) (by omega) (by omega)
  rw [Nat.add_right_comm, pos_succ, pos_succ a i, one] at two
  refine unit_inj _ _ (Prod.ext ?_ ?_)
  · have := congrArg Prod.fst two
    unfold plus at this
    simp only at this
    omega
  · have := congrArg Prod.snd two
    unfold plus at this
    simp only at this
    omega

/-- With the turns of the highway the ant does not fall back by more than 9 values. -/
theorem falls_of_clean {a : World} {s t c : Int} (clean : CleanAlong a s t c) {n : Nat}
    (on : along s t (run n a).pos = c) : ∃ σ, Inner a s t σ n ∧ ∀ i j, n ≤ i + 104 → i ≤ j → j ≤ n + 105 →
      σ * along s t (run i a).pos ≤ σ * along s t (run j a).pos + 9 := by
  obtain ⟨late, h, p, axis, dirs⟩ := clean n on
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 104 := ⟨n - 104, by omega⟩
  rw [Nat.add_sub_cancel] at dirs
  have place : ∀ e, e ≤ 209 → (run (m + e) a).pos.1 + (trail h p).1.1 = (run m a).pos.1 + (trail h (p + e)).1.1 ∧
      (run (m + e) a).pos.2 + (trail h p).1.2 = (run m a).pos.2 + (trail h (p + e)).1.2 := by
    intro e
    induction e with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ e ih =>
      intro he
      obtain ⟨x, y⟩ := ih (by omega)
      have move : (trail h (p + e + 1)).1 = plus (trail h (p + e)).1 (unit (trail h (p + e + 1)).2) := rfl
      rw [← Nat.add_assoc, ← Nat.add_assoc, pos_succ, dirs e (by omega), move]
      unfold plus
      simp only
      omega
  obtain ⟨σ, sign, axis⟩ : ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ drift h = (2 * s * σ, 2 * t * σ) := by
    rcases axis with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, Int.mul_one, Int.mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e]; exact Prod.ext (by simp only; omega) (by simp only; omega)⟩
  refine ⟨σ, ⟨sign, by omega, fun i lo hi => ?_, fun i lo hi => ?_⟩, fun i j lo le hi => ?_⟩
  · obtain ⟨e, rfl⟩ := Nat.le.dest (show m ≤ i by omega)
    have one := place e (by omega)
    have two := place (e + 104) (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc, trail_add, axis] at two
    unfold plus at two ⊢
    simp only at two
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · obtain ⟨e, rfl⟩ := Nat.le.dest (show m ≤ i by omega)
    have one := dirs e (by omega)
    have two := dirs (e + 104) (by omega)
    rw [show p + (e + 104) + 1 = p + e + 1 + 104 by omega, trail_add] at two
    rw [Nat.add_assoc m e 104, two, one]
  · obtain ⟨e, rfl⟩ := Nat.le.dest (show m ≤ i by omega)
    obtain ⟨f, rfl⟩ := Nat.le.dest (show m ≤ j by omega)
    have one := place e (by omega)
    have two := place f (by omega)
    have fall := Trail.falls h (p + f) (p + e) (by omega)
    unfold level at fall
    rw [axis] at fall
    unfold along
    rcases sign with rfl | rfl
    · simp only [Int.mul_one] at fall
      have x₁ : s * (run (m + e) a).pos.1 = s * (run m a).pos.1 + s * (trail h (p + e)).1.1 - s * (trail h p).1.1 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← one.1, Int.add_sub_cancel]
      have y₁ : t * (run (m + e) a).pos.2 = t * (run m a).pos.2 + t * (trail h (p + e)).1.2 - t * (trail h p).1.2 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← one.2, Int.add_sub_cancel]
      have x₂ : s * (run (m + f) a).pos.1 = s * (run m a).pos.1 + s * (trail h (p + f)).1.1 - s * (trail h p).1.1 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← two.1, Int.add_sub_cancel]
      have y₂ : t * (run (m + f) a).pos.2 = t * (run m a).pos.2 + t * (trail h (p + f)).1.2 - t * (trail h p).1.2 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← two.2, Int.add_sub_cancel]
      simp only [Int.mul_assoc] at fall
      omega
    · have x₁ : s * (run (m + e) a).pos.1 = s * (run m a).pos.1 + s * (trail h (p + e)).1.1 - s * (trail h p).1.1 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← one.1, Int.add_sub_cancel]
      have y₁ : t * (run (m + e) a).pos.2 = t * (run m a).pos.2 + t * (trail h (p + e)).1.2 - t * (trail h p).1.2 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← one.2, Int.add_sub_cancel]
      have x₂ : s * (run (m + f) a).pos.1 = s * (run m a).pos.1 + s * (trail h (p + f)).1.1 - s * (trail h p).1.1 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← two.1, Int.add_sub_cancel]
      have y₂ : t * (run (m + f) a).pos.2 = t * (run m a).pos.2 + t * (trail h (p + f)).1.2 - t * (trail h p).1.2 := by
        rw [← Int.mul_add, ← Int.mul_sub, ← two.2, Int.add_sub_cancel]
      simp only [Int.mul_neg, Int.mul_one, Int.neg_mul, Int.mul_assoc] at fall
      omega

public theorem repeats_of_clean {a : World} {s t c : Int} (clean : CleanAlong a s t c) : RepeatsAlong a s t c := by
  intro n on
  obtain ⟨σ, inner, _⟩ := falls_of_clean clean on
  exact ⟨inner.late, σ, inner.sign, inner.same⟩

section one_axis

variable {a : World} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)

include hs in
theorem Inner.common {σ σ' : Int} {n n' : Nat} (one : Inner a s t σ n) (two : Inner a s t σ' n') (le : n ≤ n' + 105)
    (ge : n' ≤ n + 105) : σ = σ' := by
  have late := one.late
  have late' := two.late
  by_cases h : n ≤ n'
  · obtain ⟨i, rfl⟩ : ∃ i, n' = i + 104 := ⟨n' - 104, by omega⟩
    have e := congrArg Prod.fst ((one.same i (by omega) (by omega)).symm.trans (two.same i (by omega) (by omega)))
    unfold plus at e
    simp only at e
    rcases hs with rfl | rfl <;> omega
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 104 := ⟨n - 104, by omega⟩
    have e := congrArg Prod.fst ((one.same i (by omega) (by omega)).symm.trans (two.same i (by omega) (by omega)))
    unfold plus at e
    simp only at e
    rcases hs with rfl | rfl <;> omega

/-- The two ends of a crossing. -/
theorem ends_of {w : Int} {n : Nat} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (cross : CrossesAlong a s t w n) :
    (along s t (run n a).pos = w - 1 ∧ along s t (run (n + 1) a).pos = w) ∨
      (along s t (run n a).pos = w ∧ along s t (run (n + 1) a).pos = w - 1) := by
  have := step_near a n hs ht
  unfold CrossesAlong at cross
  omega

include hs ht in
/-- One period later the ant crosses the line that lies one period further, with the same entry. -/
theorem Inner.moved {σ : Int} {n i : Nat} (inner : Inner a s t σ n) (lo : n ≤ i + 104) (hi : i ≤ n) (v : Int) :
    (CrossesAlong a s t (v + 4 * σ) (i + 104) ↔ CrossesAlong a s t v i) ∧
      ((run (i + 104 + 1) a).dir, along s (-t) (run (i + 104) a).pos) =
        ((run (i + 1) a).dir, along s (-t) (run i a).pos) := by
  have one := inner.same i lo (by omega)
  have two := inner.same (i + 1) (by omega) (by omega)
  rw [Nat.add_right_comm] at two
  have move : along s t (2 * s * σ, 2 * t * σ) = 4 * σ := along_jump hs ht σ
  have still : along s (-t) (2 * s * σ, 2 * t * σ) = 0 := by
    unfold along
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp only <;> omega
  constructor
  · unfold CrossesAlong
    rw [one, two, along_plus, along_plus, move]
    omega
  · rw [inner.head i lo hi, one, along_plus, still, Int.add_zero]

/-- One of the two moments of a step lies in the middle of 209 steps of the highway. -/
def Near (a : World) (s t σ : Int) (i : Nat) : Prop := ∃ n, (n = i ∨ n = i + 1) ∧ Inner a s t σ n

/-- The crossing `i` of the line `w` and the crossing `j` of the line `w + 4` belong to each other. -/
def Linked (a : World) (s t w : Int) (i j : Nat) : Prop :=
  CrossesAlong a s t w i ∧ CrossesAlong a s t (w + 4) j ∧
    ((run (i + 1) a).dir, along s (-t) (run i a).pos) = ((run (j + 1) a).dir, along s (-t) (run j a).pos) ∧
      ((Near a s t 1 i ∧ Near a s t 1 j ∧ j = i + 104) ∨ (Near a s t (-1) i ∧ Near a s t (-1) j ∧ i = j + 104))

variable {lo hi : Int} (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c)

include hs ht zone

theorem near_of {w : Int} {i : Nat} (cross : CrossesAlong a s t w i) (c : Int) (which : c = w ∨ c = w - 1)
    (low : lo ≤ c) (high : c ≤ hi) {σ : Int} {n : Nat} (inner : Inner a s t σ n) (le : n ≤ i + 105)
    (ge : i + 1 ≤ n + 105) : Near a s t σ i := by
  obtain ⟨m, hm, on⟩ : ∃ m, (m = i ∨ m = i + 1) ∧ along s t (run m a).pos = c := by
    rcases ends_of hs ht cross with e | e <;> rcases which with rfl | rfl
    · exact ⟨i + 1, Or.inr rfl, e.2⟩
    · exact ⟨i, Or.inl rfl, e.1⟩
    · exact ⟨i, Or.inl rfl, e.1⟩
    · exact ⟨i + 1, Or.inr rfl, e.2⟩
  obtain ⟨σ', inner'⟩ := inner_of_repeats (zone c low high) on
  have := inner.common hs inner' (by omega) (by omega)
  subst this
  exact ⟨m, hm, inner'⟩

theorem forward {w : Int} (low : lo ≤ w) (high : w + 4 ≤ hi + 1) (wide : lo + 4 ≤ hi) {i : Nat}
    (cross : CrossesAlong a s t w i) : ∃ j, Linked a s t w i j := by
  obtain ⟨n, hn, on⟩ : ∃ n, (n = i ∨ n = i + 1) ∧ along s t (run n a).pos = w := by
    rcases ends_of hs ht cross with e | e
    · exact ⟨i + 1, Or.inr rfl, e.2⟩
    · exact ⟨i, Or.inl rfl, e.1⟩
  obtain ⟨σ, inner⟩ := inner_of_repeats (zone w low (by omega)) on
  rcases inner.sign with rfl | rfl
  · obtain ⟨there, entry⟩ := inner.moved hs ht (i := i) (by omega) (by omega) w
    have there := there.mpr cross
    exact ⟨i + 104, cross, there, entry.symm, Or.inl ⟨⟨n, hn, inner⟩,
      near_of hs ht zone there (w + 3) (by omega) (by omega) (by omega) inner (by omega) (by omega), rfl⟩⟩
  · obtain ⟨q, lo', hi', at_⟩ : ∃ q, i ≤ q + 104 ∧ q ≤ i ∧ Inner a s t (-1) q := by
      rcases hn with rfl | rfl
      · exact ⟨n, by omega, Nat.le_refl n, inner⟩
      by_cases below : lo ≤ w - 1
      · have on' : along s t (run i a).pos = w - 1 := by
          rcases ends_of hs ht cross with e | e
          · exact e.1
          · omega
        obtain ⟨σ', inner'⟩ := inner_of_repeats (zone _ below (by omega)) on'
        have := inner.common hs inner' (by omega) (by omega)
        subst this
        exact ⟨i, by omega, Nat.le_refl i, inner'⟩
      · have late := inner.late
        obtain ⟨q, rfl⟩ : ∃ q, i = q + 103 := ⟨i - 103, by omega⟩
        have back := inner.same q (by omega) (by omega)
        have on' : along s t (run q a).pos = w + 4 := by
          have value : along s t (2 * s * (-1), 2 * t * (-1)) = 4 * (-1) := along_jump hs ht (-1)
          rw [show q + 103 + 1 = q + 104 by omega, back, along_plus, value] at on
          omega
        obtain ⟨σ', inner'⟩ := inner_of_repeats (zone _ (by omega) (by omega)) on'
        have := inner.common hs inner' (by omega) (by omega)
        subst this
        exact ⟨q, by omega, by omega, inner'⟩
    have late := at_.late
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 104 := ⟨i - 104, by omega⟩
    obtain ⟨there, entry⟩ := at_.moved hs ht (i := j) (by omega) (by omega) (w + 4)
    rw [show w + 4 + 4 * (-1 : Int) = w by omega] at there
    have there := there.mp cross
    exact ⟨j, cross, there, entry, Or.inr ⟨⟨n, hn, inner⟩,
      near_of hs ht zone there (w + 3) (by omega) (by omega) (by omega) at_ (by omega) (by omega), rfl⟩⟩

theorem backward {w : Int} (low : lo ≤ w) (high : w + 4 ≤ hi + 1) (wide : lo + 4 ≤ hi) {j : Nat}
    (cross : CrossesAlong a s t (w + 4) j) : ∃ i, Linked a s t w i j := by
  obtain ⟨n, hn, on⟩ : ∃ n, (n = j ∨ n = j + 1) ∧ along s t (run n a).pos = w + 3 := by
    rcases ends_of hs ht cross with e | e
    · exact ⟨j, Or.inl rfl, by omega⟩
    · exact ⟨j + 1, Or.inr rfl, by omega⟩
  obtain ⟨σ, inner⟩ := inner_of_repeats (zone (w + 3) (by omega) (by omega)) on
  rcases inner.sign with rfl | rfl
  · obtain ⟨q, lo', hi', at_⟩ : ∃ q, j ≤ q + 104 ∧ q ≤ j ∧ Inner a s t 1 q := by
      rcases hn with rfl | rfl
      · exact ⟨n, by omega, Nat.le_refl n, inner⟩
      by_cases above : w + 4 ≤ hi
      · have on' : along s t (run j a).pos = w + 4 := by
          rcases ends_of hs ht cross with e | e
          · omega
          · exact e.1
        obtain ⟨σ', inner'⟩ := inner_of_repeats (zone _ (by omega) above) on'
        have := inner.common hs inner' (by omega) (by omega)
        subst this
        exact ⟨j, by omega, Nat.le_refl j, inner'⟩
      · have late := inner.late
        obtain ⟨q, rfl⟩ : ∃ q, j = q + 103 := ⟨j - 103, by omega⟩
        have back := inner.same q (by omega) (by omega)
        have on' : along s t (run q a).pos = w - 1 := by
          have value : along s t (2 * s * 1, 2 * t * 1) = 4 * 1 := along_jump hs ht 1
          rw [show q + 103 + 1 = q + 104 by omega, back, along_plus, value] at on
          omega
        obtain ⟨σ', inner'⟩ := inner_of_repeats (zone _ (by omega) (by omega)) on'
        have := inner.common hs inner' (by omega) (by omega)
        subst this
        exact ⟨q, by omega, by omega, inner'⟩
    have late := at_.late
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 104 := ⟨j - 104, by omega⟩
    obtain ⟨there, entry⟩ := at_.moved hs ht (i := i) (by omega) (by omega) w
    have there := there.mp cross
    exact ⟨i, there, cross, entry.symm, Or.inl ⟨near_of hs ht zone there w (by omega) (by omega) (by omega) at_ (by omega) (by omega),
      ⟨n, hn, inner⟩, rfl⟩⟩
  · obtain ⟨there, entry⟩ := inner.moved hs ht (i := j) (by omega) (by omega) (w + 4)
    rw [show w + 4 + 4 * (-1 : Int) = w by omega] at there
    have there := there.mpr cross
    exact ⟨j + 104, there, cross, entry, Or.inr ⟨near_of hs ht zone there w (by omega) (by omega) (by omega) inner (by omega) (by omega),
      ⟨n, hn, inner⟩, rfl⟩⟩

omit ht zone in
theorem in_order {w : Int} {i j x y : Nat} (one : Linked a s t w i j) (two : Linked a s t w x y) : i < x ↔ j < y := by
  have far : ∀ {i x : Nat}, Near a s t 1 i → Near a s t (-1) x → i + 104 < x ∨ x + 104 < i := by
    rintro i x ⟨n, hn, p⟩ ⟨m, hm, q⟩
    refine Classical.byContradiction fun h => ?_
    exact absurd (p.common hs q (by omega) (by omega)) (by decide)
  rcases one.2.2.2 with ⟨a₁, a₂, e⟩ | ⟨a₁, a₂, e⟩ <;> rcases two.2.2.2 with ⟨b₁, b₂, f⟩ | ⟨b₁, b₂, f⟩
  · omega
  · have := far a₁ b₁
    have := far a₂ b₂
    omega
  · have := far b₁ a₁
    have := far b₂ a₂
    omega
  · omega

/-- If the pairs of crossings are cut at the same place by `n` and `m`, the lists up to `n` and `m` are equal. -/
theorem same_until {w : Int} (low : lo ≤ w) (high : w + 4 ≤ hi + 1) (wide : lo + 4 ≤ hi) {n m : Nat}
    (cut : ∀ i j, Linked a s t w i j → (i < n ↔ j < m)) :
    crossingsAlong a s t w n = crossingsAlong a s t (w + 4) m := by
  induction n generalizing m with
  | zero =>
    have := list_quiet (a := a) (s := s) (t := t) (v := w + 4) (n := 0) m fun j _ hj cross => by
      obtain ⟨i, link⟩ := backward hs ht zone low high wide cross
      have := (cut i j link).mpr (by omega)
      omega
    rw [Nat.zero_add] at this
    rw [this]
    rfl
  | succ n ih =>
    by_cases on : CrossesAlong a s t w n
    · obtain ⟨j, link⟩ := forward hs ht zone low high wide on
      have hj := (cut n j link).mp (Nat.lt_succ_self n)
      obtain ⟨d, rfl⟩ := Nat.le.dest (show j + 1 ≤ m by omega)
      rw [list_quiet d fun y low' high' cross => by
        obtain ⟨x, link'⟩ := backward hs ht zone low high wide cross
        have := (cut x y link').mpr high'
        have := (in_order hs link link').mpr (by omega)
        omega]
      rw [list_succ, list_succ, case_yes on, case_yes link.2.1, ih fun x y link' => in_order hs link' link]
      exact congrArg (fun e => crossingsAlong a s t (w + 4) j ++ [e]) link.2.2.1
    · rw [list_succ, case_no on, List.append_nil]
      refine ih fun i j link => ?_
      have : i ≠ n := fun e => on (e ▸ link.1)
      have := cut i j link
      omega

/-- The lists of two lines of the zone up to the moment `n`, if no pair of crossings lies on both sides of it. -/
theorem same_chain {w : Int} (k : Nat) (low : lo ≤ w) (high : w + 4 * k ≤ hi + 1) (wide : lo + 4 ≤ hi) {n : Nat}
    (cut : ∀ v, w ≤ v → v + 4 ≤ w + 4 * k → ∀ i j, Linked a s t v i j → (i < n ↔ j < n)) :
    crossingsAlong a s t w n = crossingsAlong a s t (w + 4 * k) n := by
  induction k with
  | zero => rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
  | succ k ih =>
    rw [ih (by omega) fun v lo' hi' => cut v lo' (by omega),
      same_until hs ht zone (w := w + 4 * k) (by omega) (by omega) wide (cut _ (by omega) (by omega))]
    congr 1
    omega

omit zone in
/-- The proof of the two statements on the order: no pair of crossings has a step beyond the end of the zone in between. -/
theorem same_beyond (clean : ∀ c, lo ≤ c → c ≤ hi → CleanAlong a s t c) (w : Int) (k : Nat) (low : lo < w) (high : w + 4 * k ≤ hi) (n : Nat)
    (away : (along s t (run n a).pos < lo ∧ lo + 9 ≤ w) ∨ (hi < along s t (run n a).pos ∧ w + 4 * k ≤ hi - 8)) :
    crossingsAlong a s t w n = crossingsAlong a s t (w + 4 * k) n := by
  by_cases zero : k = 0
  · subst zero
    rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
  refine same_chain hs ht (fun c h h' => repeats_of_clean (clean c h h')) k (by omega) (by omega) (by omega)
    fun v lo' hi' i j link => ?_
  obtain ⟨cross, cross', _, kind⟩ := link
  have one := ends_of hs ht cross
  have two := ends_of hs ht cross'
  -- A moment at which the ant is on the value `v`, and one at which it is on the value `v + 3`.
  obtain ⟨e, he, on⟩ : ∃ e, (e = i ∨ e = i + 1) ∧ along s t (run e a).pos = v := by
    rcases one with g | g
    · exact ⟨i + 1, Or.inr rfl, g.2⟩
    · exact ⟨i, Or.inl rfl, g.1⟩
  obtain ⟨f, hf, on'⟩ : ∃ f, (f = j ∨ f = j + 1) ∧ along s t (run f a).pos = v + 3 := by
    rcases two with g | g
    · exact ⟨j, Or.inl rfl, by omega⟩
    · exact ⟨j + 1, Or.inr rfl, by omega⟩
  obtain ⟨σ, p, falls⟩ := falls_of_clean (clean v (by omega) (by omega)) on
  obtain ⟨σ', p', falls'⟩ := falls_of_clean (clean (v + 3) (by omega) (by omega)) on'
  refine Classical.byContradiction fun split => ?_
  rcases kind with ⟨⟨q, hq, near⟩, _, rfl⟩ | ⟨⟨q, hq, near⟩, _, rfl⟩
  · have := p.common hs near (by omega) (by omega)
    subst this
    rcases away with away | away
    · have := falls e n (by omega) (by omega) (by omega)
      omega
    · have := falls n f (by omega) (by omega) (by omega)
      omega
  · have := p.common hs near (by omega) (by omega)
    subst this
    have := p'.common hs near (by omega) (by omega)
    subst this
    rcases away with away | away
    · have := falls n e (by omega) (by omega) (by omega)
      omega
    · have := falls' f n (by omega) (by omega) (by omega)
      omega

omit zone in
/-- If the ant crosses one line of the zone for the last time, so it does with the other one. -/
theorem same_finite (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (wide : lo + 4 ≤ hi) (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong a s t w n) :
    SameListAlong a s t w (w + 4 * k) := by
  induction k with
  | zero =>
    obtain ⟨N, last⟩ := last
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.le.dest hn
    have quiet := list_quiet (a := a) (s := s) (t := t) (v := w) (n := N) d fun i hi _ => last i hi
    rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
    exact ⟨quiet, quiet, rfl⟩
  | succ k ih =>
    obtain ⟨N, same⟩ := ih (by omega)
    -- No line `w + 4k` after `N`, so no line `w + 4k + 4` after `N + 104`.
    have none : ∀ n, N ≤ n → ¬CrossesAlong a s t (w + 4 * k) n := by
      intro n hn cross
      have one := (same (n + 1) (by omega)).2.1
      rw [list_succ, case_yes cross, (same n hn).2.1] at one
      have := congrArg List.length one
      rw [List.length_append, List.length_singleton] at this
      omega
    have equal : ∀ n, N + 104 ≤ n → crossingsAlong a s t (w + 4 * k) n = crossingsAlong a s t (w + 4 * k + 4) n := by
      intro n hn
      refine same_until hs ht zone (by omega) (by omega) wide fun i j link => ?_
      have := none i
      have hi : i < N := Nat.lt_of_not_le fun h => this h link.1
      rcases link.2.2.2 with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> omega
    refine ⟨N + 104, fun n hn => ?_⟩
    have here := same n (by omega)
    have there := same (N + 104) (by omega)
    have e := equal n hn
    have f := equal (N + 104) (Nat.le_refl _)
    rw [show w + 4 * ((k + 1 : Nat) : Int) = w + 4 * k + 4 by omega, ← e, ← f, here.1, here.2.1, there.1, there.2.1]
    exact ⟨rfl, rfl, here.2.2⟩

end one_axis

/-! ## The statements for one axis -/

public section

/-- Clean values from turns: if around every step `n` on the value `c` the 209 steps `n - 104, …, n + 104` have the turns of
the highway, and in the first 104 of them the ant moves by `±(2s, 2t)`, the value is clean in the sense of `CleanAlong`. -/
theorem clean_of_turns (a : World) (s t c : Int) (turns : ∀ n, along s t (run n a).pos = c → 104 ≤ n ∧
    ((run n a).pos = plus (run (n - 104) a).pos (2 * s, 2 * t) ∨
      (run n a).pos = plus (run (n - 104) a).pos (-(2 * s), -(2 * t))) ∧
        ∃ p, ∀ e, e < 209 → reads a (n - 104 + e) = colour (p + e)) : CleanAlong a s t c := by
  intro n on
  obtain ⟨late, move, p, turns⟩ := turns n on
  obtain ⟨h, head⟩ := trail_dir p (run (n - 104) a).dir
  have way := follow a (n - 104) p 209 h head turns
  refine ⟨late, h, p, ?_, fun e he => (way (e + 1) (by omega)).2.2⟩
  have there := way 104 (by omega)
  rw [show n - 104 + 104 = n by omega, trail_add] at there
  unfold plus at move there
  simp only at there
  rcases move with e | e
  · refine Or.inl (Prod.ext ?_ ?_)
    · have := congrArg Prod.fst e
      simp only at this ⊢
      omega
    · have := congrArg Prod.snd e
      simp only at this ⊢
      omega
  · refine Or.inr (Prod.ext ?_ ?_)
    · have := congrArg Prod.fst e
      simp only at this ⊢
      omega
    · have := congrArg Prod.snd e
      simp only at this ⊢
      omega

/-- **Equal lists in a clean zone** (`lem:clean`, `lem:ends`), for lines that the ant crosses finitely often. The two lines
may be the ones at the ends of the zone. The turns of the highway are not needed. -/
theorem same_of_repeats (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong a s t w n) :
    SameListAlong a s t w (w + 4 * k) :=
  same_finite hs ht zone w k low high wide last

/-- **The order in a clean zone** (`lem:cleanorder`, part 1). Let `lo, …, hi` be clean and `lo < w`, `w + 4k ≤ hi`. If the line
`w` has the distance 9 from the lower end, the two lines have been crossed equally often whenever the ant stands below
the zone. If the line `w + 4k` keeps the same distance from the upper end, this holds above the zone. Nothing is asked
about the other end, and the walk may cross the lines for ever. -/
theorem even_of_clean (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → CleanAlong a s t c) (w : Int) (k : Nat) (low : lo < w) (high : w + 4 * k ≤ hi)
    (n : Nat) (away : (along s t (run n a).pos < lo ∧ lo + 9 ≤ w) ∨
      (hi < along s t (run n a).pos ∧ w + 4 * k ≤ hi - 8)) : EvenAt a s t w k n :=
  congrArg List.length (same_beyond hs ht zone w k low high n away)

/-- **The order in a clean zone** (`lem:cleanorder`, part 2), in the form in which `lists_across` uses it. One of the two
distances is enough. A line `v` of the other axis that no step on the values `lo, …, hi` crosses meets the condition
`Ordered`, so its crossings keep their order when the strip is taken out or repeated. -/
theorem ordered_of_clean (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → CleanAlong a s t c) (w : Int) (k : Nat) (low : lo < w) (high : w + 4 * k ≤ hi)
    (margin : lo + 9 ≤ w ∨ w + 4 * k ≤ hi - 8) (s' t' v : Int)
    (off : ∀ n, CrossesAlong a s' t' v n → ¬(lo ≤ along s t (run n a).pos ∧ along s t (run n a).pos ≤ hi)) :
    Ordered a s t w k s' t' v := by
  refine ordered_of_side a s t hs ht w k s' t' v (fun n cross => ?_) ?_
  · have := off n cross
    have := step_near a n hs ht
    unfold InStrip
    omega
  · rcases margin with m | m
    · refine Or.inl fun n cross below => even_of_clean a s t hs ht lo hi zone w k low high n (Or.inl ⟨?_, m⟩)
      have := off n cross
      omega
    · refine Or.inr fun n cross above => even_of_clean a s t hs ht lo hi zone w k low high n (Or.inr ⟨?_, m⟩)
      have := off n cross
      omega

/-! ## Clean zones as strips of a plan -/

/-- **A clean zone meets the conditions of `many`** if the strip keeps the distance 9 from both ends and the walk crosses
its line finitely often. So for a strip of `4k` values the zone needs `4k + 18` values. -/
theorem Gap.good_of_clean (g : Gap) (S : List Square) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (below : 0 < g.low) (free : ∀ y ∈ S, ¬g.On y)
    (zone : ∀ c, g.low ≤ c → c < g.high → CleanAlong (start S) g.s g.t c)
    (margin : g.low + 9 ≤ g.line ∧ g.line + 4 * g.width + 9 ≤ g.high)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) g.s g.t g.line n) : g.Good S := by
  have zone' : ∀ c, g.low ≤ c → c ≤ g.high - 1 → CleanAlong (start S) g.s g.t c := fun c a b => zone c a (by omega)
  refine ⟨signs, below, by omega, free, same_of_repeats _ g.s g.t signs.1 signs.2 g.low (g.high - 1)
    (fun c h h' => repeats_of_clean (zone' c h h')) (by omega) g.line g.width (by omega) (by omega) last, fun n off => ?_⟩
  refine even_of_clean _ g.s g.t signs.1 signs.2 g.low (g.high - 1) zone' g.line g.width (by omega) (by omega) n ?_
  unfold Gap.On at off
  omega

end

/-- The ant is not on clean values of both axes within the same 209 steps. -/
theorem Inner.apart {a : World} {s t s' t' σ σ' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) {n n' : Nat}
    (one : Inner a s t σ n) (two : Inner a s' t' σ' n') (le : n ≤ n' + 105) (ge : n' ≤ n + 105) : False := by
  have late := one.late
  have late' := two.late
  have clash : ∀ i, plus (run i a).pos (2 * s * σ, 2 * t * σ) = plus (run i a).pos (2 * s' * σ', 2 * t' * σ') → False := by
    intro i e
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    unfold plus at x y
    simp only at x y
    rcases one.sign with rfl | rfl <;> rcases two.sign with rfl | rfl <;> rcases hs with rfl | rfl <;>
      rcases ht with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;>
        first | omega | exact absurd other (by decide)
  by_cases h : n ≤ n'
  · obtain ⟨i, rfl⟩ : ∃ i, n' = i + 104 := ⟨n' - 104, by omega⟩
    exact clash i ((one.same i (by omega) (by omega)).symm.trans (two.same i (by omega) (by omega)))
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 104 := ⟨n - 104, by omega⟩
    exact clash i ((one.same i (by omega) (by omega)).symm.trans (two.same i (by omega) (by omega)))

public section

/-- **Two clean zones on different axes** meet the condition `Gap.Before` in both orders. The turns of the highway are not
needed. -/
theorem Gap.before_of_clean (S : List Square) (g h : Gap) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (signs' : (h.s = 1 ∨ h.s = -1) ∧ (h.t = 1 ∨ h.t = -1)) (other : h.s * h.t = -(g.s * g.t))
    (zone : ∀ c, g.low ≤ c → c < g.high → RepeatsAlong (start S) g.s g.t c)
    (zone' : ∀ c, h.low ≤ c → c < h.high → RepeatsAlong (start S) h.s h.t c)
    (margin : h.low ≤ h.line ∧ h.low < h.line + 4 * h.width ∧ h.line < h.high ∧ h.line + 4 * h.width ≤ h.high) :
    Gap.Before S g h := by
  constructor
  · intro es et
    rw [es, et] at other
    rcases signs.1 with a | a <;> rcases signs.2 with b | b <;> rw [a, b] at other <;> exact absurd other (by decide)
  · intro _ n cross on
    obtain ⟨σ, inner⟩ := inner_of_repeats (zone _ on.1 on.2) rfl
    obtain ⟨c, hc, m, hm, at_⟩ : ∃ c, (h.low ≤ c ∧ c < h.high) ∧ ∃ m, (m = n ∨ m = n + 1) ∧
        along h.s h.t (run m (start S)).pos = c := by
      unfold Gap.Crossed at cross
      rcases cross with c | c
      · rcases ends_of signs'.1 signs'.2 c with e | e
        · exact ⟨_, ⟨margin.1, margin.2.2.1⟩, n + 1, Or.inr rfl, e.2⟩
        · exact ⟨_, ⟨margin.1, margin.2.2.1⟩, n, Or.inl rfl, e.1⟩
      · rcases ends_of signs'.1 signs'.2 c with e | e
        · exact ⟨_, ⟨by omega, by omega⟩, n, Or.inl rfl, e.1⟩
        · exact ⟨_, ⟨by omega, by omega⟩, n + 1, Or.inr rfl, e.2⟩
    obtain ⟨σ', inner'⟩ := inner_of_repeats (zone' c hc.1 hc.2) at_
    exact inner.apart signs.1 signs.2 signs'.1 signs'.2 other inner' (by omega) (by omega)

end

/-! ## Pieces of the walk on one side -/

/-- How many of the first `n` steps have the property `r`. -/
def rank (r : Edge → Bool) (a : World) (n : Nat) : Nat := ((path n a).filter r).length

theorem rank_succ (r : Edge → Bool) (a : World) (n : Nat) :
    rank r a (n + 1) = rank r a n + if r (nextEdge (run n a)) then 1 else 0 := by
  unfold rank
  rw [next_path, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split <;> rfl

theorem rank_mono (r : Edge → Bool) (a : World) {m n : Nat} (h : m ≤ n) : rank r a m ≤ rank r a n := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  unfold rank
  rw [path_add, List.filter_append, List.length_append]
  omega

theorem rank_unique {r : Edge → Bool} {a : World} {m n : Nat} (hm : r (nextEdge (run m a)) = true)
    (hn : r (nextEdge (run n a)) = true) (e : rank r a m = rank r a n) : m = n := by
  have one := rank_succ r a m
  have two := rank_succ r a n
  rw [hm] at one
  rw [hn] at two
  simp only [ite_true] at one two
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := rank_mono r a (show m + 1 ≤ n from h)
    omega
  · exact h
  · have := rank_mono r a (show n + 1 ≤ m from h)
    omega

theorem rank_exists (r : Edge → Bool) (a : World) (n k : Nat) (h : k < rank r a n) :
    ∃ i, i < n ∧ r (nextEdge (run i a)) = true ∧ rank r a i = k := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ n ih =>
    by_cases early : k < rank r a n
    · obtain ⟨i, hi, p⟩ := ih early
      exact ⟨i, by omega, p⟩
    · rw [rank_succ] at h
      by_cases now : r (nextEdge (run n a)) = true
      · rw [now] at h
        simp only [ite_true] at h
        exact ⟨n, Nat.lt_succ_self n, now, by omega⟩
      · rw [case_no now] at h
        omega

/-- The walk `b` makes the steps of `a` with a property, moved by `v`, in the same order. -/
def Twin (r : Edge → Bool) (v : Square) (a b : World) (n u : Nat) : Prop :=
  (path u b).filter r = ((path n a).filter fun e => r (arrow v e)).map (arrow v)

theorem Twin.edge {r : Edge → Bool} {v : Square} {a b : World} {n u i x : Nat} (twin : Twin r v a b n u) (hx : x < u)
    (rx : r (nextEdge (run x b)) = true) (ri : r (arrow v (nextEdge (run i a))) = true)
    (e : rank (fun e => r (arrow v e)) a i = rank r b x) : nextEdge (run x b) = arrow v (nextEdge (run i a)) := by
  have len := congrArg List.length twin
  rw [List.length_map] at len
  have more := rank_succ r b x
  rw [rx] at more
  simp only [ite_true] at more
  have top := rank_mono r b (show x + 1 ≤ u from hx)
  have hi : i < n := Nat.lt_of_not_le fun h => by
    have := rank_mono (fun e => r (arrow v e)) a h
    unfold rank at this more top e
    omega
  obtain ⟨c, rfl⟩ : ∃ c, n = i + (1 + c) := ⟨n - i - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, u = x + (1 + d) := ⟨u - x - 1, by omega⟩
  unfold Twin at twin
  rw [path_add, path_add _ i, List.filter_append, List.filter_append, List.map_append] at twin
  have tail := (List.append_inj twin (by rw [List.length_map]; exact e.symm)).2
  rw [Nat.add_comm 1 d, Nat.add_comm 1 c] at tail
  have head : ∀ (w : World) (n : Nat), path (n + 1) w = nextEdge w :: path n (step w) := fun _ _ => rfl
  rw [head, head, List.filter_cons_of_pos rx, List.filter_cons_of_pos (p := fun e => r (arrow v e)) ri, List.map_cons] at tail
  exact (List.cons.inj tail).1

/-- A step of the new walk with the property is a copy of a step `i` of the old one, and if the 104 steps before and after
`i` have it as well, the new walk makes copies of all of them, one after the other. -/
theorem Twin.piece {P : Square → Bool} {v : Square} {a b : World} {n u : Nat}
    (twin : Twin (fun e => P e.src) v a b n u) {x : Nat} (hx : x + 209 < u) (px : P (run x b).pos = true) :
    ∃ i, (run x b).pos = plus v (run i a).pos ∧
      (104 ≤ i → (∀ j, i ≤ j + 104 → j ≤ i + 104 → P (plus v (run j a).pos) = true) → 104 ≤ x ∧
        ∀ e, e < 209 → nextEdge (run (x - 104 + e) b) = arrow v (nextEdge (run (i - 104 + e) a))) := by
  have len := congrArg List.length twin
  rw [List.length_map] at len
  have len : rank (fun e => P e.src) b u = rank (fun e => P (arrow v e).src) a n := len
  have more := rank_succ (fun e => P e.src) b x
  rw [show (if (fun e => P e.src) (nextEdge (run x b)) then 1 else 0) = 1 from case_yes px] at more
  have top := rank_mono (fun e => P e.src) b (show x + 1 ≤ u by omega)
  obtain ⟨i, hi, ri, ei⟩ := rank_exists (fun e => P (arrow v e).src) a n (rank (fun e => P e.src) b x) (by omega)
  refine ⟨i, congrArg Edge.src (twin.edge (by omega) px ri ei), fun late all => ?_⟩
  obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 104 := ⟨i - 104, by omega⟩
  rw [Nat.add_sub_cancel]
  have less := rank_mono (fun e => P (arrow v e).src) a (show i₀ ≤ i₀ + 104 by omega)
  obtain ⟨x₀, _, r₀, e₀⟩ := rank_exists (fun e => P e.src) b u (rank (fun e => P (arrow v e).src) a i₀) (by omega)
  have before : x₀ ≤ x := Nat.le_of_not_lt fun h => by
    have := rank_mono (fun e => P e.src) b (show x + 1 ≤ x₀ from h)
    omega
  have way : ∀ e, e < 209 → P (run (x₀ + e) b).pos = true ∧
      rank (fun e => P (arrow v e).src) a (i₀ + e) = rank (fun e => P e.src) b (x₀ + e) := by
    intro e
    induction e with
    | zero => exact fun _ => ⟨r₀, e₀.symm⟩
    | succ e ih =>
      intro he
      obtain ⟨p, r⟩ := ih (by omega)
      have q := all (i₀ + e) (by omega) (by omega)
      have edge := twin.edge (x := x₀ + e) (i := i₀ + e) (by omega) p q r
      have next : (run (x₀ + e + 1) b).pos = plus v (run (i₀ + e + 1) a).pos := by
        have := congrArg (fun e => e.dst.pos) edge
        rw [run_succ, run_succ]
        exact this
      refine ⟨?_, ?_⟩
      · rw [← Nat.add_assoc, next]
        exact all (i₀ + e + 1) (by omega) (by omega)
      · rw [← Nat.add_assoc, ← Nat.add_assoc, rank_succ, rank_succ, r]
        congr 1
        exact (case_yes (show P (plus v (run (i₀ + e) a).pos) = true from q)).trans (case_yes (show P (run (x₀ + e) b).pos = true from p)).symm
  have same : x₀ + 104 = x := by
    obtain ⟨p, r⟩ := way 104 (by omega)
    exact rank_unique (r := fun e => P e.src) p px (r.symm.trans ei)
  refine ⟨by omega, fun e he => ?_⟩
  rw [show x - 104 = x₀ by omega]
  obtain ⟨p, r⟩ := way e he
  exact twin.edge (by omega) p (all (i₀ + e) (by omega) (by omega)) r

/-- Without steps on the strip the ant stays on its side of it. -/
theorem stays_beside {a : World} {s t w : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {k : Nat} (hk : 0 < k)
    (m d : Nat) (off : ∀ j, m ≤ j → j ≤ m + d → ¬InStrip s t w k (run j a).pos) :
    ∀ j, m ≤ j → j ≤ m + d → (along s t (run j a).pos < w ↔ along s t (run m a).pos < w) := by
  intro j lo hi
  obtain ⟨e, rfl⟩ := Nat.le.dest lo
  clear lo
  induction e with
  | zero => exact Iff.rfl
  | succ e ih =>
    have one := ih (by omega)
    have two := off (m + e) (by omega) (by omega)
    have three := off (m + e + 1) (by omega) (by omega)
    have near := step_near a (m + e) hs ht
    rw [← Nat.add_assoc]
    unfold InStrip at two three
    omega

/-- Around every step of the new walk on such a value of the other axis, the 209 steps are copies of 209 steps in a row of
the old walk. -/
theorem copied (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (hk : 0 < k) (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
    (strip : ∀ c, w ≤ c → c < w + 4 * k → RepeatsAlong (start S) s t c) (m : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (c : Int)
    (clean : RepeatsAlong (start S) s' t' c) (x : Nat)
    (on : along s' t' (run x (start (copiesAlong S s t w k m))).pos = c) :
    ∃ i v, along s' t' (run i (start S)).pos = c ∧ 104 ≤ i ∧ 104 ≤ x ∧ ∀ e, e < 209 →
      nextEdge (run (x - 104 + e) (start (copiesAlong S s t w k m))) = arrow v (nextEdge (run (i - 104 + e) (start S))) := by
  -- No step near a clean value of the other axis is on the strip.
  have away : ∀ i, along s' t' (run i (start S)).pos = c → ∀ j, i ≤ j + 104 → j ≤ i + 104 →
      ¬InStrip s t w k (run j (start S)).pos := by
    intro i on j lo hi ins
    obtain ⟨σ, one⟩ := inner_of_repeats (strip _ ins.1 ins.2) rfl
    obtain ⟨σ', two⟩ := inner_of_repeats clean on
    exact one.apart hs ht hs' ht' other two (by omega) (by omega)
  obtain ⟨n, u, _, known⟩ := late_matches hs ht below free same m 0
  have known := known (x + 210)
  -- What remains to be done when the step `x` lies on one side.
  have finish : ∀ (P : Square → Bool) (J : Int),
      Twin (fun e => P e.src) (jump s t J) (start S) (start (copiesAlong S s t w k m)) (n + (x + 210)) (u + (x + 210)) →
      P (run x (start (copiesAlong S s t w k m))).pos = true →
      (∀ z z' : Square, ¬InStrip s t w k z → ¬InStrip s t w k z' → (along s t z < w ↔ along s t z' < w) →
        P (plus (jump s t J) z) = P (plus (jump s t J) z')) →
      ∃ i v, along s' t' (run i (start S)).pos = c ∧ 104 ≤ i ∧ 104 ≤ x ∧ ∀ e, e < 209 →
        nextEdge (run (x - 104 + e) (start (copiesAlong S s t w k m))) =
          arrow v (nextEdge (run (i - 104 + e) (start S))) := by
    intro P J twin px side
    obtain ⟨i, here, piece⟩ := twin.piece (by omega) px
    have on' : along s' t' (run i (start S)).pos = c := by
      rw [← on, here, still_value hs ht hs' ht' other]
    have late := (clean i on').1
    have off := away i on'
    have beside := stays_beside hs ht hk (i - 104) 208 fun j lo hi => off j (by omega) (by omega)
    obtain ⟨late', edges⟩ := piece late fun j lo hi => by
      rw [here] at px
      rw [← px]
      exact side _ _ (off j lo hi) (off i (by omega) (by omega))
        ((beside j (by omega) (by omega)).trans (beside i (by omega) (by omega)).symm)
    exact ⟨i, _, on', late, late', edges⟩
  have wide : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
  by_cases low : along s t (run x (start (copiesAlong S s t w k m))).pos < w
  · refine finish (fun z => decide (along s t z < w)) 0 ?_ (decide_eq_true low) fun z z' _ _ e => ?_
    · have none : ∀ e, arrow (jump s t 0) e = e := by
        intro e
        unfold arrow
        rw [still, still]
      have id_ : arrow (jump s t 0) = id := funext none
      unfold Twin
      rw [id_, List.map_id]
      exact known.low _ fun e h => decide_eq_false (by omega)
    · rw [still, still]
      exact decide_eq_decide.mpr e
  · by_cases high : w + 4 * k + 4 * (((m : Int) - 1) * k) ≤ along s t (run x (start (copiesAlong S s t w k m))).pos
    · refine finish (fun z => decide (w + 4 * k + 4 * (((m : Int) - 1) * k) ≤ along s t z)) (((m : Int) - 1) * k) ?_
        (decide_eq_true high) fun z z' h h' e => ?_
      · exact known.high _ fun e h => decide_eq_false (by omega)
      · rw [along_moved hs ht, along_moved hs ht]
        unfold InStrip at h h'
        exact decide_eq_decide.mpr (by omega)
    · -- A step on a copy of the strip would be a copy of a step on the strip.
      obtain ⟨i, J, move, here, _⟩ := copy_step hs ht below free same m x
      have on' : along s' t' (run i (start S)).pos = c := by
        rw [← on, here, plus_turn, periods_jump, still_value hs ht hs' ht' other]
      have off := away i on' i (by omega) (by omega)
      rw [here, plus_turn, periods_jump, along_moved hs ht] at low high
      rcases move with ⟨h, rfl⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
      · simp only at h
        omega
      · exact absurd h off
      · dsimp only at h low high
        omega

/-- A strip without values changes nothing. -/
theorem copies_none (S : List Square) (s t w : Int) (m : Nat) : copiesAlong S s t w 0 m = S := by
  unfold copiesAlong
  refine (List.map_congr_left fun y _ => ?_).trans (List.map_id S)
  unfold shiftAlong plus
  split <;> simp

public section

/-- **Clean values are not lost on the other axis** (`lem:persist`). Let the values of a strip of the axis `s, t` be clean,
in the weaker sense, and let its two lines have equal finite lists. Then every value of the other axis that is clean in
this sense is so again when the strip is taken out or repeated. -/
theorem repeats_persists (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
    (strip : ∀ c, w ≤ c → c < w + 4 * k → RepeatsAlong (start S) s t c) (m : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (c : Int)
    (clean : RepeatsAlong (start S) s' t' c) : RepeatsAlong (start (copiesAlong S s t w k m)) s' t' c := by
  by_cases zero : k = 0
  · subst zero
    rw [copies_none]
    exact clean
  intro x on
  obtain ⟨i, v, on', late, late', edges⟩ := copied S s t hs ht w k (Nat.pos_of_ne_zero zero) below free same strip m
    s' t' hs' ht' other c clean x on
  obtain ⟨_, σ, sign, period⟩ := clean i on'
  have place : ∀ e, e ≤ 209 → (run (x - 104 + e) (start (copiesAlong S s t w k m))).pos =
      plus v (run (i - 104 + e) (start S)).pos := by
    intro e he
    by_cases last : e < 209
    · exact congrArg Edge.src (edges e last)
    · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
      have := congrArg (fun e => e.dst.pos) (edges f (by omega))
      rw [← Nat.add_assoc, ← Nat.add_assoc, run_succ, run_succ]
      exact this
  refine ⟨late', σ, sign, fun j lo hi => ?_⟩
  have one := place (j - (x - 104)) (by omega)
  have two := place (j - (x - 104) + 104) (by omega)
  rw [show x - 104 + (j - (x - 104)) = j by omega] at one
  rw [show x - 104 + (j - (x - 104) + 104) = j + 104 by omega,
    show i - 104 + (j - (x - 104) + 104) = i - 104 + (j - (x - 104)) + 104 by omega,
    period (i - 104 + (j - (x - 104))) (by omega) (by omega)] at two
  rw [one, two, plus_assoc]

/-- The same for clean values with the turns of the highway. -/
theorem clean_persists (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
    (strip : ∀ c, w ≤ c → c < w + 4 * k → RepeatsAlong (start S) s t c) (m : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (c : Int)
    (clean : CleanAlong (start S) s' t' c) : CleanAlong (start (copiesAlong S s t w k m)) s' t' c := by
  by_cases zero : k = 0
  · subst zero
    rw [copies_none]
    exact clean
  intro x on
  obtain ⟨i, v, on', _, late', edges⟩ := copied S s t hs ht w k (Nat.pos_of_ne_zero zero) below free same strip m
    s' t' hs' ht' other c (repeats_of_clean clean) x on
  obtain ⟨_, h, p, axis, dirs⟩ := clean i on'
  refine ⟨late', h, p, axis, fun e he => ?_⟩
  rw [← dirs e he, run_succ, run_succ]
  exact congrArg (fun e => e.dst.dir) (edges e he)

end

end AntSurgery
