module

public import AntSurgery.Defs

/-!
# The books: finitely many points decide

Lemma `box` of the section "The books". A point `x` of the plane of numbers is cut back into the
finite box `x a < B a + U a`: a number below `B a` stays, a larger one loses a multiple of `U a`
and stays at or above `B a`. Every family that the lemma allows contains the point if and only
if it contains the point that was cut back.

The plan of this proof, with the case distinction for the sums, follows an earlier proof of the same
lemma by the Codex agent.
-/

namespace AntSurgery

/-- The number `x`, cut back below `b + u`. -/
def cut (b u x : Nat) : Nat := if x < b then x else b + (x - b) % u

theorem cut_lt {b u x : Nat} (h : 0 < u) : cut b u x < b + u := by
  have := Nat.mod_lt (x - b) h
  unfold cut
  split <;> omega

/-- A number below the bound stays, and the others stay at or above the bound. -/
theorem cut_cases (b u x : Nat) : (x < b ∧ cut b u x = x) ∨ (b ≤ x ∧ b ≤ cut b u x) := by
  unfold cut
  split <;> omega

/-- What is taken away is a multiple of `u`. -/
theorem cut_add (b u x : Nat) : ∃ q, x = cut b u x + u * q := by
  unfold cut
  split
  · exact ⟨0, by simp⟩
  · refine ⟨(x - b) / u, ?_⟩
    have := Nat.mod_add_div (x - b) u
    omega

/-- One number: the first value and the step do not see the cut. -/
theorem cut_steps {b u f d : Nat} (x : Nat) (step : d ∣ u ∨ d = 0) (first : f ≤ b ∧ (d = 0 → f < b)) :
    (∃ t, cut b u x = f + t * d) ↔ ∃ t, x = f + t * d := by
  have dich := cut_cases b u x
  by_cases zero : d = 0
  · subst zero
    have := first.2 rfl
    simp only [Nat.mul_zero, Nat.add_zero, exists_const]
    omega
  have step : d ∣ u := step.resolve_right zero
  have form : ∀ y, (∃ t, y = f + t * d) ↔ f ≤ y ∧ d ∣ y - f := by
    intro y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact Nat.dvd_mul_left d t⟩
    · rintro ⟨le, t, eq⟩
      exact ⟨t, by rw [Nat.mul_comm t d, ← eq]; omega⟩
  rw [form, form]
  rcases dich with ⟨_, eq⟩ | ⟨hx, hc⟩
  · rw [eq]
  · obtain ⟨q, eq⟩ := cut_add b u x
    have far : d ∣ u * q := Nat.dvd_trans step (Nat.dvd_mul_right u q)
    have split : x - f = (cut b u x - f) + u * q := by omega
    rw [split]
    have := Nat.dvd_add_left (b := cut b u x - f) far
    constructor
    · rintro ⟨_, h⟩
      exact ⟨by omega, this.mpr h⟩
    · rintro ⟨_, h⟩
      exact ⟨by omega, this.mp h⟩

/-- A sum: either no number in it is changed, or one changed number reaches the limit alone. -/
theorem cut_sum {n : Nat} (B U x : Fin n → Nat) (c : Nat) (I : List (Fin n)) (limit : ∀ a ∈ I, c ≤ B a) :
    (I.map fun a => cut (B a) (U a) (x a)).sum = (I.map x).sum ∨
      (c ≤ (I.map fun a => cut (B a) (U a) (x a)).sum ∧ c ≤ (I.map x).sum) := by
  induction I with
  | nil => exact Or.inl rfl
  | cons a I ih =>
    have here := limit a (List.mem_cons_self ..)
    have rest := ih fun b hb => limit b (List.mem_cons_of_mem _ hb)
    have dich := cut_cases (B a) (U a) (x a)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A family contains a point if and only if it contains the point that was cut back. -/
theorem cut_has {n : Nat} (A : Family n) (B U x : Fin n → Nat)
    (steps : ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0)
    (firsts : ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a))
    (limits : ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a) :
    A.Has (fun a => cut (B a) (U a) (x a)) ↔ A.Has x := by
  have one := fun a => cut_steps (x a) (steps a) (firsts a)
  have sums : ∀ l ∈ A.limits,
      (l.2 ≤ (l.1.map fun a => cut (B a) (U a) (x a)).sum ↔ l.2 ≤ (l.1.map x).sum) := by
    intro l hl
    have := cut_sum B U x l.2 l.1 (limits l hl)
    omega
  unfold Family.Has
  constructor
  · exact fun h => ⟨fun a => (one a).mp (h.1 a), fun l hl => (sums l hl).mp (h.2 l hl)⟩
  · exact fun h => ⟨fun a => (one a).mpr (h.1 a), fun l hl => (sums l hl).mpr (h.2 l hl)⟩

public section

/-- **Lemma 7.1.** Finitely many points decide whether one family lies in the union of others. -/
theorem box {n : Nat} (R : Family n) (As : List (Family n)) (B U : Fin n → Nat)
    (pos : ∀ a, 0 < U a)
    (steps : ∀ A ∈ R :: As, ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0)
    (firsts : ∀ A ∈ R :: As, ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a))
    (limits : ∀ A ∈ R :: As, ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a)
    (all : ∀ x, (∀ a, x a < B a + U a) → R.Has x → ∃ A ∈ As, A.Has x) :
    ∀ x, R.Has x → ∃ A ∈ As, A.Has x := by
  intro x hx
  have same : ∀ A ∈ R :: As, (A.Has (fun a => cut (B a) (U a) (x a)) ↔ A.Has x) :=
    fun A hA => cut_has A B U x (steps A hA) (firsts A hA) (limits A hA)
  obtain ⟨A, hA, h⟩ := all (fun a => cut (B a) (U a) (x a)) (fun a => cut_lt (pos a))
    ((same R (List.mem_cons_self ..)).mpr hx)
  exact ⟨A, hA, (same A (List.mem_cons_of_mem _ hA)).mp h⟩

end

end AntSurgery
