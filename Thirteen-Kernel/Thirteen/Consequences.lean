/- Copyright (c) 2026 Payden Miller. SPDX-License-Identifier: MIT
   Developed and formalized by OpenAI Codex. -/
import LangtonAnt.Period

namespace Thirteen
open LangtonAnt

-- An integer sequence which eventually never decreases after a fixed
-- positive number of steps is bounded below.
private theorem lower (f : ℕ → ℤ) (n p : ℕ) (hp : 0 < p)
    (h : ∀ i, f (i + n) ≤ f (i + n + p)) : ∃ b, ∀ i, b ≤ f i := by
  have finite : ∀ m : ℕ, ∃ b, ∀ i < m, b ≤ f i := by
    intro m
    induction m with
    | zero => exact ⟨0, fun i hi => by omega⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨min b (f m), fun i hi => ?_⟩
      by_cases e : i = m
      · rw [e]; exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hb i (by omega))
  obtain ⟨b,hb⟩ := finite (n+p)
  refine ⟨b, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i < n+p
    · exact hb i e
    · have he : i = i - (n+p) + n + p := by omega
      exact le_trans (ih (i - (n+p) + n) (by omega)) (by
        simpa only [← he] using h (i - (n+p)))

/-- A walk covering the plane cannot have eventually periodic turns.
A highway would bound at least one side of the horizontal coordinate. -/
theorem not_periodic_of_covers (s : State) (covers : ∀ z : Square, ∃ t, (step^[t] s).pos = z) :
    ¬ EventuallyPeriodic s := by
  intro he
  obtain ⟨n,p,v,h⟩ := (eventuallyPeriodic_iff_exists_highway s).mp he
  let f := fun i : ℕ => (step^[i] s).pos.1
  have move : ∀ i, f (i+n+p) = f (i+n) + v.1 := by
    intro i
    have e := h.pos i
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm] at e
    exact congrArg Prod.fst e
  by_cases d : 0 ≤ v.1
  · obtain ⟨b,hb⟩ := lower f n p h.period_pos (fun i => by rw [move]; omega)
    obtain ⟨i,hi⟩ := covers (b-1,0)
    have e : f i = b-1 := congrArg Prod.fst hi
    have := hb i
    omega
  · obtain ⟨b,hb⟩ := lower (fun i => -f i) n p h.period_pos (fun i => by rw [move]; omega)
    obtain ⟨i,hi⟩ := covers (1-b,0)
    have e : f i = 1-b := congrArg Prod.fst hi
    have := hb i
    omega
end Thirteen
