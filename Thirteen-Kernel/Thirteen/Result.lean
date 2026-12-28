/- Copyright (c) 2026 Payden Miller. SPDX-License-Identifier: MIT
   Developed and formalized by OpenAI Codex. -/
import Thirteen.Bridge
import Thirteen.Consequences
import Thirteen.Checked

/-! # A thirteen-square covering board, in the shared library's model

The shared schedule theorems recover coverage, all visit counts and each
position and heading. The legacy walk theorem is not imported or needed.
-/
namespace Thirteen
open LangtonAnt

/-- The exact thirteen black squares. All other squares start white. -/
def board : Finset Square := Ant.marks.toFinset
theorem card_board : board.card = 13 := by
  rw [board, List.toFinset_card_of_nodup (by decide +kernel : Ant.marks.Nodup)]
  rfl

theorem start_eq : start (↑board) = initial Ant.seed := by
  unfold initial
  congr 1
  ext z
  simp [board, Ant.seed]

def visits : Schedule := schedule (Ant.chart Ant.atlas)

/-- The certified chart gives a schedule in the library's own conventions. -/
theorem valid : Schedule.Valid (start ↑board) visits := by
  rw [start_eq]
  exact transfer Ant.correctness

/-- The chart determines every position and heading, including time zero. -/
theorem pose (n : ℕ) (z : Square) (d : ZMod 4) :
    ((step^[n] (start ↑board)).pos = z ∧ (step^[n] (start ↑board)).heading = d) ↔
      (n, d) ∈ visits z :=
  valid.pose_iff n z d

/-- This finite board covers every square of the infinite plane. -/
theorem covers : ∀ z : Square, ∃ n : ℕ, (step^[n] (start ↑board)).pos = z := by
  apply valid.covers_iff.mpr
  intro z
  have hz := (Ant.global_sound Ant.region_check z).size.1
  simpa [visits, schedule] using (List.ne_nil_of_length_pos hz)

/-- The true number of visits is the chart length. An infinite set would
give infinity on the left, so this also proves finiteness. -/
theorem count_at (z : Square) :
    {n : ℕ | (step^[n] (start ↑board)).pos = z}.encard = (Ant.chart Ant.atlas z).length := by
  rw [valid.encard_eq_length]
  simp [visits, schedule]

/-- Exactly eight visits at the origin, and one through twelve elsewhere. -/
theorem bounds (z : Square) :
    ∃ k : ℕ, {n : ℕ | (step^[n] (start ↑board)).pos = z}.encard = k ∧
      1 ≤ k ∧ (if z = (0,0) then k = 8 else k ≤ 12) :=
  ⟨_, count_at z, (Ant.global_sound Ant.region_check z).size⟩

theorem origin : {n : ℕ | (step^[n] (start ↑board)).pos = (0,0)}.encard = 8 := by
  obtain ⟨k, hk, _, he⟩ := bounds (0,0)
  simp only [↓reduceIte] at he
  rw [hk, he]
  rfl

theorem maximum : {n : ℕ | (step^[n] (start ↑board)).pos = (-1,-4)}.encard = 12 := by
  rw [count_at, show (Ant.chart Ant.atlas (-1,-4)).length = 12 by decide +kernel]
  rfl

theorem minimum_visits : {n : ℕ | (step^[n] (start ↑board)).pos = (-3,3)}.encard = 1 := by
  rw [count_at, show (Ant.chart Ant.atlas (-3,3)).length = 1 by decide +kernel]
  rfl

/-- The point missed by the earlier board now has precisely these four visits. -/
theorem gap (t : ℕ) :
    (step^[t] (start ↑board)).pos = (-10,-2) ↔ t = 960 ∨ t = 964 ∨ t = 972 ∨ t = 980 := by
  have hx : (visits (-10,-2)).map Prod.fst = [960,964,972,980] := by decide +kernel
  have he : (step^[t] (start ↑board)).pos = (-10,-2) ↔ t ∈ (visits (-10,-2)).map Prod.fst := by
    constructor
    · intro e
      exact List.mem_map.mpr ⟨(t,_), (pose _ _ _).mp ⟨e, rfl⟩, rfl⟩
    · intro ht
      obtain ⟨⟨u,d⟩, hm, rfl⟩ := List.mem_map.mp ht
      exact ((pose _ _ _).mpr hm).1
  rw [he, hx]
  simp

/-- No eventual period of any length is possible. -/
theorem not_periodic : ¬ EventuallyPeriodic (start ↑board) :=
  not_periodic_of_covers _ covers

/-- A statement independent of the chart, with the board size explicit. -/
theorem thirteen_cover : ∃ B : Finset Square, B.card = 13 ∧
    (∀ z : Square, ∃ n : ℕ, (step^[n] (start ↑B)).pos = z) ∧
    ¬ EventuallyPeriodic (start ↑B) :=
  ⟨board, card_board, covers, not_periodic⟩

end Thirteen
