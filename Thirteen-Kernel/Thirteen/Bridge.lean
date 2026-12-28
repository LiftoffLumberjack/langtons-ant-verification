/- Copyright (c) 2026 Payden Miller. SPDX-License-Identifier: MIT
   Developed and formalized by OpenAI Codex. -/
import Thirteen.Core
import LangtonAnt.VisitSchedules

/-! # From signed event charts to the shared library's visit schedules

The conversion forgets the colour field. We prove that the parity rule in
the shared library reconstructs it on every event. The lower bound in
`Ant.Chain` ensures conversion to natural times cannot merge two timestamps.
-/
namespace Thirteen
open LangtonAnt

def heading : Ant.Dir → ZMod 4
  | .n => 0
  | .e => 1
  | .s => 2
  | .w => 3

def entry (a : Ant.E) : ℕ × ZMod 4 := (a.t.toNat, heading a.d)
def schedule (F : Ant.Chart) : Schedule := fun z => (F z).map entry
def initial (B : Ant.Board) : LangtonAnt.State := start {z | B z = true}

private theorem move (p : Ant.Pt) (d : Ant.Dir) :
    Ant.go p d = p + unit (heading d) := by
  cases d <;> rfl

private theorem turn (a : Ant.E) :
    heading a.out = if a.b = true then heading a.d - 1 else heading a.d + 1 := by
  rcases a with ⟨t,d,b⟩
  change heading (Ant.turn d b) = if b = true then heading d - 1 else heading d + 1
  cases d <;> cases b <;> decide +kernel

private theorem ordered {L : List Ant.E} {k : Int} {b : Bool} (hk : 0 ≤ k)
    (h : Ant.Chain L k b) : ((L.map entry).map Prod.fst).Pairwise (· < ·) := by
  induction L generalizing k b with
  | nil => simp
  | cons a l ih =>
    rw [Ant.Chain] at h
    rw [List.map_cons, List.map_cons, List.pairwise_cons]
    have ht := h.1
    refine ⟨?_, ih (by omega) h.2.2⟩
    intro t ht'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have := h.2.2.low hv
    change a.t.toNat < v.t.toNat
    omega

private theorem count {L : List Ant.E} {k : Int} {b : Bool} (hk : 0 ≤ k)
    (h : Ant.Chain L k b) (t : ℤ) :
    ((L.map entry).map Prod.fst).countP (· < t.toNat) = Ant.prior L t := by
  induction L generalizing k b with
  | nil => rfl
  | cons a l ih =>
    rw [Ant.Chain] at h
    have ht := h.1
    have he : a.t.toNat < t.toNat ↔ a.t < t := by omega
    have r := ih (by omega) h.2.2
    simp only [Ant.prior] at r ⊢
    simp only [List.map_cons, List.countP_cons, decide_eq_true_eq, r]
    simp [entry, he]

private theorem parity (b : Bool) (i : ℕ) :
    Ant.ink b i = true ↔ (b = true ↔ i % 2 = 0) := by
  induction i with
  | zero => simp [Ant.ink]
  | succ i ih =>
    rw [Ant.ink, Bool.not_eq_true', ← Bool.not_eq_true, ih]
    by_cases hb : b = true <;> simp [hb] <;> omega

variable {B : Ant.Board} {F : Ant.Chart}

private theorem link (h : Ant.Valid B F) {p q : Ant.Pt} {a v : Ant.E}
    (ha : a ∈ F p) (ht : v.t = a.t + 1) (hd : v.d = a.out)
    (hp : q = Ant.go p a.out) :
    Schedule.LeadsTo (initial B) (schedule F) p (entry a) q (entry v) := by
  classical
  have ha0 := (h.chain p).low ha
  have hb : Schedule.BlackBefore (initial B) (schedule F) p a.t.toNat ↔ a.b = true := by
    unfold Schedule.BlackBefore schedule
    rw [count (by decide : (0 : Int) ≤ 0) (h.chain p), ((h.chain p).atVisit ha).1, parity]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change v.t.toNat = a.t.toNat + 1
    omega
  · simp only [entry, hb, hd, turn]
  · change q = p + unit (heading v.d)
    rw [hp, hd, move]

/-- Any valid signed chart supplies a valid schedule for the same initial board. -/
theorem transfer (h : Ant.Valid B F) : Schedule.Valid (initial B) (schedule F) := by
  refine ⟨?_, fun z => ordered (by decide : (0 : Int) ≤ 0) (h.chain z), ?_, ?_⟩
  · obtain ⟨a, ha, he⟩ := h.start
    rcases h.prev _ _ ha with ⟨_, _, hd⟩ | ⟨v, hv, ht, _⟩
    · exact List.mem_map.mpr ⟨a, ha, by simp [entry, he, hd, initial, start, heading]⟩
    · have := (h.chain _).low hv
      omega
  · intro z a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    rcases h.prev z u hu with ⟨ht, hz, hd⟩ | ⟨v, hv, ht, hd⟩
    · exact .inl ⟨hz, by simp [entry, ht, hd, initial, start, heading]⟩
    · refine .inr ⟨Ant.back z u.d, entry v, List.mem_map.mpr ⟨v, hv, rfl⟩,
        link h hv ht.symm hd.symm ?_⟩
      rw [hd]
      simp [Ant.go, Ant.back]
  · intro z a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, ht, hd⟩ := h.next z u hu
    exact ⟨Ant.go z u.out, entry v, List.mem_map.mpr ⟨v, hv, rfl⟩, link h hu ht hd rfl⟩

end Thirteen
