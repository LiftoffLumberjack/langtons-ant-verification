import Slots
/-! The first common time of an individual pair depends exactly on the
slots where their choices differ. The proof tests the final turn at each slot. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {ps : List Slot} {w u v : List Bool}

def clockAgree (A B : Board) (T : Nat) : Prop := ∀ t ≥ T, Same A B t

theorem together {A B C : Board} {t : Nat} (f : Same A C t) (g : Same B C t) :
    Same A B t := ⟨f.1.trans g.1.symm, f.2.trans g.2.symm⟩

theorem near_slot (nd : ps.Nodup) {p : Slot} {b : Bool} (t : Nat)
    (h : place p b ∈ plan ps w) (hz : Inside (place p false) (run seed t).p) :
    Same (encode ps w) (start (place p b)) t := by
  have inside : Inside (place p b) (run seed t).p := by
    unfold Inside at hz ⊢
    rw [place_origin] at hz ⊢
    exact hz
  have g := (compose (plan_safe nd w) t).1
  unfold active at g
  rw [selected (plan_safe nd w) h inside] at g
  exact g

theorem elsewhere (nd : ps.Nodup) (w : List Bool) (t : Nat)
    (noneHere : ¬ ∃ p ∈ ps, Inside (place p false) (run seed t).p) :
    Same (encode ps w) seed t := by
  apply agree_trans (compose (plan_safe nd w) t).1
  unfold active
  rcases cases_owner (plan ps w) (run seed t).p with e|⟨a,ha,g,_⟩
  · rw [e]; exact ⟨rfl,rfl⟩
  obtain ⟨p,hp,b,rfl⟩ := in_plan ha
  apply False.elim
  apply noneHere
  refine ⟨p,hp,?_⟩
  unfold Inside at g ⊢
  rw [place_origin] at g ⊢
  exact g

def passed (ps : List Slot) (A B : Board) (T : Nat) :=
  ∀ p ∈ ps, sample p A ≠ sample p B → finish p ≤ T

theorem necessary {A B : Board} {T : Nat} (h : agrees A B T) : passed ps A B T := by
  intro p _ diff
  unfold finish
  have notLe : ¬ T ≤ begins p + 7 := fun ht => diff (h _ ht)
  omega

theorem sufficient (nd : ps.Nodup) (hu : u.length = ps.length) (hv : v.length = ps.length)
    {T : Nat} (h : passed ps (encode ps u) (encode ps v) T) :
    clockAgree (encode ps u) (encode ps v) T := by
  intro t ht
  by_cases there : ∃ p ∈ ps, Inside (place p false) (run seed t).p
  · obtain ⟨p,hp,hz⟩ := there
    obtain ⟨b,hb⟩ := at_slot p hp hu
    obtain ⟨c,hc⟩ := at_slot p hp hv
    have a := near_slot nd t hb hz
    have d := near_slot nd t hc hz
    by_cases eq : b = c
    · subst c; exact together a d
    have fin := h p hp (by rw [sample_ok nd hb,sample_ok nd hc];exact eq)
    have back (r : Bool) : Same (start (place p r)) seed t := by
      apply after_eight; rw [place_time]; exact Nat.le_trans fin ht
    exact together (agree_trans a (back b)) (agree_trans d (back c))
  · exact together (elsewhere nd u t there) (elsewhere nd v t there)

theorem pair_clock (nd : ps.Nodup) (hu : u.length = ps.length) (hv : v.length = ps.length)
    (T : Nat) :
    (agrees (encode ps u) (encode ps v) T ↔ passed ps (encode ps u) (encode ps v) T) ∧
    (clockAgree (encode ps u) (encode ps v) T ↔ passed ps (encode ps u) (encode ps v) T) := by
  have s := sufficient (T:=T) nd hu hv
  exact ⟨⟨necessary,fun h t ht => (s h t ht).2⟩,
    ⟨fun h => necessary (fun t ht => (h t ht).2),s⟩⟩

theorem joined (ps : List Slot) (nd : ps.Nodup) (w : List Bool) {T : Nat}
    (bound : ∀ p ∈ ps, finish p ≤ T) :
    clockAgree (encode ps w) seed T := by
  intro t ht
  apply combined_after (plan_safe nd w)
  intro a ha
  obtain ⟨p,hp,b,rfl⟩ := in_plan ha
  have g := bound p hp
  unfold finish at g
  rw [rejoin,place_time]
  split <;> omega

end Sync.Multi
