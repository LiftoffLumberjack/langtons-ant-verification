import Count
/-! What an observer can and cannot recover. -/
namespace Sync
open Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def scar : Bool → List Pt
 | false => [(1,-1),(2,-1),(2,0)]
 | true => [(2,-1),(3,-1),(3,0)]

theorem scar_checked (b : Bool) :
    (scar b).length = 3 ∧ (scar b).Nodup ∧
    (scar b).all (fun p => decide (p ∈ cells)) = true ∧
    cells.all (fun p => decide ((finalInk (some b) p ≠ finalInk none p) ↔ p ∈ scar b)) = true := by
  cases b <;> decide +kernel

theorem Ready.residual (R : Ready o s) (b : Bool) (t : Nat) (h : s+8 ≤ t) (z : Pt) :
    color (board o (some b)) t z ≠ color seed t z ↔ sub o z ∈ scar b := by
  rw [(R.permanent _ _ h).2.2 z]
  by_cases hz : sub o z ∈ cells
  · have f := of_decide_eq_true (List.all_eq_true.mp (scar_checked b).2.2.2 _ hz)
    have alt := R.output (some b) _ hz
    have ref := R.output none _ hz
    rw [add_sub] at alt
    rw [ref_board,add_sub] at ref
    rw [alt,ref]; exact f
  · have no : sub o z ∉ scar b := fun m =>
      hz (of_decide_eq_true (List.all_eq_true.mp (scar_checked b).2.2.1 _ m))
    simp only [(R.outside (some b) z hz).2,ne_eq,not_true_eq_false,no]

theorem delta_step (A B : Board) (t : Nat) (hp : (run A t).p = (run B t).p) (p : Pt) :
    color A (t+1) p ≠ color B (t+1) p ↔ color A t p ≠ color B t p := by
  rw [color_step,color_step,hp]; split <;> simp

theorem residue (a : Index) (t : Nat) (h : rejoin a ≤ t) (z : Pt) :
    color (start a) t z ≠ color seed t z ↔ sub (origin a) z ∈ scar a.right := by
  by_cases g : entrance a + 8 ≤ t
  · exact (ready a).residual _ _ g _
  have i : entrance a + 8 ≤ t + 1 := by unfold rejoin at h; split at h <;> omega
  have p : (run (start a) t).p = (run seed t).p := congrArg Prod.fst (same_time _ _ h).1
  rw [← delta_step _ _ _ p]
  exact (ready a).residual _ _ i _

theorem back_go (p : Pt) (d : Dir) : back (go p d) d = p := by
  simp [go,back]

theorem undo (A B : Board) (t : Nat) (pose : Here A t = Here B t)
    (colors : ∀ q, color A t q = color B t q) : A = B := by
  induction t with
  | zero => exact funext colors
  | succ t ih =>
    have p1 : (run A (t+1)).p = (run B (t+1)).p := congrArg Prod.fst pose
    have d1 : (run A (t+1)).d = (run B (t+1)).d := congrArg Prod.snd pose
    have backstep (C : Board) :
        back (run C (t+1)).p (run C (t+1)).d = (run C t).p := back_go _ _
    have p : (run A t).p = (run B t).p := by
      rw [← backstep A,← backstep B,p1,d1]
    have c (z : Pt) : color A t z = color B t z := by
      apply Classical.byContradiction
      exact fun ne => ((delta_step A B t p z).mpr ne) (colors z)
    have r : (run A t).read A = (run B t).read B := by
      change color A t (run A t).p = color B t (run B t).p
      rw [p,c]
    have d : (run A t).d = (run B t).d := by
      simp only [run,step,r] at d1
      cases u : (run A t).d <;> cases v : (run B t).d <;>
        cases w : (run B t).read B <;> simp [u,v,w,turn] at d1 ⊢
    exact ih (by rw [Here,Here,p,d]) c

theorem distinct_colors {a b : Index} (h : a ≠ b) {t : Nat}
    (ha : rejoin a ≤ t) (hb : rejoin b ≤ t) :
    ∃ p, color (start a) t p ≠ color (start b) t p := by
  have pose := (same_time a t ha).1.trans (same_time b t hb).1.symm
  apply Classical.byContradiction
  intro no
  exact h (inj (undo _ _ _ pose (fun p => Classical.byContradiction (fun ne => no ⟨p,ne⟩))))

theorem never_again (a : Index) (s : Nat) (h : rejoin a ≤ s) (z : Pt)
    (hz : sub (origin a) z ∈ scar a.right) : (run (start a) s).p ≠ z := by
  have g := same_time a s h
  have eq : (run (start a) s).p = (run seed s).p := congrArg Prod.fst g.1
  have f : color (start a) s (run (start a) s).p = color seed s (run seed s).p := g.2
  intro e
  rw [← eq,e] at f
  exact (residue a s h z).mpr hz f

theorem all_time_distinguishes {a b : Index}
    (h : ∀ t, Same (start a) (start b) t) : a = b := by
  apply inj
  apply funext
  intro p
  obtain ⟨t,g⟩ := full a p
  have u : (run (start a) t).p = (run (start b) t).p := congrArg Prod.fst (h t).1
  have eq : color (start a) t (run (start a) t).p =
      color (start b) t (run (start b) t).p := (h t).2
  rw [← u,g] at eq
  apply Classical.byContradiction
  intro ne
  have prior : ∀ k, color (start a) k p ≠ color (start b) k p := by
    intro k
    induction k with
    | zero => exact ne
    | succ k ih => exact (delta_step _ _ k (congrArg Prod.fst (h k).1) p).mpr ih
  exact prior t eq
end Sync
