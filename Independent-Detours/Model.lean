import Thirteen.Original
/-! Coupling two ordinary Langton walks on the same clock. -/
namespace Sync
open Ant
set_option maxHeartbeats 2000000

def color (B : Board) (t : Nat) (q : Pt) := ink (B q) ((run B t).hits q)
def Here (B : Board) (t : Nat) := ((run B t).p, (run B t).d)
def Same (A B : Board) (t : Nat) :=
  Here A t = Here B t ∧ (run A t).read A = (run B t).read B
def Covers (B : Board) := ∀ p : Pt, ∃ t : Nat, (run B t).p = p
def Bounded (B : Board) := ∀ p : Pt, ∃ n : Nat, 1 ≤ n ∧ n ≤ 12 ∧
  ∃ T : Nat, ∀ t ≥ T, (run B t).hits p = n

variable {A B : Board} {s t : Nat}

theorem hits_step (B : Board) (t : Nat) (p : Pt) :
    (run B (t+1)).hits p = (run B t).hits p + if (run B t).p = p then 1 else 0 := rfl

theorem color_step (B : Board) (t : Nat) (p : Pt) :
    color B (t+1) p = if (run B t).p = p then !(color B t p) else color B t p := by
  unfold color
  rw [hits_step]
  split <;> rfl

theorem mono_hits (B : Board) (p : Pt) (h : s ≤ t) :
    (run B s).hits p ≤ (run B t).hits p := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k hk ih => rw [hits_step]; omega

theorem no_prior {p : Pt} (h : (run B t).hits p = 0) (hs : s < t) : (run B s).p ≠ p := by
  intro e
  have g := mono_hits B p (show s+1 ≤ t from hs)
  rw [hits_step, ite_eq_left e] at g
  omega

theorem bounded_covers (h : Bounded B) : Covers B := by
  intro p
  obtain ⟨n,hn,_,T,g⟩ := h p
  apply Classical.byContradiction
  intro hnex
  have no (k : Nat) : (run B k).p ≠ p := fun h => hnex ⟨k,h⟩
  have z : ∀ t, (run B t).hits p = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hits_step,ite_eq_right (no t),ih]
  have := g T (Nat.le_refl _)
  have := z T
  omega

theorem before (A B : Board) (t : Nat)
    (agree : ∀ k < t, A (run B k).p = B (run B k).p) : run A t = run B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih (fun k hk => agree k (by omega))]
    simp only [step, State.read, agree t (by omega)]

theorem lockstep (A B : Board) (s : Nat)
    (join : Here A s = Here B s)
    (live : ∀ q, color A s q ≠ color B s q → ∀ t ≥ s, (run B t).p ≠ q)
    (t : Nat) (le : s ≤ t) :
    Same A B t ∧
    (∀ q, (run A t).hits q + (run B s).hits q = (run B t).hits q + (run A s).hits q) ∧
    (∀ q, color A t q ≠ color B t q ↔ color A s q ≠ color B s q) := by
  have advance (k : Nat) (hk : s ≤ k) (j : Here A k = Here B k)
      (d : ∀ q, color A k q ≠ color B k q ↔ color A s q ≠ color B s q) :
      Same A B k := by
    refine ⟨j, ?_⟩
    change color A k (run A k).p = color B k (run B k).p
    rw [show (run A k).p = (run B k).p from congrArg Prod.fst j]
    exact Classical.byContradiction (fun h => live _ ((d _).mp h) k hk rfl)
  induction le with
  | refl =>
    exact ⟨advance _ (Nat.le_refl _) join (fun _ => Iff.rfl), fun _ => Nat.add_comm .., fun _ => Iff.rfl⟩
  | @step t ht ih =>
    obtain ⟨⟨j,r⟩,h,d⟩ := ih
    have px : (run A t).p = (run B t).p := congrArg Prod.fst j
    have dr : (run A t).d = (run B t).d := congrArg Prod.snd j
    have next : Here A (t+1) = Here B (t+1) := by
      simp only [Here,run,step,px,dr,r]
    have neq (q : Pt) : color A (t+1) q ≠ color B (t+1) q ↔ color A s q ≠ color B s q := by
      rw [color_step,color_step,px,← d q]
      split <;> simp
    refine ⟨advance (t+1) (Nat.le.step ht) next neq, ?_, neq⟩
    intro q
    rw [hits_step,hits_step,px]
    have := h q
    omega

theorem base_count (p : Pt) :
    1 ≤ (chart atlas p).length ∧ (chart atlas p).length ≤ 12 := by
  have h := (global_sound region_check p).size
  split at h <;> omega

theorem last_pass (p : Pt) (t : Nat) (h : (run seed t).hits p = (chart atlas p).length) :
    ∀ u ≥ t, (run seed u).p ≠ p := by
  intro u hu e
  obtain ⟨T,hT⟩ := correctness.eventually p
  have a := mono_hits seed p hu
  have b := mono_hits seed p (show u+1 ≤ max (u+1) T by omega)
  rw [hits_step, ite_eq_left e, hT (max (u+1) T) (by omega)] at b
  omega
end Sync
