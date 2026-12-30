import Laws

/-!
The pair theorem implies an eventual frequency gap for simultaneous meetings
of any nonempty finite collection. Each board evolves independently.
-/
namespace Reunion
open AntSurgery
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def window (f : Nat → Bool) (t : Nat) : Nat :=
  (List.range 104).countP fun i => f (t+i)

/-- Two consecutive windows have identical counts exactly when the outgoing
and incoming observations agree. -/
theorem slide (f : Nat → Bool) (t : Nat) :
    window f t = window f (t+1) ↔ f (t+104) = f t := by
  unfold window
  conv => lhs; lhs; arg 2; rw [show 104 = 103+1 from rfl, List.range_succ_eq_map]
  conv => lhs; rhs; arg 2; rw [show 104 = 103+1 from rfl, List.range_succ]
  rw [List.countP_cons, List.countP_map, List.countP_append, List.countP_singleton]
  have mid : (List.range 103).countP ((fun i => f (t+i)) ∘ Nat.succ) =
      (List.range 103).countP (fun i => f (t+1+i)) := by
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply]
    rw [show t+i.succ = t+1+i by omega]
  rw [mid,show t+1+103=t+104 by omega,Nat.add_zero]
  cases h : f t <;> cases j : f (t+104) <;> simp

def joint (a : World) (bs : List World) (t : Nat) : Bool :=
  bs.all fun b => decide (pose a t = pose b t)

private theorem subwindow (f g : Nat → Bool) (h : ∀ t, f t = true → g t = true)
    (t : Nat) : window f t ≤ window g t := by
  unfold window
  generalize List.range 104 = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.countP_cons,List.countP_cons]
    have := h (t+i)
    cases hf : f (t+i) <;> cases hg : g (t+i) <;> simp_all <;> omega

theorem joint_structure (a : World) (ha : Highway a)
    (bs : List World) (hb : ∀ b ∈ bs, Highway b) :
    ∃ T : Nat, (∀ t ≥ T, joint a bs (t+104) = joint a bs t) ∧
      ((∀ t ≥ T, window (joint a bs) t ≤ 17) ∨ (∀ t ≥ T, joint a bs t = true)) := by
  induction bs with
  | nil => exact ⟨0, fun _ _ => by simp [joint], Or.inr (fun _ _ => by simp [joint])⟩
  | cons b bs ih =>
    obtain ⟨T,per,h⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    obtain ⟨U,n,st,gap⟩ := highway_gap a b ha (hb b (by simp))
    let eqb := fun i => decide (pose a i = pose b i)
    have est (t : Nat) (h : t ≥ U) : window eqb t = n := st t h
    have eq (t : Nat) : joint a (b :: bs) t = (eqb t && joint a bs t) := rfl
    refine ⟨max T U, ?_, ?_⟩
    · intro t ht
      have hp := (slide eqb t).mp ((est t (by omega)).trans (est _ (by omega)).symm)
      rw [eq,eq,hp,per _ (by omega)]
    · rcases gap with small | ⟨_,full⟩
      · left
        intro t ht
        have le := subwindow (joint a (b :: bs)) eqb
          (fun i hi => by rw [eq, Bool.and_eq_true] at hi; exact hi.1) t
        rw [est t (by omega)] at le
        exact Nat.le_trans le small
      · rcases h with low | high
        · left
          intro t ht
          have le := subwindow (joint a (b :: bs)) (joint a bs)
            (fun i hi => by rw [eq, Bool.and_eq_true] at hi; exact hi.2) t
          exact Nat.le_trans le (low t (by omega))
        · right
          intro t ht
          rw [eq,high t (by omega)]
          simp [eqb,full t (by omega)]

theorem finite_gap (a : World) (ha : Highway a) (bs : List World)
    (hb : ∀ b ∈ bs, Highway b) :
    ∃ T n : Nat, (∀ t ≥ T, window (joint a bs) t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, ∀ b ∈ bs, pose a t = pose b t)) := by
  obtain ⟨T,per,low | full⟩ := joint_structure a ha bs hb
  · refine ⟨T,window (joint a bs) T,?_,Or.inl (low T (Nat.le_refl _))⟩
    intro t ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => rfl
    | succ k ih => exact ((slide _ _).mpr (per (T+k) (by omega))).symm.trans (ih (by omega))
  · refine ⟨T,104,?_, Or.inr ⟨rfl,?_⟩⟩
    · intro t ht
      apply Eq.trans _ (List.length_range (n:=104))
      apply List.countP_eq_length.mpr
      exact fun i _ => full (t+i) (by omega)
    · intro t ht b h
      exact of_decide_eq_true (List.all_eq_true.mp (full t ht) b h)

end Reunion
#print axioms Reunion.finite_gap
