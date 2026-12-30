import Divergence
import Seventeen

/-! Transfer the sharp gap to any two traces with the certified terminal forms.
The hypotheses below are supplied by the separate single-square argument. -/
namespace ReunionGeometry

def meetings104 (a b : Int → Pose) (t : Int) : Nat :=
  (List.range 104).countP (fun i : Nat => decide (a (t+i) = b (t+i)))

theorem eventual_gap (a b : Int → Pose) (h j : Drift)
    (p B G q C F A D : Int)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : ∀ t ≥ A, a t = highway h p B G t)
    (hb : ∀ t ≥ D, b t = highway j q C F t) :
    ∃ T : Int, ∃ n : Nat, (∀ t ≥ T, meetings104 a b t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, a t = b t)) := by
  by_cases hd : h = j
  · subst j
    refine ⟨max A D, count h (q-p) (C-B) (F-G), ?_, ?_⟩
    · intro t ht
      rw [count_block h p B G q C F t]
      unfold meetings104
      apply List.countP_congr
      intro i _
      rw [ha (t+i) (by omega), hb (t+i) (by omega)]
    · have hr : -1 ≤ q-p ∧ q-p ≤ 1 := by omega
      by_cases he : q-p = 0 ∧ C-B = 0 ∧ F-G = 0
      · right
        refine ⟨(count_eq_104_iff h _ _ _ hr).mpr he, ?_⟩
        intro t ht
        rw [ha t (by omega), hb t (by omega), show q = p by omega,
          show C = B by omega, show F = G by omega]
      · exact Or.inl (count_le_seventeen h _ _ _ hr he)
  · obtain ⟨r, hr⟩ := different_drifts hd p B G q C F
    refine ⟨max (max A D) r, 0, ?_, Or.inl (by decide)⟩
    intro t ht
    unfold meetings104
    have miss (i : Nat) : a (t+i) ≠ b (t+i) := by
      rw [ha (t+i) (by omega), hb (t+i) (by omega)]
      exact hr (t+i) (by omega)
    simp [miss]

end ReunionGeometry
#print axioms ReunionGeometry.eventual_gap
