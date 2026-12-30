import Laws
/-! If one trace is eventually an integer time shift of the other, their
equal-time meetings are precisely the autocorrelation of one highway.
The comparison remains on the same clock. -/
namespace Reunion
open AntSurgery ReunionGeometry
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

/-- Lag L means that the first ant at t+L agrees with the second at t.
Negative lags are allowed. Both observations are at nonnegative times. -/
def Lag (a b : World) (L : Int) : Prop :=
  ∃ T : Nat, ∀ t ≥ T, 0 ≤ (t : Int) + L ∧ pose a ((t : Int)+L).toNat = pose b t

def Shared (a b : World) := ∃ L, Lag a b L

private def checkLag (h : Drift) : Bool :=
  (List.range 104).all fun r =>
    let xs := candidates h r 0
    xs.eraseDups.all fun p =>
      let n := xs.count p
      decide (p.1 ≠ 0 ∨ n ≤ 9 ∨ (n = 14 ∧ (p.2.natAbs = 4 ∨ p.2.natAbs = 8)) ∨
              (n = 104 ∧ p.2 = 0))

private theorem checked (h : Drift) : checkLag h = true := by
  cases h <;> decide +kernel

private theorem special (h : Drift) : count h 0 0 (-4) = 14 ∧
    count h 0 0 4 = 14 ∧ count h 0 0 (-8) = 14 ∧ count h 0 0 8 = 14 := by
  cases h <;> decide +kernel

theorem lag_values (h : Drift) (L : Int) :
    let n := count h 0 0 (-L)
    (n ≤ 9 ∨ n = 14 ∨ n = 104) ∧
      (n = 14 ↔ L.natAbs = 4 ∨ L.natAbs = 8) ∧ (n = 104 ↔ L = 0) := by
  dsimp only
  have hz : count h 0 0 (-L) = 104 ↔ L = 0 := by
    rw [count_eq_104_iff h 0 0 _ (by decide)]
    omega
  have hs : L.natAbs = 4 ∨ L.natAbs = 8 → count h 0 0 (-L) = 14 := by
    intro hh
    obtain ⟨h1,h2,h3,h4⟩ := special h
    have hL : -L = -4 ∨ -L = 4 ∨ -L = -8 ∨ -L = 8 := by omega
    rcases hL with e | e | e | e <;> rw [e] <;> assumption
  refine ⟨?_,⟨?_,hs⟩,hz⟩
  all_goals
    have claim : 0 < count h 0 0 (-L) →
        count h 0 0 (-L) ≤ 9 ∨
        (count h 0 0 (-L) = 14 ∧ (L.natAbs = 4 ∨ L.natAbs = 8)) ∨
        (count h 0 0 (-L) = 104 ∧ -L = 0) := by
      rw [count_eq]
      intro hp
      have hr : phase (-L) ∈ List.range 104 := List.mem_range.mpr (by unfold phase; omega)
      have hm := List.mem_eraseDups.mpr (List.count_pos_iff.mp hp)
      have hc := List.all_eq_true.mp (checked h) _ hr
      have he := of_decide_eq_true (List.all_eq_true.mp hc _ hm)
      simpa only [ne_eq,not_true_eq_false,false_or,Int.natAbs_neg] using he
    omega

end Reunion
#print axioms Reunion.lag_values
