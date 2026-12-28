import Test
namespace Ant
set_option maxHeartbeats 2000000
theorem sixteen (z : Int) (hz : 14 ≤ z) : (marks z).length = 16 ∧ (marks z).Nodup := by
 have h : base.Nodup := by decide
 have out (p : Pt) (hp : 9 < p.1) : p ∉ base := by
   have small : ∀ q ∈ base, q.1 ≤ 9 := by simp [base]
   intro hq
   exact Int.not_le.mpr hp (small p hq)
 have a := out (4*z-26,4*z+28) (by dsimp; omega)
 have b := out (4*z-25,4*z+30) (by dsimp; omega)
 have c := out (4*z-21,4*z+33) (by dsimp; omega)
 constructor
 · rfl
 · simp [marks,List.nodup_cons,h,a,b,c] <;> omega
end Ant
