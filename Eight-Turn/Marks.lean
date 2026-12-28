import Test
namespace Ant
set_option maxHeartbeats 2000000
theorem sixteen (z : Int) (hz : 38 ≤ z) : (marks z).length = 16 ∧ (marks z).Nodup := by
 have h : base.Nodup := by decide
 have out (p : Pt) (hp : 9 < p.1) : p ∉ base := by
   have small : ∀ q ∈ base, q.1 ≤ 9 := by simp [base]
   intro hq
   exact Int.not_le.mpr hp (small p hq)
 have a := out (z-26,z+28) (by dsimp; omega)
 have b := out (z-25,z+30) (by dsimp; omega)
 have c := out (z-21,z+33) (by dsimp; omega)
 constructor
 · rfl
 · simp [marks,List.nodup_cons,h,a,b,c] <;> omega
end Ant
