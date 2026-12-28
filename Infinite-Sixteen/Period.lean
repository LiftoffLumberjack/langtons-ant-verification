import Theorem
namespace Ant
set_option maxHeartbeats 2000000

/-- A periodic turn tail would here have to preserve the horizontal
    coordinate exactly, confining the entire walk to finitely many columns. -/
theorem Good.aperiodic {A : Atlas} (g : Good A) {z : Int} (hz : 14 ≤ z) (a P : Nat)
    (hp : 0 < P) : ∃ j, readAt (seed z) (a+j) ≠ readAt (seed z) (a+P+j) := by
 apply Classical.byContradiction
 intro h
 have same : Same (seed z) (seed z) a (a+P) :=
   fun j => Classical.byContradiction fun e => h ⟨j,e⟩
 obtain ⟨r,u,v,m⟩ := same.motion
 have c := constraint hz hz (g.valid hz) (g.valid hz) (fun p => (g.localAt hz p).rays)
   (fun p => (g.localAt hz p).rays) m
 have lo := c (-3) (Or.inl rfl)
 have hi := c (4*z-21) (Or.inr rfl)
 have nh : r = Dir.n ∧ u = 0 := by
   cases r <;> simp only [Band] at lo hi <;> first | omega | exact ⟨rfl,by omega⟩
 obtain ⟨rfl,rfl⟩ := nh
 have bounded (t : Nat) : (run (seed z) t).p.1 ≤ (a:Int)+P := by
   induction t using Nat.strongRecOn with
   | ind t ih =>
     by_cases ht : t < a+P
     · have h0 := bounds (seed z) t; unfold Outside at h0; omega
     · let j := t - (a+P)
       have eq : a+P+j = t := by unfold j; omega
       have e := congrArg Prod.fst (m j)
       simp only [move,Int.zero_add,eq] at e
       rw [← e]
       exact ih (a+j) (by omega)
 obtain ⟨t,ht⟩ := g.full hz ((a:Int)+P+1,0)
 have h0 := bounded t
 rw [ht] at h0
 simp only at h0
 omega
end Ant
