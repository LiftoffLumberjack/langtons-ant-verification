import Theorem
namespace Ant
set_option maxHeartbeats 2000000

/-- A periodic turn tail would here have to preserve the horizontal
    coordinate exactly, confining the entire walk to finitely many columns. -/
theorem Certified.aperiodic {z : Int} (g : Certified z) (hz : 38 ≤ z) (a P : Nat)
    (hp : 0 < P) : ∃ j, readAt (seed z) (a+j) ≠ readAt (seed z) (a+P+j) := by
 apply Classical.byContradiction
 intro h
 have same : Same (seed z) (seed z) a (a+P) :=
   fun j => Classical.byContradiction fun e => h ⟨j,e⟩
 obtain ⟨r,u,v,m⟩ := same.motion
 have cover := g.full
 obtain ⟨_,hF,l⟩ := g
 have c := constraint hz hz hF hF (fun p => (l p).rays)
   (fun p => (l p).rays) m
 have lo := c (-3) (Or.inl rfl)
 have hi := c (z-21) (Or.inr rfl)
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
 obtain ⟨t,ht⟩ := cover ((a:Int)+P+1,0)
 have h0 := bounded t
 rw [ht] at h0
 simp only at h0
 omega
/-- Equality of infinite continuations determines both parameters,
    including the times at which the continuations were cut. -/
theorem rigid {z z' : Int} (g : Certified z) (g' : Certified z')
    (hz : 38 ≤ z) (hz' : 38 ≤ z')
    {a b : Nat} (e : Same (seed z) (seed z') a b) : z = z' ∧ a = b := by
 have he := g.unique g' hz hz' e
 subst z'
 refine ⟨rfl,?_⟩
 by_cases ab : a < b
 · obtain ⟨j,hj⟩ := g.aperiodic hz a (b-a) (by omega)
   rw [show a+(b-a) = b by omega] at hj
   exact False.elim (hj (e j))
 by_cases ba : b < a
 · obtain ⟨j,hj⟩ := g.aperiodic hz b (a-b) (by omega)
   rw [show b+(a-b) = a by omega] at hj
   exact False.elim (hj (e j).symm)
 omega
end Ant

