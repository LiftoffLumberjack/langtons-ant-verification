import Conclusion
import OddStart
namespace Earlier.OddSetup
open Diagonal (atX)
open Branch
open Thirteen (arg)

def Escapes (x : Int) := ∃ T, Density.Highway.HighwayFrom (Density.Highway.fromList (added x ++ base)) T

theorem missed {x : Int} (e : Escapes x) :
    ¬ (∀ p : Pt, ∃ t : Nat, (run (atX x) t).p = p) := by
 have eq (t : Nat) : Fast.view (atX x) (Ant.run (atX x) t) =
     Density.Highway.run (Density.Highway.fromList (added x ++ base)) t := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Ant.run,Fast.view_step,ih,Density.Highway.run]
 obtain ⟨t,g⟩ := e
 intro cover
 apply g.not_cover
 intro p
 obtain ⟨u,h⟩ := cover p
 refine ⟨u,?_⟩
 rw [← eq,← run_eq]
 exact h

theorem reduceClassification
    (middle : ∀ i : Nat, i < 214 → Escapes (-253+2*(i:Int)))
    (tails : ∀ b : Branch, ∀ h : Nat, Escapes (xAt b h))
    (x : Int) :
    (∀ p : Pt, ∃ t : Nat, (run (atX x) t).p = p) ↔
      x%2=0 ∧ (12 ≤ x ∨ (-24 ≤ x ∧ x ≤ -14) ∨ x = 4) := by
 by_cases he : x%2 = 0
 · rw [Diagonal.even_anchors x he]
   exact (and_iff_right he).symm
 have esc : Escapes x := by
   by_cases hi : 175 ≤ x
   · let h := ((x-175)/4).toNat
     by_cases a : x%4=3
     · rw [show x=xAt neA h by simp [xAt,anchor,L.atP,arg,h];omega]; exact tails _ _
     · rw [show x=xAt neB h by simp [xAt,anchor,L.atP,arg,h];omega]; exact tails _ _
   by_cases lo : x ≤ -255
   · let h := ((-255-x)/4).toNat
     by_cases a : x%4=1
     · rw [show x=xAt swA h by simp [xAt,anchor,L.atP,arg,h];omega]; exact tails _ _
     · rw [show x=xAt swB h by simp [xAt,anchor,L.atP,arg,h];omega]; exact tails _ _
   let i := ((x+253)/2).toNat
   rw [show x= -253+2*(i:Int) by unfold i;omega]
   exact middle i (by unfold i;omega)
 exact iff_of_false (missed esc) (fun h => he h.1)
end Earlier.OddSetup
#print axioms Earlier.OddSetup.firstContact
#print axioms Earlier.OddSetup.reduceClassification
#check Earlier.OddSetup.firstContact
#check Earlier.OddSetup.reduceClassification
