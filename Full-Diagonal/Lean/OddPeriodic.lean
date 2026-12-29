import OddLookBack
import OddTiming
namespace Earlier.OddPatch
open Patch (Rows Visit)
open Density.Highway (HighwayFrom fromList Echo)
set_option maxHeartbeats 4000000
variable {D : Route} {A : Rows} {j : Int} {m : Nat}

theorem decide_and (a b : Prop) [Decidable a] [Decidable b] :
   decide (a ∧ b) = (decide a && decide b) := by
 apply Bool.eq_iff_iff.mpr
 simp

def onset (D : Route) (j : Int) (m : Nat) := endpoint D j m - (104*blocks D)

theorem lower (q : onsetTest D A) (hj : 3 ≤ j) : (104*blocks D+1) ≤ valueH j D.T := by
 let r : Args := ⟨j-3,0,by omega,by decide⟩
 have ar : (Patch.axis 3).atP r = j := by simp [L.atP,Patch.axis,r]; omega
 simp only [onsetTest,Bool.and_eq_true] at q
 have a := L.above_ev _ r _ q.1.1
 rwa [applyH_ev,ar] at a

theorem phase (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (ok : exitOK D.branch D.heading D.mask) (q : onsetTest D A)
    {k i : Nat} (hk : k ≤ blocks D) (hi : i < 104) :
    matchRef (hw (idx D m) (onset D j m + 104*k + i))
     (goAdd (ending D j) (behind D i k)) (ref D i) := by
 have big := lower q hj
 by_cases l : k=blocks D
 · subst k
   have t : onset D j m + 104*blocks D = endpoint D j m := by unfold onset endpoint;omega
   have p : behind D i (blocks D) = (ref D i).pos := by simp [behind]
   rw [t,p]
   exact continuation good hj hm ok i
 simp only [onsetTest,Bool.and_eq_true,List.all_eq_true,List.mem_range] at q
 have lq := q.2 i hi k (by omega)
 let t := (valueH j D.T).toNat-(104*blocks D)+104*k+i
 have xt : (t:Int)+(((104*blocks D)-(104*k+i):Nat):Int) = valueH j D.T := by unfold t;omega
 have e : onset D j m + 104*k+i = offset D m + t := by unfold onset endpoint t;omega
 rw [e]
 let pred : Visit → Bool := fun a =>
   decide (Fast.compass (copyDir a.d) = (ref D i).heading ∧ a.b = (ref D i).read)
 have g := lookBack (test:=pred) (p:=behind D i k) good hj hm xt (by
   simpa only [look,pred,decide_and] using lq)
 obtain ⟨pos,a,hp,hd,hc⟩ := g
 simp only [pred,decide_eq_true_eq] at hp
 exact ⟨pos,hd.trans hp.1,hc.trans hp.2⟩

theorem mismatch_before (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (ok : exitOK D.branch D.heading D.mask) (q : onsetTest D A) :
    (hw (idx D m) (onset D j m-1)).read ≠ (hw (idx D m) (onset D j m-1+104)).read := by
 have big := lower q hj
 have step := phase (i:=103) (k:=0) good hj hm ok q (Nat.zero_le _) (by decide)
 let t := (valueH j D.T).toNat-(104*blocks D+1)
 have xt : (t:Int)+(((104*blocks D+1):Nat):Int) = valueH j D.T := by unfold t;omega
 have f : onset D j m - 1 + 104 = onset D j m + 104*0 + 103 := by unfold onset endpoint;omega
 have s : onset D j m - 1 = offset D m + t := by unfold onset endpoint t;omega
 rw [f,step.2.2,s]
 simp only [onsetTest,Bool.and_eq_true] at q
 let pred : Visit → Bool := fun a => decide (a.b ≠ (ref D 103).read)
 have g := lookBack (test:=pred) (p:=back (behind D 0 0) D.heading) good hj hm xt (by
   simpa only [mismatch,pred,decide_and] using q.1.2)
 obtain ⟨_,a,hp,_,hc⟩ := g
 rw [hc]
 exact of_decide_eq_true hp

theorem echo_after (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (ok : exitOK D.branch D.heading D.mask) (i : Nat) :
    Echo (drift D.branch) (hw (idx D m) (endpoint D j m+i)) (hw (idx D m) (endpoint D j m+i+104)) := by
 have next := continuation good hj hm ok
 have a := next i
 have b := next (i+104)
 have diag : Density.Highway.Diagonal (drift D.branch) := by cases D.branch <;> decide
 simp only [exitOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 have bounded : Density.Highway.Bounded (template D.heading D.mask) (Density.Highway.radius D.mask) :=
   ⟨(Density.Highway.fromList_bounded D.mask).here,(Density.Highway.fromList_bounded D.mask).black⟩
 have w : Echo (drift D.branch) (ref D i) (ref D (i+104)) :=
    (Density.Highway.check_sound bounded diag ok.1).repeats i
 rw [Nat.add_assoc]
 refine ⟨?_,b.2.1.trans (w.heading.trans a.2.1.symm),b.2.2.trans (w.color.trans a.2.2.symm)⟩
 rw [a.1,b.1,w.pos]
 simp only [goAdd,Density.Highway.shift,Int.add_assoc]

theorem tailShift (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (ok : exitOK D.branch D.heading D.mask) (q : onsetTest D A) :
    OddTiming.byShift (idx D m) (onset D j m) (drift D.branch) := by
 refine ⟨?_,?_⟩
 · cases D.branch <;> decide
 intro t ht
 change Echo (drift D.branch) (hw (idx D m) t) (hw (idx D m) (t+104))
 by_cases he : endpoint D j m ≤ t
 · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
   exact echo_after good hj hm ok i
 let k := (t-onset D j m)/104
 let i := (t-onset D j m)%104
 have hk : k < blocks D := by unfold k;unfold onset at *;omega
 have hi : i < 104 := by unfold i;omega
 have a := phase (k:=k) good hj hm ok q (by omega) hi
 have b := phase (k:=k+1) good hj hm ok q (by omega) hi
 have e : onset D j m + 104*k+i=t := by unfold k i; omega
 have e' : onset D j m + 104*(k+1)+i=t+104 := by omega
 rw [e] at a
 rw [e'] at b
 refine ⟨?_,b.2.1.trans a.2.1.symm,b.2.2.trans a.2.2.symm⟩
 rw [a.1,b.1]
 apply Prod.ext <;> simp only [goAdd,Density.Highway.shift,behind,Int.natCast_add,Int.natCast_one,
   Int.sub_mul,Int.add_mul,Int.one_mul] <;> omega
end Earlier.OddPatch
