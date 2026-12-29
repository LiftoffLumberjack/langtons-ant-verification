import OddWindow
import OddSound
import OddExitRun
import Conclusion
namespace Earlier.OddPatch
open Patch (Rows Visit seek seek_ok expand ev)
open Earlier.Segment
open Density.Highway (HighwayFrom fromList Echo)
set_option maxHeartbeats 4000000
variable {D : Route} {A : Rows} {j : Int} {m : Nat}

abbrev hw (n : Int) (t : Nat) := Density.Highway.run (fromList (OddSetup.added n ++ base)) t
abbrev idx (D : Route) (m : Nat) := OddSetup.xAt D.branch m
def endpoint (D : Route) (j : Int) (m : Nat) := offset D m + (valueH j D.T).toNat
def matchRef (s : HState) (p : Pt) (v : HState) := s.pos = p ∧ s.heading = v.heading ∧ s.read = v.read

theorem lookBack {lag t : Nat} {p : Pt} {test : Visit → Bool}
 (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
 (ht : (t:Int) + lag = valueH j D.T)
 (q : seek D.f A (Patch.axis 3) ((applyH (Patch.axis 3) D.X).shift p.1)
    ((applyH (Patch.axis 3) D.Y).shift p.2) (fun es =>
      es.any (fun e => decide (e.t.shift lag = applyH (Patch.axis 3) D.T) && test e))) :
   let s := hw (idx D m) (offset D m + t)
   s.pos = goAdd (ending D j) p ∧
   ∃ e : Visit, test e ∧ s.heading = Fast.compass (copyDir e.d) ∧ s.read = e.b := by
 have all := every good hj hm (final_ok good hj hm).clear
 have tr : Trace (board D m) (offset D m) (expand D.f A j) :=
   ⟨fun p => (all p).ch,fun p => (all p).pr⟩
 let r : Args := ⟨j-3,0,by omega,by decide⟩
 have ar : (Patch.axis 3).atP r = j := by simp [L.atP,Patch.axis,r]; omega
 obtain ⟨es,v,eq⟩ := seek_ok r q
 simp only [L.shift_ev,applyH_ev,ar] at eq
 simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
 obtain ⟨a,ha,atime,pred⟩ := v
 have evtime := congrArg (fun t : L => t.atP r) atime
 simp only [L.shift_ev,applyH_ev,ar] at evtime
 have m1 : ev r a ∈ expand D.f A j (goAdd (ending D j) p) := by
    simp only [goAdd,ending,eq]
    exact List.mem_map_of_mem ha
 have m2 : (ev r a).t = t := by change a.t.atP r = _;omega
 have fit := (tr.fits t m1 m2).matching tr m1 m2
 dsimp only [hw,idx]
 rw [← view_eq,← run_eq]
 exact ⟨fit.1.symm,a,pred,congrArg (fun d => Fast.compass (copyDir d)) fit.2.1.symm,
   (Earlier.Diagonal.same_read _ _).trans fit.2.2.symm⟩

theorem continuation (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
   (ok : exitOK D.branch D.heading D.mask) :
   ∀ i, matchRef (hw (idx D m) (endpoint D j m+i))
     (goAdd (ending D j) (ref D i).pos) (ref D i) := by
 have fin := final_ok good hj hm
 have all := every good hj hm fin.clear
 have tr : Trace (board D m) (offset D m) (expand D.f A j) :=
   ⟨fun p => (all p).ch,fun p => (all p).pr⟩
 have endpt := finish tr fin.backstep (fun p => (all p).lo)
 dsimp only at endpt
 intro i
 unfold matchRef
 rw [← endpt.1]
 apply (exit_run endpt.2.1 ok ?_).2 i
 intro p hp
 change ink (board D m (goAdd (run (board D m) _).p p)) ((run (board D m) _).hits (goAdd (run (board D m) _).p p)) = _
 rw [endpt.1,endpt.2.2]
 have dp : delta (goAdd (ending D j) p) (ending D j) = p := by
    apply Prod.ext <;> simp only [delta,goAdd] <;> omega
 have ge : -12 ≤ front D.branch (delta (goAdd (ending D j) p) (ending D j)) := by rw [dp];exact hp
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq]
 constructor
 · intro g
   have u := (all _).dark ge g
   rwa [dp] at u
 · intro g
   rw [white fin.clear ge]
   exact fin.mask p g
end Earlier.OddPatch
