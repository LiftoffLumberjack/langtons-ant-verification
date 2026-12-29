import ColAddress
import ColLookup
namespace Earlier.Column
open Patch
theorem seek_ok {f : Layout} {A : Rows} {h x y : L} {goal : List Visit → Bool} (r : Args)
 (g : seek f A h x y goal) :
 ∃ es, goal es ∧ expand f A (h.atP r) (x.atP r,y.atP r) = es.map (ev r) := by
 unfold seek lookup at g
 cases l : locate f h x y with
 | none => simp [l] at g
 | some kz =>
   obtain ⟨k,z⟩ := kz
   cases a : A[k]? with
   | none => simp [l,a] at g
   | some w =>
     by_cases eq : (okZ w.moving h z && decide (substL h z w.x = x ∧ substL h z w.y = y)) = true
     · refine ⟨w.visits.map (sub h z),by simpa only [l,a,eq,if_true] using g,?_⟩
       simp only [Bool.and_eq_true,decide_eq_true_eq] at eq
       have ix := congrArg (fun t : L => t.atP r) eq.2.1
       have iy := congrArg (fun t : L => t.atP r) eq.2.2
       simp only [subst_ev] at ix iy
       simp only [expand,locate_ok r l,a,okZ_eval r eq.1,ix,iy,and_self,decide_true,Bool.true_and,if_true,map_ev]
     · simp only [l,a,if_neg eq] at g
       contradiction
end Earlier.Column
