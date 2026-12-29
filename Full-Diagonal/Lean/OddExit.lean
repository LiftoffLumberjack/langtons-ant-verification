import OddStart
import HWExit
/-!
The far-field certificate must use the direction in which the wake
leaves the region disturbed by the initial 13-site walk. The two
southwest families have equal drift but require different projections.
-/
namespace Earlier.OddPatch
open OddSetup (Branch startBoard added)
open Density.Highway (HighwayFrom fromList ray radius shift)

def drift : Branch → Pt
 | .neA | .neB => (-2,2)
 | .swA | .swB => (-2,-2)
def front (b : Branch) (p : Pt) : Int :=
 match b with
 | .neA | .neB => p.2
 | .swA => -p.2
 | .swB => -p.1

def exitOK (b : Branch) (dir : Dir) (mask : List Pt) : Bool :=
 let u := template dir mask
 Density.Highway.check u 104 (drift b) (radius mask) &&
 (List.range 104).all fun i => decide (-12 ≤ front b (Density.Highway.run u i).pos)

theorem front_mono (b : Branch) (p : Pt) (k : Nat) :
    front b p ≤ front b (ray p (drift b) k) := by
 cases b <;> simp [front,drift,ray] <;> omega

theorem view_eq (x : Int) (t : Nat) :
    Fast.view (startBoard x) (Ant.run (startBoard x) t) =
       Density.Highway.run (fromList (added x ++ base)) t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [Ant.run, Fast.view_step, ih, Density.Highway.run]

theorem via_front {x : Int} {t : Nat} {b : Branch} {mask : List Pt} {dir : Dir}
    (hd : (run (startBoard x) t).d = dir) (ok : exitOK b dir mask)
    (colors : ∀ p : Pt, -12 ≤ front b p →
       ink (startBoard x (goAdd (run (startBoard x) t).p p))
         ((run (startBoard x) t).hits (goAdd (run (startBoard x) t).p p)) = decide (p ∈ mask)) :
    HighwayFrom (fromList (added x ++ base)) t := by
 simp only [exitOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
 obtain ⟨check,band⟩ := ok
 have bnd : Density.Highway.Bounded (template dir mask) (radius mask) :=
   ⟨(Density.Highway.fromList_bounded mask).here,(Density.Highway.fromList_bounded mask).black⟩
 have diag : Density.Highway.Diagonal (drift b) := by cases b <;> decide
 have cert := Density.Highway.check_sound bnd diag check
 apply Density.Highway.highway_of_certificate diag
 rw [← view_eq,← run_eq]
 apply cert.transport (a := (run (startBoard x) t).p)
 constructor
 · simp [template,copyState,Fast.view,shift]
 · simp only [template,copyState,Fast.view,hd]
 · rintro _ ⟨i,hi,k,rfl⟩
   let p := ray (Density.Highway.run (template dir mask) i).pos (drift b) k
   have hp : -12 ≤ front b p := Int.le_trans (band i hi) (front_mono b _ k)
   have eq : shift p (run (startBoard x) t).p = goAdd (run (startBoard x) t).p p := by
     simp only [shift,goAdd,Int.add_comm]
   change Ant.ink (startBoard x (shift p (run (startBoard x) t).p)) ((run (startBoard x) t).hits (shift p (run (startBoard x) t).p)) = decide (p ∈ mask)
   rw [eq,← ink_eq]
   exact colors p hp
end Earlier.OddPatch
