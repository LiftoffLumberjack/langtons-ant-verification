import Rows
import ColFold
namespace Earlier.Column
open Patch
open Earlier.Segment

def expand (f : Layout) (A : Rows) (h : Int) (p : Pt) : List E :=
 let (k,z) := addr f h p.1 p.2
 match A[k]? with
 | none => []
 | some w =>
    if validZ w.moving h z && decide (lin h z w.x = p.1 ∧ lin h z w.y = p.2)
    then w.visits.map (atHZ h z) else []

def lookup (f : Layout) (A : Rows) (h x y : L) : Option (List Visit) :=
 match locate f h x y with
 | none => none
 | some (k,z) => match A[k]? with
  | none => none
  | some w =>
   if okZ w.moving h z && decide (substL h z w.x = x ∧ substL h z w.y = y)
   then some (w.visits.map (sub h z)) else none


theorem expand_spec {f : Layout} {A : Rows} {h : Int} {p : Pt} (hh : 3 ≤ h)
 {fn : Block → L → L → Bool} (all : A.toList.all (fun e => domains e.2.moving (fn e.2))) :
 expand f A h p = [] ∨ ∃ (w : Block) (a b : L) (r : Args),
    fn w a b ∧ a.atP r = h ∧ (substL a b w.x).atP r = p.1 ∧
    (substL a b w.y).atP r = p.2 ∧ expand f A h p = (w.visits.map (sub a b)).map (ev r) := by
 unfold expand
 dsimp only
 split
 · exact Or.inl rfl
 next w hw =>
   split
   next hgood =>
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hgood
     have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hw
     have t := List.all_eq_true.mp all _ mem
     obtain ⟨a,b,r,pass,ah,bz⟩ := domains_ok (f:=fn w) t hh hgood.1
     exact Or.inr ⟨w,a,b,r,pass,ah,by rw [subst_ev,ah,bz];exact hgood.2.1,
       by rw [subst_ev,ah,bz];exact hgood.2.2,by rw [map_ev,ah,bz]⟩
   · exact Or.inl rfl

def seek (f : Layout) (A : Rows) (h x y : L) (goal : List Visit → Bool) :=
 match lookup f A h x y with
 | some es => goal es
 | none => false

end Earlier.Column
