import Refinements
import Certificate

/-!
# Infinitely many distinct plane-covering walks from sixteen initial marks

Payden Miller initiated the project. OpenAI Codex developed the construction,
formalization, data and text.
Lean 4.19.0, Std. The two computations in Certificate use native_decide.
-/
namespace Ant

theorem verified : Good atlas := by
  refine ⟨certificate,?_⟩
  simpa only [Bool.and_eq_true,Z] using first

/-- The larger family, with X = 31 + 4i and Y = 82 + 4i. -/
theorem all_parameters : Family (fun i : Nat => marks (14 + (i : Int))) :=
 verified.family _ (by intro i; omega) (by intro i j h; omega)

/-- The original construction, with X = 63 + 64j and Y = 114 + 64j. -/
def original (j : Nat) : List Pt :=
 let X : Int := 63 + 64*(j:Int)
 let Y : Int := 114 + 64*(j:Int)
 [(X-1,Y+2),(X,Y+4),(X+4,Y+7)] ++ base

theorem original_eq : original = fun j : Nat => marks (22 + 16*(j:Int)) := by
 funext j
 have a : 63+64*(j:Int)-1 = 4*(22+16*(j:Int))-26 := by omega
 have b : 114+64*(j:Int)+2 = 4*(22+16*(j:Int))+28 := by omega
 have c : 63+64*(j:Int) = 4*(22+16*(j:Int))-25 := by omega
 have d : 114+64*(j:Int)+4 = 4*(22+16*(j:Int))+30 := by omega
 have e : 63+64*(j:Int)+4 = 4*(22+16*(j:Int))-21 := by omega
 have f : 114+64*(j:Int)+7 = 4*(22+16*(j:Int))+33 := by omega
 unfold original marks
 dsimp only
 rw [a,b,d,e,f,c]

theorem infinite_family : Family original := by
 rw [original_eq]
 exact verified.family _ (by intro j; omega) (by intro i j h; omega)

theorem statement :
    (∀ i : Nat, (original i).length = 16 ∧ (original i).Nodup ∧
      ∀ p : Pt, ∃ t : Nat, (run (fun q => decide (q ∈ original i)) t).p = p) ∧
    (∀ i j : Nat, i ≠ j → ∀ a b : Nat, ∃ k : Nat,
        readAt (fun q => decide (q ∈ original i)) (a+k) ≠
        readAt (fun q => decide (q ∈ original j)) (b+k)) := by
 refine ⟨?_,infinite_family.2⟩
 intro i
 have h := infinite_family.1 i
 exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem no_period (j a P : Nat) (hp : 0 < P) : ∃ k,
    readAt (fun q => decide (q ∈ original j)) (a+k) ≠
    readAt (fun q => decide (q ∈ original j)) (a+P+k) := by
 rw [original_eq]
 exact verified.aperiodic (z:=22+16*(j:Int)) (by omega) a P hp

theorem attained (z : Int) (hz : 14 ≤ z) :
    (∃ t, ∀ s ≥ t, (run (seed z) s).hits (-2,2) = 1) ∧
    (∃ t, ∀ s ≥ t, (run (seed z) s).hits (-1,-4) = 12) := by
 have w := witnesses
 simp only [Bool.and_eq_true] at w
 exact ⟨witness_ok w.1 verified hz,witness_ok w.2 verified hz⟩

theorem rigid_tails (i j a b : Nat)
    (e : Same (seed (14+(i:Int))) (seed (14+(j:Int))) a b) :
    i = j ∧ a = b := by
 have h := rigid verified (z:=14+(i:Int)) (z':=14+(j:Int)) (by omega) (by omega) e
 omega

theorem many_in_box (m : Nat) :
    Family denseFamily ∧ ∀ i < m, FitsBox (85+4*(m:Int)) (denseFamily i) :=
 ⟨all_parameters,within_box m⟩

#print axioms attained
#print axioms rigid_tails
#print axioms many_in_box
#print axioms no_period
#print axioms Good.family
#print axioms identify
#print axioms all_parameters
#print axioms infinite_family
#print axioms statement
end Ant
