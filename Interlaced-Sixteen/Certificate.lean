import Refinements
import CheckEvenA
import CheckEvenB
import CheckOddA
import CheckOddB
namespace Ant

theorem join_checks {f : Nat → Bool}
    (a : [0,1,2,3,4,5,6,7,8,9].all f) (b : [10,11,12,13,14].all f) :
    (List.range 15).all f = true := by
 rw [show List.range 15 = [0,1,2,3,4,5,6,7,8,9] ++ [10,11,12,13,14] by decide,
     List.all_append,a,b]
 rfl

theorem even_verified : Good Even.atlas 0 :=
 ⟨join_checks Even.chunkA Even.chunkB, (Bool.and_eq_true_iff.mp Even.initial).1⟩
theorem odd_verified : Good Odd.atlas (-2) :=
 ⟨join_checks Odd.chunkA Odd.chunkB, (Bool.and_eq_true_iff.mp Odd.initial).1⟩

theorem checked (i : Nat) : Certified (param i) ∧ Sharp (param i) := by
 obtain ⟨z,hz,h|h⟩ := phase i
 · rw [h]
   exact ⟨even_verified.certified hz,
     even_verified.sharp (Bool.and_eq_true_iff.mp Even.initial).2 hz⟩
 · rw [h]
   exact ⟨odd_verified.certified hz,
     odd_verified.sharp (Bool.and_eq_true_iff.mp Odd.initial).2 hz⟩
end Ant
