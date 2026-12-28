import Timing
import Family

namespace Ant
theorem first_all (i : Nat) : First (param i) := by
 obtain ⟨z,hz,h|h⟩ := phase i
 · rw [h]
   exact even_verified.first timingEven hz
 · rw [h]
   exact odd_verified.first timingOdd hz

/-- An exact common prefix, with time zero the first turn. -/
theorem first_disagreement (i j : Nat) (lt : i < j) :
    (∀ t < firstTime i, readAt (seed (param i)) t = readAt (seed (param j)) t) ∧
    run (seed (param i)) (firstTime i) = run (seed (param j)) (firstTime i) ∧
    (run (seed (param i)) (firstTime i)).p = (12+2*(i:Int),66+2*(i:Int)) ∧
    (run (seed (param i)) (firstTime i)).d = Dir.n ∧
    readAt (seed (param i)) (firstTime i) = true ∧
    readAt (seed (param j)) (firstTime i) = false := by
 have a := first_all i
 have b := first_all j
 have h := firstTime_strict i j lt
 refine ⟨fun t ht => (a.read t ht).trans (b.read t (Nat.lt_trans ht h)).symm,
    (a.track _ (Nat.le_refl _)).trans (b.track _ (Nat.le_of_lt h)).symm,
    a.2.1.trans ?_,a.2.2.1,a.2.2.2,(b.read _ h).trans (a.baseRight (by unfold param; omega))⟩
 simp only [Prod.mk.injEq,param]
 constructor <;> omega

theorem original_twin :
    firstTime 9 = 120868 ∧ firstTime 10 = 126536 := by decide
end Ant
