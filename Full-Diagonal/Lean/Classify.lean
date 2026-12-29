import FullDiagonal
/-!
An executable query. None means coverage. Otherwise return the exact
first highway time in completed moves and the displacement per block.
-/
namespace Earlier.FullDiagonal
set_option maxHeartbeats 3000000
def classify (x : Int) : Option (Nat × Pt) :=
 if x%2=0 ∧ (12 ≤ x ∨ -24 ≤ x ∧ x ≤ -14 ∨ x = 4) then none
 else some ((first x).toNat,direction x)

theorem classify_correct (x : Int) :
    (classify x = none ↔ covers x) ∧
    ∀ t d, classify x = some (t,d) →
      ¬covers x ∧ OddTiming.Exact x (t:Int) d ∧
      (∀ U P : Nat, 0 < P → (OddTiming.turns x U P ↔ t ≤ U ∧ 104 ∣ P)) := by
 have win : covers x ↔ x%2=0 ∧ (12 ≤ x ∨ -24 ≤ x ∧ x ≤ -14 ∨ x = 4) := OddSetup.coverage x
 unfold classify
 split
 next h =>
   refine ⟨iff_of_true rfl (win.mpr h),?_⟩
   intro t d eq
   contradiction
 next h =>
   have e := mt win.mp h
   refine ⟨iff_of_false (fun k => by contradiction) e,?_⟩
   intro t d eq
   have same := Option.some.inj eq
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
   have a := timing x e
   refine ⟨e,?_,?_⟩
   · rw [Int.toNat_of_nonneg (Int.le_of_lt a.1)]
     exact a
   · intro U P hp
     rw [periods x U P hp,and_iff_right e,Int.toNat_le]

theorem consecutive (k : Nat) :
    covers (12+2*(k:Int)) ∧ ¬covers (13+2*(k:Int)) := by
 unfold covers
 rw [OddSetup.coverage,OddSetup.coverage]
 omega
end Earlier.FullDiagonal
#check Earlier.FullDiagonal.classify_correct
#print axioms Earlier.FullDiagonal.classify_correct
#print axioms Earlier.FullDiagonal.consecutive
