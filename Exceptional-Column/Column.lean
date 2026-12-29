import ColClassification
import ColAll
import FnResult
/-!
Complete classification on the column x = -5. There are no restrictions on y.
The board is membership in the list of marks, so duplicate entries denote
one black site. Read time t follows t completed moves.
-/
namespace Earlier.Column

theorem complete (y : Int) : IsClassified y :=
 assemble finite_escape all_tails y

theorem coverage (y : Int) :
    (∀ p : Pt, ∃ t : Nat, (run (board y) t).p = p) ↔ y = 10 ∨ y = 22 ∨ y = 38 :=
 (complete y).1

theorem highway_cases (y : Int) :
    highway y ↔ y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38 :=
 (complete y).2.1

theorem exact_periods (y : Int) (P : Nat) (hp : 0 < P) :
   (∃ T, turns y T P) ↔ (y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38) ∧ 104 ∣ P :=
 (complete y).2.2.2 P hp

theorem visits {y : Int} (h : Covers y) : VisitBounds y :=
 (complete y).2.2.1 h

theorem classify_correct (y : Int) :
    (covers? y = true ↔ Covers y) ∧ (covers? y = false ↔ highway y) := by
 rw [(complete y).1,(complete y).2.1]
 simp [covers?]

/-- The complete coverage statement with the initial black sites written out. -/
theorem explicit_column (y : Int) :
    let B : Board := fun p => decide (p ∈
      [(-5,y),(-4,y+2),(0,y+5),(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),
       (-8,-7),(-7,-8),(-6,-7),(-6,-6),(4,1),(-4,8),(2,9),(-2,8)])
    (∀ p : Pt, ∃ t : Nat, (run B t).p = p) ↔ y = 10 ∨ y = 22 ∨ y = 38 :=
 coverage y
end Earlier.Column
