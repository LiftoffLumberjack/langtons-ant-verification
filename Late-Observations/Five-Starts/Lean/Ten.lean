import Nonnegative
import Negative
import Recording

/-!
The domain consists of the nonnegative indices and the seven earlier
covering placements. The additional classification bridge in Whole.lean
replaces that arithmetic assumption with coverage of the actual plane.
-/
namespace Earlier.Readout

theorem solved (n : Int) (h : Mark.domain n) : Solved n := by
 rcases h with small|large
 · exact negative small
 · simpa only [Int.toNat_of_nonneg large] using nonnegative n.toNat

theorem ten (n : Int) (h : Mark.domain n) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstTen n cut s) ∧
      ∀ s, FirstTen n cut s → ∀ tape : List Bool,
        Captured n cut tape.toArray → s 9 + 8 ≤ cut+tape.length →
          identifyTurns tape = some n :=
 tape_correct (solved n h)

theorem finite_record (n : Int) (h : Mark.domain n) :
    ∃ N : Nat, ∀ cut ≥ N, ∃ L : Nat, ∀ len ≥ L,
      identifyTurns (record n cut len) = some n :=
 recording_correct (solved n h)

theorem exceptional :
    ∃ N : Nat, ∀ cut ≥ N, ∃ L : Nat, ∀ len ≥ L,
      identifyTurns (record (-4) cut len) = some (-4) :=
 recording_correct four

end Earlier.Readout
#print axioms Earlier.Readout.ten
#print axioms Earlier.Readout.finite_record
#print axioms Earlier.Readout.exceptional
