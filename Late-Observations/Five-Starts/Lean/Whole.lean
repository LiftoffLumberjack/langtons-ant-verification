import Conclusion
import Ten
namespace Earlier.Readout

theorem all_covers (n : Int) (h : ∀ p : Pt, ∃ t : Nat, (run (seed n) t).p = p) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstTen n cut s) ∧
      ∀ s, FirstTen n cut s → ∀ tape : List Bool,
        Captured n cut tape.toArray → s 9 + 8 ≤ cut+tape.length →
          identifyTurns tape = some n :=
 ten n ((Diagonal.domain_eq n).mp ((Diagonal.complete n).2.2.1.mp h))

end Earlier.Readout
#print axioms Earlier.Readout.all_covers
