import Witness
import InverseEven
import InverseOdd
import InverseEarliereven
import InverseEarlierodd
import InverseIsolated
import Limit
import NoUniform
import Whole

/-!
Four consecutive gaps between starts of RLRLRRLL, measured anywhere
after a board-dependent transient, suffice to recover both the board
and the absolute time of the first occurrence. Three gaps cannot even
identify the board. The raw-turn decoder subtracts the first offset to
obtain the time at which the tape began.
-/
namespace Earlier.Readout
set_option maxHeartbeats 5000000

theorem inverse : Formula decode4 := by
 intro l u k i hi
 have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
   have bound : width l ≤ 6 := by cases l <;> decide
   omega
 cases l
 · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
   · exact inv_even_0 u k
   · exact inv_even_1 u k
   · exact inv_even_2 u k
   · exact inv_even_3 u k
   · exact inv_even_4 u k
   · exact inv_even_5 u k
 · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
   · exact inv_odd_0 u k
   · exact inv_odd_1 u k
   · exact inv_odd_2 u k
   · exact inv_odd_3 u k
   · exact inv_odd_4 u k
   · exact inv_odd_5 u k
 · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
   · exact inv_earlierEven_0 u k
   · exact inv_earlierEven_1 u k
   · exact inv_earlierEven_2 u k
   · exact inv_earlierEven_3 u k
   · exact inv_earlierEven_4 u k
   · exact inv_earlierEven_5 u k
 · rcases h with rfl|rfl|rfl|rfl|rfl|rfl
   · exact inv_earlierOdd_0 u k
   · exact inv_earlierOdd_1 u k
   · exact inv_earlierOdd_2 u k
   · exact inv_earlierOdd_3 u k
   · exact inv_earlierOdd_4 u k
   · exact inv_earlierOdd_5 u k
 · have h4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simp only [width] at hi;omega
   rcases h4 with rfl|rfl|rfl|rfl
   · exact inv_isolated_0 u k
   · exact inv_isolated_1 u k
   · exact inv_isolated_2 u k
   · exact inv_isolated_3 u k

theorem solvedFive (n : Int) (h : Mark.domain n) : SolvedFive n decode4 :=
 recover_any inverse n h

theorem four_gaps (n : Int) (h : Mark.domain n) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstFive n cut s) ∧ ∀ s, FirstFive n cut s →
       decode4 ((s 1:Int)-s 0) ((s 2:Int)-s 1) ((s 3:Int)-s 2) ((s 4:Int)-s 3) =
         some (n,(s 0:Int)) :=
 five_times (solvedFive n h)

def readClock (tape : List Bool) := locate decode4 tape

theorem clock (n : Int) (h : Mark.domain n) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstFive n cut s) ∧
      ∀ s, FirstFive n cut s → ∀ tape : List Bool,
        Captured n cut tape.toArray → s 4 + 8 ≤ cut+tape.length →
          readClock tape = some (n,(cut:Int)) :=
 five_tape (solvedFive n h)

theorem from_coverage (n : Int) (h : ∀ p : Pt, ∃ t : Nat, (run (seed n) t).p = p) :
    ∃ N : Nat, ∀ cut ≥ N, ∃ L : Nat, ∀ len ≥ L,
      readClock (record n cut len) = some (n,(cut:Int)) :=
 five_recording (solvedFive n ((Diagonal.domain_eq n).mp ((Diagonal.complete n).2.2.1.mp h)))

/-- Lower bound even on recordings where ten starts are eventually available.
Only the three input gaps may be used. -/
theorem optimal :
    (∀ n : Int, Mark.domain n → ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstFive n cut s) ∧
      ∀ s, FirstFive n cut s →
        decode4 ((s 1:Int)-s 0) ((s 2:Int)-s 1) ((s 3:Int)-s 2) ((s 4:Int)-s 3) =
          some (n,(s 0:Int))) ∧
    (¬ ∃ D : (Int × Int × Int) → Option Int,
      ∀ n : Int, Mark.domain n → ∃ N : Nat, ∀ cut ≥ N, ∀ s,
        FirstTen n cut s → D (threeGaps s) = some n) :=
 ⟨four_gaps,no_three⟩

end Earlier.Readout
#print axioms Earlier.Readout.inverse
#print axioms Earlier.Readout.optimal
#print axioms Earlier.Readout.clock
#print axioms Earlier.Readout.from_coverage
