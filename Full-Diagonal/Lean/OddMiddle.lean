import OddSetup
import FiniteKernel
/-!
Preparation for the finite part of the odd-anchor proof.
A successful exact check on the proposed list supplies the entire
first argument of reduceClassification, irrespective of how the list
was produced. No result about the four infinite tails is assumed here.
-/
namespace Earlier.OddSetup

def middleX (i : Nat) : Int := -253+2*(i:Int)

def checkRow (x : Int) (row : Nat × Pt) : Bool :=
  Sprint.verifyAt (Sprint.drive row.1 (Sprint.init (added x ++ base)))
    (128+x.natAbs) row.2

def middlePass (data : List (Nat × Pt)) : Bool :=
  decide (data.length = 214) &&
  (List.range 214).all fun i => checkRow (middleX i) (data[i]?.getD (0,0,0))

theorem middle_of_pass {data : List (Nat × Pt)} (ok : middlePass data = true) :
    ∀ i : Nat, i < 214 → Escapes (-253+2*(i:Int)) := by
  intro i hi
  simp only [middlePass, Bool.and_eq_true, List.all_eq_true] at ok
  have row := ok.2 i (List.mem_range.mpr hi)
  unfold checkRow middleX at row
  exact ⟨_, Sprint.escape row⟩

theorem after_middle {data : List (Nat × Pt)} (ok : middlePass data = true)
    (tails : ∀ b : Branch, ∀ h : Nat, Escapes (xAt b h)) (x : Int) :
    (∀ p : Pt, ∃ t : Nat, (run (Diagonal.atX x) t).p = p) ↔
       x%2=0 ∧ (12 ≤ x ∨ (-24 ≤ x ∧ x ≤ -14) ∨ x = 4) :=
  reduceClassification (middle_of_pass ok) tails x

end Earlier.OddSetup
#check Earlier.OddSetup.middle_of_pass
#print axioms Earlier.OddSetup.middle_of_pass
#check Earlier.OddSetup.after_middle
#print axioms Earlier.OddSetup.after_middle
