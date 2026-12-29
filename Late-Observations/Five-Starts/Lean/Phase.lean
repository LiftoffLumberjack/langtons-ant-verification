import FiveTape
import Clock
namespace Earlier.Readout
set_option maxHeartbeats 4000000

def Formula (D : Int → Int → Int → Int → Option (Int × Int)) : Prop :=
 ∀ (l : Kind) (u k : Int) (i : Nat), i < width l →
 D (diff l u k i) (diff l u k (i+1)) (diff l u k (i+2)) (diff l u k (i+3)) =
    some (answer l i k u)

def runList (l : Kind) (u K : Int) (i : Nat) :=
 eventAt l u (K+((i / width l : Nat):Int)) (i % width l)

theorem later (l : Kind) (u K : Int) (i j : Nat) :
    runList l u K (i+j) =
    eventPlus l u (K+((i/width l : Nat):Int)) (i%width l + j) := by
 unfold runList eventPlus
 congr 1
 · cases l <;> simp only [width] <;> omega
 · cases l <;> simp only [width] <;> omega

theorem recoverable {l : Kind} {u K : Int} {D : Int → Int → Int → Int → Option (Int × Int)}
    (inv : Formula D)
    (en : Enumerates (indexOf l u) (runList l u K)) :
    SolvedFive (indexOf l u) D := by
 refine ⟨_,en,?_⟩
 intro i
 let k := K+((i/width l : Nat):Int)
 let r := i%width l
 have h (j : Nat) : gap (runList l u K) (i+j) = diff l u k (r+j) := by
   unfold gap diff
   rw [Nat.add_assoc,later l u K i (j+1),later l u K i j]
   rw [← Nat.add_assoc r j 1]
 have e := h 0
 simp only [Nat.add_zero] at e
 rw [e,h 1,h 2,h 3]
 exact inv l u k r (Nat.mod_lt i (by cases l <;> decide))

end Earlier.Readout
