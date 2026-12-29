import Join
/-!
The input is ten consecutive start times of RLRLRRLL. Only their
differences are used. Times and differences use mathematical integers.
-/
namespace Earlier.Readout

def Enumerates (n : Int) (f : Nat → Int) : Prop :=
 (∀ i, f i < f (i+1)) ∧ ∃ N : Nat, ∀ t : Nat, N ≤ t →
    (Mark.flag n t = true ↔ ∃ i : Nat, f i = (t:Int))

/-- Four successive gaps, with the two inner ones smaller in sum
than either neighbor. The two equal-gap cases use the outer order. -/
def trial (p g h q : Int) : Option Int :=
 if min g h = 44 ∧ g+h < p ∧ g+h < q then
   if p < q then
     if g = 44 then some ((h-44)/16) else some (-((g+72)/16))
   else if q < p then
     if h = 44 then some (-((g+164)/16)) else some ((h-136)/16)
   else none
 else none

def gap (s : Nat → Int) (i : Nat) := s (i+1) - s i

def tryAt (d : Nat → Int) (i : Nat) :=
 trial (d i) (d (i+1)) (d (i+2)) (d (i+3))

def pick (a b : Option Int) : Option Int := match a with
 | none => b
 | some n => some n

def fallback (d : Nat → Int) :=
 if (List.range 9).any (fun i => d i == 44) then none else some (-4 : Int)

def decode (d : Nat → Int) : Option Int :=
 pick (tryAt d 0) (pick (tryAt d 1) (pick (tryAt d 2)
 (pick (tryAt d 3) (pick (tryAt d 4) (pick (tryAt d 5) (fallback d))))))

def readTen (s : Nat → Int) : Option Int := decode (gap s)

theorem decode_congr {a b : Nat → Int} (e : ∀ i : Nat, i ≤ 8 → a i = b i) :
    decode a = decode b := by
 have ef : fallback a = fallback b := by
    have L : (List.range 9).any (fun i => a i == 44) = (List.range 9).any (fun i => b i == 44) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_range]
      constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by simpa only [e i (by omega)] using h⟩
    unfold fallback
    rw [L]
 have et (i : Nat) (hi : i ≤ 5) : tryAt a i = tryAt b i := by
    unfold tryAt
    rw [e i (by omega),e (i+1) (by omega),e (i+2) (by omega),e (i+3) (by omega)]
 unfold decode
 rw [ef,et 0 (by decide),et 1 (by decide),et 2 (by decide),et 3 (by decide),et 4 (by decide),et 5 (by decide)]

theorem readTen_congr {s r : Nat → Int} (e : ∀ i : Nat, i ≤ 9 → s i = r i) :
    readTen s = readTen r := by
 apply decode_congr
 intro i h
 unfold gap
 rw [e i (by omega),e (i+1) (by omega)]

def Solved (n : Int) : Prop :=
 ∃ f : Nat → Int, Enumerates n f ∧ ∀ i : Nat, readTen (fun j => f (i+j)) = some n

end Earlier.Readout
