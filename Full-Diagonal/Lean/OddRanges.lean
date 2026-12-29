import OddExact
/-! Sharp ranges for the simple formula on each odd half-progression.
The Boolean table proof covers only the central part. The identities on
the unbounded parts use the symbolic timing theorems. -/
namespace Earlier.OddTiming
open OddSetup OddPatch
open OddSetup.Branch
set_option maxHeartbeats 4000000

def polynomial (x : Int) : Int :=
 if 0 < x then
    if x%4=3 then 16*(x*x)+2023*x+94114 else 16*(x*x)+1983*x+86764
 else
    if x%4=1 then 16*(x*x)-456*x+85973 else 16*(x*x)+34*x+33575

def inRange (x : Int) : Prop :=
 57 ≤ x ∨ (x%4=1 ∧ x ≤ -255) ∨ (x%4=3 ∧ x ≤ -85)

def expectedDrift (x : Int) : Pt := if 0 < x then (-2,2) else (-2,-2)

private theorem inner (i : Nat) (hi : i < 214) :
    let x := -253+2*(i:Int)
    ((answer x).1 = polynomial x ↔ inRange x) ∧
      (inRange x → (answer x).2 = expectedDrift x) := by
 have all : ∀ j ∈ List.range 214,
     let x := -253+2*(j:Int)
     ((answer x).1 = polynomial x ↔
       57 ≤ x ∨ (x%4=1 ∧ x ≤ -255) ∨ (x%4=3 ∧ x ≤ -85)) ∧
     ((57 ≤ x ∨ (x%4=1 ∧ x ≤ -255) ∨ (x%4=3 ∧ x ≤ -85)) →
        (answer x).2 = expectedDrift x) := by native_decide
 exact all i (List.mem_range.mpr hi)

private theorem outer (b : Branch) (m : Nat) :
    let x := xAt b m
    prediction b m = polynomial x ∧ drift b = expectedDrift x := by
 cases b
 · have pos : 0 < xAt neA m := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   have res : xAt neA m % 4 = 3 := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   dsimp only
   rw [polynomial,if_pos pos,if_pos res,expectedDrift,if_pos pos,(formulas m).1]
   refine ⟨?_,rfl⟩
   simp only [xAt,anchor,L.atP,Thirteen.arg,Int.mul_zero,Int.add_zero,Int.mul_add,
     Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.reduceMul]
   <;> omega
 · have pos : 0 < xAt neB m := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   have res : xAt neB m % 4 ≠ 3 := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   dsimp only
   rw [polynomial,if_pos pos,if_neg res,expectedDrift,if_pos pos,(formulas m).2.1]
   refine ⟨?_,rfl⟩
   simp only [xAt,anchor,L.atP,Thirteen.arg,Int.mul_zero,Int.add_zero,Int.mul_add,
     Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.reduceMul]
   <;> omega
 · have neg : ¬ 0 < xAt swA m := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   have res : xAt swA m % 4 = 1 := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   dsimp only
   rw [polynomial,if_neg neg,if_pos res,expectedDrift,if_neg neg,(formulas m).2.2.1]
   refine ⟨?_,rfl⟩
   simp only [xAt,anchor,L.atP,Thirteen.arg,Int.mul_zero,Int.add_zero,Int.mul_add,
     Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.reduceMul]
   <;> omega
 · have neg : ¬ 0 < xAt swB m := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   have res : xAt swB m % 4 ≠ 1 := by simp [xAt,anchor,L.atP,Thirteen.arg] <;> omega
   dsimp only
   rw [polynomial,if_neg neg,if_neg res,expectedDrift,if_neg neg,(formulas m).2.2.2]
   refine ⟨?_,rfl⟩
   simp only [xAt,anchor,L.atP,Thirteen.arg,Int.mul_zero,Int.add_zero,Int.mul_add,
     Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.reduceMul]
   <;> omega

theorem ranges (x : Int) (hx : x%2 = 1) :
    ((answer x).1 = polynomial x ↔ inRange x) ∧
    (inRange x → (answer x).2 = expectedDrift x) := by
 by_cases hi : 175 ≤ x
 · let m := ((x-175)/4).toNat
   let b := if x%4=3 then neA else neB
   have e : xAt b m = x := by unfold b;split <;> simp [xAt,anchor,L.atP,Thirteen.arg,m] <;> omega
   have h := outer b m
   dsimp only at h
   rw [e] at h
   rw [answer,if_pos hi]
   exact ⟨iff_of_true h.1 (Or.inl (by omega)),fun _ => h.2⟩
 by_cases lo : x ≤ -255
 · let m := ((-255-x)/4).toNat
   let b := if x%4=1 then swA else swB
   have e : xAt b m = x := by unfold b;split <;> simp [xAt,anchor,L.atP,Thirteen.arg,m] <;> omega
   have h := outer b m
   dsimp only at h
   rw [e] at h
   rw [answer,if_neg hi,if_pos lo]
   exact ⟨iff_of_true h.1 (by unfold inRange;omega),fun _ => h.2⟩
 let i := ((x+253)/2).toNat
 have f := inner i (by unfold i;omega)
 dsimp only at f
 rw [show -253+2*(i:Int) = x by unfold i;omega] at f
 exact f

end Earlier.OddTiming
#print axioms Earlier.OddTiming.ranges
