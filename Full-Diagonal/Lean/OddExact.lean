import OddFarTime
import OddTimeData
import OddPeriod

/-!
The exact onset of the permanent highway is a quadratic in the
progression index outside the central strip. Inside it, use the table.
-/
namespace Earlier.OddTiming
open OddSetup
open OddSetup.Branch
open OddPatch (drift)
set_option maxHeartbeats 5000000

theorem progression_exact (b : Branch) (m : Nat) :
    Exact (xAt b m) (prediction b m) (drift b) := by
 rcases Nat.lt_or_ge m (limit b) with h|h
 · exact bridge_exact b m h
 · exact far_exact b m h

def sequence (b : Branch) (m : Nat) : Int × Pt := (prediction b m, drift b)

def answer (x : Int) : Int × Pt :=
 if 175 ≤ x then sequence (if x%4=3 then neA else neB) ((x-175)/4).toNat
 else if x ≤ -255 then sequence (if x%4=1 then swA else swB) ((-255-x)/4).toNat
 else
  let e := row ((x+253)/2).toNat
  ((e.1:Int),e.2)

theorem tail_large (b : Branch) (m : Nat) : 21599 < prediction b m := by
 have tm : (time b m : Int) = (clock b).atP (Thirteen.arg m) := (firstContact b m).1
 have gap : 21599 < delay b m := by cases b <;> simp [delay] <;> omega
 unfold prediction
 omega

theorem solve (x : Int) (hx : x%2 = 1) :
    Exact x (answer x).1 (answer x).2 ∧ 21599 ≤ (answer x).1 ∧
     ((answer x).1 = 21599 ↔ x = -27) := by
 unfold answer
 split
 next hi =>
   let m := ((x-175)/4).toNat
   let b := if x%4=3 then neA else neB
   have ex : xAt b m = x := by
     unfold b;split <;> simp [xAt,anchor,L.atP,Thirteen.arg,m] <;> omega
   have pr := progression_exact b m
   rw [ex] at pr
   have big := tail_large b m
   change Exact x (prediction b m) (drift b) ∧ 21599 ≤ prediction b m ∧ (prediction b m = 21599 ↔ x = -27)
   exact ⟨pr,by omega,by omega⟩
 next hi =>
   split
   next lo =>
     let m := ((-255-x)/4).toNat
     let b := if x%4=1 then swA else swB
     have ex : xAt b m = x := by
       unfold b;split <;> simp [xAt,anchor,L.atP,Thirteen.arg,m] <;> omega
     have pr := progression_exact b m
     rw [ex] at pr
     have big := tail_large b m
     change Exact x (prediction b m) (drift b) ∧ 21599 ≤ prediction b m ∧ (prediction b m = 21599 ↔ x = -27)
     exact ⟨pr,by omega,by omega⟩
   next lo =>
     let i := ((x+253)/2).toNat
     have hi' : i < 214 := by unfold i;omega
     have ex : -253+2*(i:Int) = x := by unfold i;omega
     have pr := middle_exact i hi'
     have bounds := middle_bounds i hi'
     rw [ex] at pr bounds
     change Exact x ((row i).1:Int) (row i).2 ∧ 21599 ≤ ((row i).1:Int) ∧ (((row i).1:Int) = 21599 ↔ x = -27)
     exact ⟨pr,by omega,by omega⟩

theorem formulas (m : Nat) :
  prediction neA m = 938139 + 30492*(m:Int) + 256*((m:Int)*m) ∧
  prediction neB m = 939019 + 30588*(m:Int) + 256*((m:Int)*m) ∧
  prediction swA m = 1242653 + 34464*(m:Int) + 256*((m:Int)*m) ∧
  prediction swB m = 1081621 + 32760*(m:Int) + 256*((m:Int)*m) := by
 simp [prediction,clock,Thirteen.arg,Q.atP,delay,Int.mul_assoc]
 omega
end Earlier.OddTiming
#print axioms Earlier.OddTiming.solve
#print axioms Earlier.OddTiming.formulas
