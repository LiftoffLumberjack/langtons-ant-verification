-- SPDX-License-Identifier: MIT
import CvFirst
import CvCases

namespace Earlier.Column
open Certificate Sync

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem compare10_22 : checks (linked Y10.atlas Y22.atlas 24471 26019) = true := by
 native_decide

theorem compare10_38 : checks (linked Y10.atlas Y38.atlas 48695 50455) = true := by
 native_decide

theorem align10_22 : FirstAlignment 10 22 24471 26019 := by
 refine first (u:=24470) (v:=26018) Y22.result.2.1
   (aligned Y10.valid Y22.valid compare10_22) ?_
 have h1 : observe 10 24470 = ((5,33),Dir.n,false) :=
   atChecked Y10.valid (by native_decide)
 have h2 : observe 22 26018 = ((5,33),Dir.s,true) :=
   atChecked Y22.valid (by native_decide)
 rw [h1,h2]
 decide

theorem align10_38 : FirstAlignment 10 38 48695 50455 := by
 refine first (u:=48694) (v:=50454) Y38.result.2.1
   (aligned Y10.valid Y38.valid compare10_38) ?_
 have h1 : observe 10 48694 = ((5,49),Dir.n,false) :=
   atChecked Y10.valid (by native_decide)
 have h2 : observe 38 50454 = ((5,49),Dir.s,true) :=
   atChecked Y38.valid (by native_decide)
 rw [h1,h2]
 decide

theorem common_future (i : Nat) :
    observe 10 (48695+i) = observe 22 (50243+i) ∧
    observe 10 (48695+i) = observe 38 (50455+i) := by
 have eq := align10_22.1 (24224+i)
 rw [←Nat.add_assoc,←Nat.add_assoc] at eq
 exact ⟨eq,align10_38.1 i⟩

theorem align22_38 : FirstAlignment 22 38 50243 50455 := by
 refine first (u:=50242) (v:=50454) Y38.result.2.1
   (fun i => (common_future i).1.symm.trans (common_future i).2) ?_
 have h1 : observe 22 50242 = ((5,49),Dir.n,false) :=
   atChecked Y22.valid (by native_decide)
 have h2 : observe 38 50454 = ((5,49),Dir.s,true) :=
   atChecked Y38.valid (by native_decide)
 rw [h1,h2]
 decide

theorem common_pose :
    observe 10 48695 = ((6,49),Dir.e,true) ∧
    observe 22 50243 = ((6,49),Dir.e,true) ∧
    observe 38 50455 = ((6,49),Dir.e,true) := by
 have h1 : observe 10 48695 = ((6,49),Dir.e,true) :=
   atChecked Y10.valid (by native_decide)
 exact ⟨h1,(common_future 0).1.symm.trans h1,(common_future 0).2.symm.trans h1⟩

end Earlier.Column
