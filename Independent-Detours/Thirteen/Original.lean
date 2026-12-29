import Thirteen.Checked

/-! The original statements in the original model. -/
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem every_square (p : Pt) : ∃ t, (run seed t).p = p := by
 have hp := (global_sound region_check p).size.1
 have g : ∃ e, e ∈ chart atlas p := by
   cases h : chart atlas p with
   | nil => simp [h] at hp
   | cons a l => exact ⟨a,by simp⟩
 obtain ⟨e,he⟩ := g
 exact ⟨e.t.toNat, correctness.locate he⟩

theorem exact_visits (p : Pt) :
    ∃ k : Nat, 1 ≤ k ∧ (if p = (0,0) then k = 8 else k ≤ 12) ∧
     ∃ T : Nat, ∀ t ≥ T, (run seed t).hits p = k := by
 have h := (global_sound region_check p).size
 exact ⟨_,h.1,h.2,correctness.eventually p⟩


theorem thirteen : marks.length = 13 ∧ marks.Nodup := by decide

theorem thirteen_cover :
    ∃ pts : List (Int × Int), pts.length = 13 ∧ pts.Nodup ∧
     ∀ p : Int × Int, ∃ t : Nat, (run (fun q => decide (q ∈ pts)) t).p = p :=
  ⟨marks, thirteen.1, thirteen.2, every_square⟩

theorem sharp_attained :
    ∃ T : Nat, ∀ t ≥ T, (run seed t).hits (-1,-4) = 12 := by
 have h : (chart atlas (-1,-4)).length = 12 := by decide +kernel
 rw [← h]
 exact correctness.eventually _

theorem once_attained :
    ∃ T : Nat, ∀ t ≥ T, (run seed t).hits (-3,3) = 1 := by
 have h : (chart atlas (-3,3)).length = 1 := by decide +kernel
 rw [← h]
 exact correctness.eventually _

theorem old_gap_times (t : Nat) :
    (run seed t).p = (-10,-2) ↔ t = 960 ∨ t = 964 ∨ t = 972 ∨ t = 980 := by
 have hc : (chart atlas (-10,-2)).map (fun a => a.t) = [960,964,972,980] := by
   decide +kernel
 have iff : (run seed t).p = (-10,-2) ↔ (t : Int) ∈ (chart atlas (-10,-2)).map (fun a => a.t) := by
   constructor
   · intro e
     have hx := (correctness.fits t).existsHere
     rw [e] at hx
     exact List.mem_map.mpr hx
   · intro e
     obtain ⟨a,ha,ht⟩ := List.mem_map.mp e
     exact ((correctness.fits t).unique _ a ha ht).1.symm
 rw [iff,hc]
 simp only [List.mem_cons,List.not_mem_nil,or_false]
 omega

end Ant
