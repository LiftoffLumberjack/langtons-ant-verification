import Witness0
import Witness1
import Witness2
import Witness3
import Laws

namespace Reunion
open AntSurgery
set_option autoImplicit false

/-- This direction does not use the global single-square certificate. -/
theorem all_examples {n : Nat} (h : n ≤ 17 ∨ n = 104) : Attained n := by
  rcases h with h | rfl
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hit_0
    · exact hit_1
    · exact hit_2
    · exact hit_3
    · exact hit_4
    · exact hit_5
    · exact hit_6
    · exact hit_7
    · exact hit_8
    · exact hit_9
    · exact hit_10
    · exact hit_11
    · exact hit_12
    · exact hit_13
    · exact hit_14
    · exact hit_15
    · exact hit_16
    · exact hit_17
  · exact hit_104

theorem sharp : Frequency (start [(3,1)]) (start [(2,4)]) 17 ∧
    ¬ Synchronize (start [(3,1)]) (start [(2,4)]) := by
  refine ⟨witness_17,fun h => ?_⟩
  have := unique_frequency witness_17 ((full_iff _ _).mpr h)
  omega

theorem synchronized_example : Synchronize (start [(7,-2)]) (start [(10,2)]) :=
  (full_iff _ _).mp witness_104

end Reunion
#print axioms Reunion.all_examples
#print axioms Reunion.sharp
#print axioms Reunion.synchronized_example
