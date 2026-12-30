import Lag

namespace Reunion
open AntSurgery

set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- A concrete counterexample to dropping “arbitrarily late”. -/
theorem early : meetings (start [(3,1)]) (start [(2,4)]) 0 = 67 ∧
    ¬ Synchronize (start [(3,1)]) (start [(2,4)]) := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  have eq := unique_frequency witness_17 ((full_iff _ _).mpr h)
  omega

end Reunion
#print axioms Reunion.early
