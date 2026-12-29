import OddPath1
import OddPath2
import OddPath3
import OddPath4
import OddPath5
import OddWindow
namespace Earlier.OddPatch
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
theorem onset1 : onsetTest P1.D P1.rows = true := by native_decide
theorem onset2 : onsetTest P2.D P2.rows = true := by native_decide
theorem onset3 : onsetTest P3.D P3.rows = true := by native_decide
theorem onset4 : onsetTest P4.D P4.rows = true := by native_decide
theorem onset5 : onsetTest P5.D P5.rows = true := by native_decide
end Earlier.OddPatch
