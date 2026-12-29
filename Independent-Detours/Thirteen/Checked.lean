import Thirteen.Strip0
import Thirteen.Strip1
import Thirteen.Strip2
import Thirteen.Strip3
import Thirteen.Strip4
import Thirteen.Strip5
import Thirteen.Strip6
import Thirteen.Strip7
import Thirteen.Strip8
namespace Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
theorem start_check : initial atlas = true := by decide +kernel
theorem region_check : checks (siteTest atlas) = true := by
  change (List.range 9).all strip = true
  apply nine
  · exact strip0
  · exact strip1
  · exact strip2
  · exact strip3
  · exact strip4
  · exact strip5
  · exact strip6
  · exact strip7
  · exact strip8
theorem correctness : Valid seed (chart atlas) := valid_of start_check region_check
end Ant
