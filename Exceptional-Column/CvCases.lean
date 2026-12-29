-- SPDX-License-Identifier: MIT
import Cv10
import Cv22
import Cv38

namespace Earlier.Column

theorem exceptional_details {y : Int} (h : Exceptional y) : CoverDetails y := by
 rcases h with rfl | rfl | rfl
 · exact Certificate.Y10.result
 · exact Certificate.Y22.result
 · exact Certificate.Y38.result

theorem covers_cases {y : Int} (h : Exceptional y) : Covers y :=
 (exceptional_details h).1

theorem sharp_bounds {y : Int} (h : Exceptional y) : VisitBounds y :=
 (exceptional_details h).2.1

end Earlier.Column
