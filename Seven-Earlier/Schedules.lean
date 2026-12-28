import Flags
import Results
namespace Earlier.Mark
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem pass18 : pass Case18.atlas (-18) = true := by native_decide
theorem schedule18 : Schedule (-18) := establish (by decide) Case18.checked pass18
theorem pass17 : pass Case17.atlas (-17) = true := by native_decide
theorem schedule17 : Schedule (-17) := establish (by decide) Case17.checked pass17
theorem pass16 : pass Case16.atlas (-16) = true := by native_decide
theorem schedule16 : Schedule (-16) := establish (by decide) Case16.checked pass16
theorem pass15 : pass Case15.atlas (-15) = true := by native_decide
theorem schedule15 : Schedule (-15) := establish (by decide) Case15.checked pass15
theorem pass14 : pass Case14.atlas (-14) = true := by native_decide
theorem schedule14 : Schedule (-14) := establish (by decide) Case14.checked pass14
theorem pass13 : pass Case13.atlas (-13) = true := by native_decide
theorem schedule13 : Schedule (-13) := establish (by decide) Case13.checked pass13
theorem pass4 : pass Case4.atlas (-4) = true := by native_decide
theorem schedule4 : Schedule (-4) := establish (by decide) Case4.checked pass4

theorem all_schedules (o : Int) (h : o ∈ indices) : Schedule o := by
 simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact schedule18
 · exact schedule17
 · exact schedule16
 · exact schedule15
 · exact schedule14
 · exact schedule13
 · exact schedule4
end Earlier.Mark
