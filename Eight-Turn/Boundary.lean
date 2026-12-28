import Escape
namespace Ant
open Density.Highway (HighwayFrom fromList)

/-- Move all three added squares two steps southwest from the first
    member. A translating 104-step highway prevents full coverage. -/
theorem previous_highway : HighwayFrom (fromList (marks 36)) 122731 := by
 apply Fast.escape (d:=(2,2)) (R:=90)
 native_decide

theorem previous_fails : ¬Covers (seed 36) := Fast.missed previous_highway

/-- The intervening one-step shift after the first member fails too. -/
theorem between_highway : HighwayFrom (fromList (marks 39)) 147627 := by
 apply Fast.escape (d:=(2,2)) (R:=90)
 native_decide

theorem between_fails : ¬Covers (seed 39) := Fast.missed between_highway
end Ant
