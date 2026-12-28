import Data
import Test
namespace Ant
theorem certificate : (List.range 15).all (checks (siteTest atlas)) = true := by native_decide
def Z : L := ⟨14,1,0,0⟩
theorem first : stable (.const 0) (.const 0) Z &&
 ((forms atlas (.const 0) (.const 0) Z).any fun a => decide (a.t = Q.const 0)) := by native_decide
end Ant
