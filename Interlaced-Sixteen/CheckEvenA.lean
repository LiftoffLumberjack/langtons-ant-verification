import DataEven
import Test
namespace Ant.Even
theorem chunkA : [0,1,2,3,4,5,6,7,8,9].all (checks (siteTest atlas (0))) = true := by native_decide
end Ant.Even
