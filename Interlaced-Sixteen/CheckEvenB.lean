import DataEven
import Test
namespace Ant.Even
theorem chunkB : [10,11,12,13,14].all (checks (siteTest atlas (0))) = true := by native_decide
end Ant.Even
