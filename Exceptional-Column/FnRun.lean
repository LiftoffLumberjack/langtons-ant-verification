import ColTails
import FnKernel
namespace Earlier.Column
def pass (a : Int) (n : Nat) (rows : Array (Nat × Pt)) :=
 (List.range n).all fun i =>
  let y := a + (i : Int)
  let row := rows[i]?.getD (0,0,0)
  tail? y || decide (y = 10 ∨ y = 22 ∨ y = 38) ||
   ColumnScan.accept (sites y) row.1 row.2
end Earlier.Column
