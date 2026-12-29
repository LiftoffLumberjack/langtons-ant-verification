import Shapes
import Four
namespace Earlier.Readout
set_option maxHeartbeats 4000000

/-! The parameter is negative. The fixed gap of 44 is the second gap
of the small triple, including the tied case at n = -13. -/
def endRows (n : Int) : List Mark.Row :=
 let w := n+18
 [(728,-730-24*w),(856,-540-24*w),(920,-379-24*w),
  (984,-394-24*w),(984,-178-40*w),(984,-134-40*w)]

def beginRows (n : Int) : List Mark.Row :=
 let w := n+17
 [(728,-722-24*w),(728,-614-40*w),(728,-570-40*w),
  (856,-596-24*w),(920,-435-24*w),(984,-450-24*w)]

def sorted (rows : List Mark.Row) (k : Int) : Six :=
 match rows with
 | [a,b,c,d,e,f] => ⟨Mark.value k a,Mark.value k b,Mark.value k c,Mark.value k d,
                      Mark.value k e,Mark.value k f⟩
 | _ => ⟨0,0,0,0,0,0⟩

theorem negEnd (n : Int) (h : n = -18 ∨ n = -16 ∨ n = -14) : Solved n := by
 have hm : n ∈ indices := by simp [indices];omega
 have eq : Mark.coeffs n = endRows n := by rcases h with rfl|rfl|rfl <;> decide
 apply solve_six (F:=sorted (endRows n)) (r:=2) (late_seven hm (K:=1000) (by decide)) _ (Or.inl rfl)
 · intro k hk
   apply lastTriple
   · simp only [intervals,sorted,endRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
   · apply readNegEnd
     simp only [intervals,sorted,endRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
 · intro k t
   simp [Mark.times,eq,endRows,sorted,Six.mem]

theorem negBegin (n : Int) (h : n = -17 ∨ n = -15 ∨ n = -13) : Solved n := by
 have hm : n ∈ indices := by simp [indices];omega
 have eq : Mark.coeffs n = beginRows n := by rcases h with rfl|rfl|rfl <;> decide
 apply solve_six (F:=sorted (beginRows n)) (r:=5) (late_seven hm (K:=1000) (by decide)) _ (Or.inr rfl)
 · intro k hk
   apply nextTriple
   · simp only [intervals,sorted,beginRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
   · apply readNegBegin
     simp only [intervals,sorted,beginRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
 · intro k t
   simp [Mark.times,eq,beginRows,sorted,Six.mem]

theorem negative {n : Int} (hn : n ∈ indices) : Solved n := by
 simp [indices] at hn
 by_cases e : n= -4
 · exact e.symm ▸ four
 by_cases u : n = -18 ∨ n = -16 ∨ n = -14
 · exact negEnd n u
 exact negBegin n (by omega)

end Earlier.Readout
