import FnProof
import FnRowsA
import FnRowsB
namespace Earlier.Column

theorem of_pass {a : Int} {n : Nat} {rows : Array (Nat × Pt)} (ok : pass a n rows)
    {y : Int} (lo : a ≤ y) (hi : y < a + n)
    (ne : ¬ Exceptional y) (out : tail? y = false) : Escapes y := by
  let i := (y-a).toNat
  have hi' : i ∈ List.range n := List.mem_range.mpr (by unfold i; omega)
  have ix : a + (i : Int) = y := by unfold i; omega
  have h := List.all_eq_true.mp ok i hi'
  unfold Exceptional at ne
  simp only [ix,Bool.or_eq_true,out,decide_eq_true_eq,ne,false_or,Bool.false_eq_true] at h
  exact ⟨_,ColumnScan.ok h⟩

theorem finite_escape {y : Int} (lo : -1028 ≤ y) (hi : y ≤ 1816)
    (ne : ¬ Exceptional y) (out : tail? y = false) : Escapes y := by
  by_cases b : y < 200
  · exact of_pass checkedA lo (by omega) ne out
  · exact of_pass checkedB (by omega) (by omega) ne out
end Earlier.Column
#print axioms Earlier.Column.finite_escape
#check Earlier.Column.finite_escape
