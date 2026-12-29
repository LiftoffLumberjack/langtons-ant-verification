import ColTails
namespace Earlier.Column
set_option maxHeartbeats 2500000
/- All strides are nonzero. Dropping the order test on the quotient would
also admit points on the backward extensions of these rays. -/
theorem tail_iff (y : Int) :
    tail? y = true ↔ ∃ z ∈ tails, ∃ n : Nat, y = z.1 + z.2*(n:Int) := by
  unfold tail?
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,hz,h⟩
    simp only [decide_eq_true_eq] at h
    refine ⟨(a,b),hz,((y-a)/b).toNat,?_⟩
    have e := Int.emod_add_ediv (y-a) b
    rw [h.1] at e
    simp only [Int.toNat_of_nonneg h.2]
    omega
  · rintro ⟨⟨a,b⟩,hz,k,hk⟩
    refine ⟨(a,b),hz,?_⟩
    have nz : tails.all (fun z => decide (z.2 ≠ 0)) = true := by decide
    have hb : b ≠ 0 := of_decide_eq_true (List.all_eq_true.mp nz _ hz)
    have d : y-a = b*(k:Int) := by simp only at hk; omega
    change decide ((y-a)%b=0 ∧ 0 ≤ (y-a)/b) = true
    rw [decide_eq_true_eq,d,Int.mul_emod_right,Int.mul_ediv_cancel_left _ hb]
    exact ⟨rfl,Int.ofNat_nonneg _⟩

/- Verify one full residue interval on each side. For each witness, an
additional one or two progression steps translate by exactly the signed
period. No estimate on the number of further periods is required. -/
private def window (a s : Int) : Bool :=
  (List.range 32).all fun i =>
    let y := a + s * (i:Int)
    tails.any fun (b,d) =>
      decide ((y-b)%d=0 ∧ 0 ≤ (y-b)/d ∧ (d=32*s ∨ d=16*s))

private theorem forward {a s : Int} (h : window a s)
    (i n : Nat) (hi : i < 32) :
    tail? (a + s*(i:Int) + (32*s)*(n:Int)) = true := by
  have t := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  obtain ⟨⟨b,d⟩,hz,g⟩ := List.any_eq_true.mp t
  simp only [decide_eq_true_eq] at g
  rw [tail_iff]
  let y := a + s*(i:Int)
  let k := ((y-b)/d).toNat
  have z : y = b + d*(k:Int) := by
    have e := Int.emod_add_ediv (y-b) d
    rw [g.1] at e
    unfold k
    rw [Int.toNat_of_nonneg g.2.1]
    unfold y at e ⊢
    omega
  refine ⟨(b,d),hz,?_⟩
  change ∃ m : Nat, y + 32*s*(n:Int) = b + d*(m:Int)
  rw [z,Int.add_assoc]
  rcases g.2.2 with e|e
  · exact ⟨k+n,by rw [Int.natCast_add,Int.mul_add,e]⟩
  · refine ⟨k+2*n,?_⟩
    rw [Int.natCast_add,Int.natCast_mul,Int.mul_add,← Int.mul_assoc d]
    have h2 : d*(↑(2:Nat) : Int) = 32*s := by omega
    rw [h2]

theorem outside_tail (y : Int) (h : y < -1028 ∨ 1816 < y) : tail? y = true := by
  rcases h with neg|pos
  · have ok : window (-1029) (-1) = true := by decide
    let r := -1029-y
    have f := forward ok (r%32).toNat (r/32).toNat (by omega)
    rw [show (-1029 : Int) + -1*(↑(r%32).toNat : Int) + 32 * -1 * (↑(r/32).toNat : Int) = y by
      unfold r;omega] at f
    exact f
  · have ok : window 1817 1 = true := by decide
    let r := y-1817
    have f := forward ok (r%32).toNat (r/32).toNat (by omega)
    rw [show (1817 : Int) + 1*(↑(r%32).toNat : Int) + 32 * 1 * (↑(r/32).toNat : Int) = y by
      unfold r;omega] at f
    exact f
end Earlier.Column
#print axioms Earlier.Column.tail_iff
#print axioms Earlier.Column.outside_tail
