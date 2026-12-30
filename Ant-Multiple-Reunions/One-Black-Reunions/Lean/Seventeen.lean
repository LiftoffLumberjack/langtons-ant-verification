import Geometry
/-!
# Sharp reunion bound for the four standard 104-move highways

For any one relative phase, a pair of observations either has unequal
headings or demands precisely one integer translation. Counting those
translations gives the multiplicity of every simultaneous match, without
restricting either the time shift or the spatial offsets a priori.
-/
namespace ReunionGeometry
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000

private def deltaPose (pq : Pose × Pose) : Option (Int × Int) :=
  if pq.1.heading = pq.2.heading then
    some (pq.1.x - pq.2.x, pq.1.y - pq.2.y)
  else none

private def demands (h : Drift) (r : Nat) :=
  (pairs h r).filterMap deltaPose

private def translation (h : Drift) (dp db δ : Int) :=
  (dp + winding δ * u h, db + winding δ * v h)

private theorem count_demands (h : Drift) (dp db δ : Int) :
    count h dp db δ = (demands h (phase δ)).count (translation h dp db δ) := by
  unfold count demands
  rw [List.count_filterMap]
  apply List.countP_congr
  intro pq _
  rw [beq_iff_eq]
  by_cases he : pq.1.heading = pq.2.heading
  · simp only [matchPose,deltaPose,he,ite_true,Option.some.injEq,translation,
      Prod.mk.injEq,decide_eq_true_eq,true_and]
    omega
  · simp [matchPose,deltaPose,he]

private def bounded (h : Drift) : Bool :=
  (List.range 104).all fun r =>
    let xs := demands h r
    xs.eraseDups.all fun p =>
      decide (r = 0 ∧ p = (0,0) ∨ xs.count p ≤ 17)

private theorem bounded_ok (h : Drift) : bounded h = true := by
  cases h <;> decide +kernel

/-- If more than 17 matches occur then the phase and the effective
spatial translation both vanish. -/
theorem rigid (h : Drift) (dp db δ : Int) (hc : 17 < count h dp db δ) :
    phase δ = 0 ∧ dp + winding δ * u h = 0 ∧ db + winding δ * v h = 0 := by
  rw [count_demands] at hc
  have hr : phase δ ∈ List.range 104 := List.mem_range.mpr (by unfold phase; omega)
  have hm := List.mem_eraseDups.mpr (List.count_pos_iff.mp (Nat.lt_trans (by decide) hc))
  have hh := List.all_eq_true.mp (bounded_ok h) (phase δ) hr
  have hb := of_decide_eq_true (List.all_eq_true.mp hh (translation h dp db δ) hm)
  simpa only [translation,Prod.mk.injEq] using hb.resolve_right (Nat.not_le.mpr hc)

theorem count_le_seventeen (h : Drift) (dp db δ : Int) (hp : -1 ≤ dp ∧ dp ≤ 1)
    (hd : ¬(dp = 0 ∧ db = 0 ∧ δ = 0)) : count h dp db δ ≤ 17 := by
  apply Nat.le_of_not_lt
  intro hc
  have he := rigid h dp db δ hc
  cases h <;> simp only [phase,winding,u,v] at he <;> omega

theorem count_identity (h : Drift) : count h 0 0 0 = 104 := by
  cases h <;> decide +kernel

theorem count_eq_104_iff (h : Drift) (dp db δ : Int) (hp : -1 ≤ dp ∧ dp ≤ 1) :
    count h dp db δ = 104 ↔ dp = 0 ∧ db = 0 ∧ δ = 0 := by
  constructor
  · intro e
    by_cases he : dp = 0 ∧ db = 0 ∧ δ = 0
    · exact he
    · have := count_le_seventeen h dp db δ hp he
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact count_identity h

/-- The canonical records of starts (3,1) and (2,4) have these differences.
The reduction of actual walks to the records is checked separately. -/
theorem sharp_example : count .ne (-1) 1 10 = 17 := by decide +kernel
end ReunionGeometry
#print axioms ReunionGeometry.rigid
#print axioms ReunionGeometry.count_le_seventeen
#print axioms ReunionGeometry.count_eq_104_iff
#print axioms ReunionGeometry.sharp_example
