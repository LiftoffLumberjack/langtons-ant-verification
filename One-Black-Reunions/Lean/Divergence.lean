import Semantics

/-! Different drifts eventually separate along at least one coordinate. -/

namespace ReunionGeometry

private def probe (h : Drift) (i : Nat) : Pose :=
  (walk h)[i]?.getD ⟨0,0,'E'⟩

private def bounded (a : Pose) : Bool :=
  decide (-9 ≤ a.x ∧ a.x ≤ 9 ∧ -9 ≤ a.y ∧ a.y ≤ 9)

private theorem positions_checked (h : Drift) :
    ((List.range 104).all fun i => bounded (probe h i)) = true := by
  cases h <;> decide +kernel

private theorem positions (h : Drift) (n : Int) :
    let a := probe h (n % 104).toNat
    (-9 ≤ a.x ∧ a.x ≤ 9 ∧ -9 ≤ a.y ∧ a.y ≤ 9) := by
  have hi : (n % 104).toNat ∈ List.range 104 := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp (positions_checked h) _ hi)

/-- In a coordinate with opposite drift signs the two period indices add.
The within-period offsets contribute at most 52·18, the remainders at most 206. -/
theorem last_time_bound {h j : Drift} (hd : h ≠ j) (p b G q c F t : Int)
    (he : highway h p b G t = highway j q c F t) :
    2*t ≤ G + F + 52*((q-p).natAbs + (c-b).natAbs : Int) + 1142 := by
  have hx := congrArg Pose.x he
  have hy := congrArg Pose.y he
  let a := probe h ((t-G) % 104).toNat
  let d := probe j ((t-F) % 104).toNat
  change p + a.x + (t-G)/104 * u h = q + d.x + (t-F)/104 * u j at hx
  change b + a.y + (t-G)/104 * v h = c + d.y + (t-F)/104 * v j at hy
  dsimp only [a,d] at hx hy
  have ha := positions h (t-G)
  have hd' := positions j (t-F)
  have hq : -((q-p).natAbs:Int) ≤ q-p ∧ q-p ≤ ((q-p).natAbs:Int) := by omega
  have hc : -((c-b).natAbs:Int) ≤ c-b ∧ c-b ≤ ((c-b).natAbs:Int) := by omega
  cases h <;> cases j <;> simp only [u,v,ne_eq,not_true_eq_false] at hx hy hd <;> omega

theorem different_drifts {h j : Drift} (hd : h ≠ j) (p b G q c F : Int) :
    ∃ t₀ : Int, ∀ t ≥ t₀, highway h p b G t ≠ highway j q c F t := by
  refine ⟨(G + F + 52*((q-p).natAbs + (c-b).natAbs : Int) + 1142) / 2 + 1, ?_⟩
  intro t ht he
  have := last_time_bound hd p b G q c F t he
  omega

end ReunionGeometry

#print axioms ReunionGeometry.different_drifts
