import Recording
namespace Earlier.Readout

private theorem upper (k : Nat) (d : List Bool → Int) :
    ∃ M : Int, ∀ b : List Bool, b.length = k → d b ≤ M := by
 induction k generalizing d with
 | zero =>
   refine ⟨d [],?_⟩
   intro b h
   have e : b = [] := List.length_eq_zero_iff.mp h
   rw [e]
   omega
 | succ k ih =>
   obtain ⟨m,hm⟩ := ih (fun b => d (false::b))
   obtain ⟨r,hr⟩ := ih (fun b => d (true::b))
   refine ⟨max m r,?_⟩
   rintro (_|⟨a,b⟩) h
   · simp at h
   simp only [List.length_cons,Nat.succ.injEq] at h
   cases a
   · exact Int.le_trans (hm b h) (Int.le_max_left _ _)
   · exact Int.le_trans (hr b h) (Int.le_max_right _ _)

/-- Even if the board is known, no fixed number of raw turns suffices
to identify the absolute cut for all sufficiently late cuts. -/
theorem no_uniform_length (n : Int) (d : List Bool → Option (Int × Int)) (L N : Nat) :
    ∃ c ≥ N, d (record n c L) ≠ some (n,(c:Int)) := by
 obtain ⟨m,h⟩ := upper L (fun tape => ((d tape).getD (0,0)).2)
 let c := N + m.natAbs + 1
 refine ⟨c,by unfold c;omega,?_⟩
 intro e
 have b := h (record n c L) (by simp [record])
 rw [e] at b
 change (c : Int) ≤ m at b
 unfold c at b
 omega

/-- No fixed raw length identifies every nonnegative index, even with
arbitrarily late cutoffs chosen separately for each board. -/
theorem no_uniform_index (d : List Bool → Option Int) (L : Nat) :
    ∃ n : Int, 0 ≤ n ∧ ∀ c : Nat, d (record n c L) ≠ some n := by
 obtain ⟨m,h⟩ := upper L (fun tape => (d tape).getD 0)
 let n : Int := m.natAbs + 1
 refine ⟨n,by unfold n;omega,?_⟩
 intro c e
 have b := h (record n c L) (by simp [record])
 rw [e] at b
 change n ≤ m at b
 unfold n at b
 omega
end Earlier.Readout
#print axioms Earlier.Readout.no_uniform_index
#print axioms Earlier.Readout.no_uniform_length
