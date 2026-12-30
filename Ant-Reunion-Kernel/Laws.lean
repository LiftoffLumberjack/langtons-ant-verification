import Bridge

/-! Consequences stated on the original dynamics, using only natural times. -/
namespace Reunion
open AntSurgery
set_option autoImplicit false

theorem unique_frequency {a b : World} {n m : Nat}
    (hn : Frequency a b n) (hm : Frequency a b m) : n = m := by
  obtain ⟨T,hT⟩ := hn
  obtain ⟨U,hU⟩ := hm
  exact (hT (max T U) (by omega)).symm.trans (hU _ (by omega))

/-- This equivalence holds even before assuming either ant reaches a highway. -/
theorem full_iff (a b : World) : Frequency a b 104 ↔ Synchronize a b := by
  constructor
  · rintro ⟨T,h⟩
    refine ⟨T,fun t ht => ?_⟩
    have ha := h t ht
    unfold meetings at ha
    have hc := List.countP_eq_length.mp (ha.trans (List.length_range (n:=104)).symm)
    simpa only [Nat.add_zero,decide_eq_true_eq] using hc 0 (List.mem_range.mpr (by decide))
  · rintro ⟨T,h⟩
    refine ⟨T,fun t ht => ?_⟩
    unfold meetings
    apply Eq.trans _ (List.length_range (n:=104))
    apply List.countP_eq_length.mpr
    intro i _
    exact decide_eq_true (h _ (by omega))

/-- An unbounded sequence of windows with at least 18 equal poses is
equivalent to eventual permanent equality. A single early window is insufficient. -/
theorem recurrent_eighteen (a b : World) (ha : Highway a) (hb : Highway b) :
    (∀ N : Nat, ∃ t ≥ N, 18 ≤ meetings a b t) ↔ Synchronize a b := by
  constructor
  · intro frequent
    obtain ⟨T,n,stable,low | high⟩ := highway_gap a b ha hb
    · obtain ⟨t,ht,gt⟩ := frequent T
      have := stable t ht
      omega
    · exact ⟨T,high.2⟩
  · intro sync N
    obtain ⟨T,h⟩ := (full_iff a b).mpr sync
    exact ⟨max N T, by omega, by rw [h _ (by omega)]; decide⟩

end Reunion
#print axioms Reunion.full_iff
#print axioms Reunion.recurrent_eighteen
