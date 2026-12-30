import Reunions
import CertifiedSpectrum

namespace Reunion
open AntSurgery
set_option autoImplicit false

/-- Exactly these frequencies occur, even with distinct initial black cells. -/
theorem exact_spectrum (n : Nat) : Attained n ↔ (n ≤ 17 ∨ n = 104) :=
  single_square_spectrum Cert1.cert1 n

/-- Explicit statement of the gap at fixed absolute times. -/
theorem forbidden (z w : Square) (n : Nat) (lo : 18 ≤ n) (hi : n < 104) :
    ¬ Frequency (start [z]) (start [w]) n := by
  intro hw
  obtain ⟨T,m,hm,h⟩ := one_square_reunion z w
  have eqn : n = m := unique_frequency hw ⟨T,hm⟩
  omega


/-- All single-square pairs on a common route have the following restriction. -/
theorem one_square_lag (z w : Square) (L : Int) (n : Nat)
    (h : Lag (start [z]) (start [w]) L)
    (hf : Frequency (start [z]) (start [w]) n) :
    (n ≤ 9 ∨ n = 14 ∨ n = 104) ∧
    (n = 14 ↔ L.natAbs = 4 ∨ L.natAbs = 8) ∧ (n = 104 ↔ L = 0) :=
  shared_values (Cert1.all_one_square_highway [z] (by simp)) h hf

/-- Any nonempty finite number of independent boards, each with at most
one black square. There are no hypotheses on eventual behavior. -/
theorem finite_reunion (S : List Square) (ss : List (List Square))
    (hs : S.length ≤ 1) (hall : ∀ R ∈ ss, R.length ≤ 1) :
    ∃ T n : Nat, (∀ t ≥ T, window (joint (start S) (ss.map start)) t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, ∀ b ∈ ss.map start, pose (start S) t = pose b t)) := by
  refine finite_gap (start S) (Cert1.all_one_square_highway S hs) (ss.map start) ?_
  intro b hb
  obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hb
  exact Cert1.all_one_square_highway R (hall R hr)


end Reunion
#print axioms Reunion.exact_spectrum
#print axioms Reunion.forbidden

#print axioms Reunion.one_square_lag
#print axioms Reunion.finite_reunion
