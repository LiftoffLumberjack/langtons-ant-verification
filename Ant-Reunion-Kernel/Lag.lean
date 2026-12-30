import CommonPath
import Witness0

namespace Reunion
open AntSurgery ReunionGeometry
set_option autoImplicit false

theorem lag_frequency {a b : World} {L : Int} (ha : Highway a) (h : Lag a b L) :
    ∃ d, Frequency a b (count d 0 0 (-L)) := by
  obtain ⟨d,x,y,G,A,_,ht⟩ := actual_tail a ha
  obtain ⟨U,hU⟩ := h
  refine ⟨d, max U (max A.toNat (A-L).toNat), fun t hT => ?_⟩
  have hc := count_block d x y G x y (G-L) t
  rw [Int.sub_self,Int.sub_self,show G-L-G = -L by omega] at hc
  rw [same_count,hc]
  apply List.countP_congr
  intro i _
  have he := (hU (t+i) (by omega)).2
  have hb : route b ((t:Int)+i) = route a ((t:Int)+i+L) := by
    simp only [route, ← Int.natCast_add, Int.toNat_natCast, he]
  have sh : highway d x y G ((t:Int)+i+L) = highway d x y (G-L) ((t:Int)+i) := by
    unfold highway
    rw [show (t:Int)+i+L-G = (t:Int)+i-(G-L) by omega]
  rw [hb,ht _ (by omega),ht _ (by omega),sh]

/-- A fixed time shift cuts the nonsynchronous bound to 14. -/
theorem shared_values {a b : World} {L : Int} {n : Nat}
    (ha : Highway a) (h : Lag a b L) (hf : Frequency a b n) :
    (n ≤ 9 ∨ n = 14 ∨ n = 104) ∧
    (n = 14 ↔ L.natAbs = 4 ∨ L.natAbs = 8) ∧ (n = 104 ↔ L = 0) := by
  obtain ⟨d,hd⟩ := lag_frequency ha h
  rw [unique_frequency hf hd]
  exact lag_values d L

/-- This check is deliberately small and independent of the global certificate. -/
private theorem first_highway : Highway (start [(3,1)]) := by
  let r : Grid.Record := ⟨4,5,21,⟨717,6,1⟩⟩
  have hv : Grid.one r 7 6 = true := by decide +kernel
  exact r.finish.highway [Grid.placed r 7 6] (Grid.one_sound r 7 6 hv)

theorem sharp_separate : Frequency (start [(3,1)]) (start [(2,4)]) 17 ∧
    ¬ Shared (start [(3,1)]) (start [(2,4)]) := by
  refine ⟨witness_17, ?_⟩
  rintro ⟨L,hL⟩
  have h := (shared_values first_highway hL witness_17).1
  omega

end Reunion
#print axioms Reunion.shared_values
#print axioms Reunion.sharp_separate
