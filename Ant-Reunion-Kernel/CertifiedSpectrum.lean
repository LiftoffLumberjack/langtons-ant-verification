import Groups
import Early
import CertificateGap
import Spectrum

/-! Only the instantiation of the certificate is external to this module. -/
namespace Reunion
open AntSurgery
set_option autoImplicit false

/-- Exact frequency spectrum for two distinct initial sets with at most K cells,
provided a K-square AntSurgery certificate exists. The examples need only one. -/
theorem spectrum_from_certificate {K : Nat} {tree : List (Node × How)}
    (cert : Certified K tree) (hK : 1 ≤ K) (n : Nat) :
    (∃ S R : List Square, S.length ≤ K ∧ R.length ≤ K ∧
      (∃ z, z ∈ S ∧ z ∉ R) ∧ Frequency (start S) (start R) n) ↔
      (n ≤ 17 ∨ n = 104) := by
  constructor
  · rintro ⟨S,R,hs,hr,_,hf⟩
    obtain ⟨T,m,hm,h⟩ := from_certificate cert S R hs hr
    have eqn : n = m := unique_frequency hf ⟨T,hm⟩
    rw [eqn]
    exact h.imp_right And.left
  · intro h
    obtain ⟨z,w,ne,e⟩ := all_examples h
    exact ⟨[z],[w],hK,hK,⟨z,by simp,by simp [ne]⟩,e⟩

theorem single_square_spectrum {tree : List (Node × How)}
    (cert : Certified 1 tree) (n : Nat) : Attained n ↔ (n ≤ 17 ∨ n = 104) := by
  refine ⟨?_,all_examples⟩
  rintro ⟨z,w,ne,h⟩
  exact (spectrum_from_certificate cert (by decide) n).mp
    ⟨[z],[w],by simp,by simp,⟨z,by simp,by simp [ne]⟩,h⟩

end Reunion
#print axioms Reunion.spectrum_from_certificate
#print axioms Reunion.single_square_spectrum
