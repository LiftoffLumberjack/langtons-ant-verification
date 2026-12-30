import AntSurgery.Sheets
import Laws

/-! The only input needed from the one-square certificate is a proof of
AntSurgery.Certified 1 on a list of nodes. This module is independent of
the particular list and of the computations that verified its entries. -/
namespace Reunion
open AntSurgery
set_option autoImplicit false

/-- A reusable version, including empty boards and arbitrary K. -/
theorem from_certificate {K : Nat} {tree : List (Node × How)}
    (cert : Certified K tree) (S R : List Square)
    (hs : S.length ≤ K) (hr : R.length ≤ K) :
    ∃ T n : Nat, (∀ t ≥ T, meetings (start S) (start R) t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, pose (start S) t = pose (start R) t)) :=
  highway_gap _ _ (cert.highway S hs) (cert.highway R hr)

theorem force_from_certificate {K : Nat} {tree : List (Node × How)}
    (cert : Certified K tree) (S R : List Square)
    (hs : S.length ≤ K) (hr : R.length ≤ K) :
    (∀ N : Nat, ∃ t ≥ N, 18 ≤ meetings (start S) (start R) t) ↔
    Synchronize (start S) (start R) :=
  recurrent_eighteen _ _ (cert.highway S hs) (cert.highway R hr)

end Reunion
#print axioms Reunion.from_certificate
#print axioms Reunion.force_from_certificate
