import Cert1.Certified1
import CertificateGap

/-!
# The equal-time reunion theorem, from the ant rule

The two boards are separate. Each run starts at (0,0) heading north.
A meeting at time t means the same square and same incoming direction
after exactly t completed moves. The time of a match is counted even
when either adjacent time is also a match.
-/
namespace Reunion
open AntSurgery
set_option autoImplicit false

/-- No assumption about a highway, an onset time or a coordinate bound.
Either input may also be the empty list. -/
theorem at_most_one (S R : List Square) (hs : S.length ≤ 1) (hr : R.length ≤ 1) :
    ∃ T n : Nat, (∀ t ≥ T, meetings (start S) (start R) t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, pose (start S) t = pose (start R) t)) :=
  from_certificate Cert1.cert1 S R hs hr

/-- The theorem for arbitrary single black squares, in the original coordinates. -/
theorem one_square_reunion (z w : Square) :
    ∃ T n : Nat, (∀ t ≥ T, meetings (start [z]) (start [w]) t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, pose (start [z]) t = pose (start [w]) t)) :=
  at_most_one [z] [w] (by simp) (by simp)

/-- Infinitely many windows with 18 matches force synchronization. -/
theorem threshold (z w : Square) :
    (∀ N : Nat, ∃ t ≥ N, 18 ≤ meetings (start [z]) (start [w]) t) ↔
    Synchronize (start [z]) (start [w]) :=
  force_from_certificate Cert1.cert1 [z] [w] (by simp) (by simp)

end Reunion

#print axioms Cert1.all_one_square_highway
#print axioms Reunion.at_most_one
#print axioms Reunion.one_square_reunion
#print axioms Reunion.threshold
