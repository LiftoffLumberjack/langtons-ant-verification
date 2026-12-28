import Family
open Ant

-- Re-elaborate the public interface in a new Lean process.
example : Family original := infinite_family
example : Family denseFamily := all_parameters
example (i j a b : Nat) (ne : i ≠ j) :
    ∃ k : Nat, readAt (fun p => decide (p ∈ original i)) (a+k) ≠
               readAt (fun p => decide (p ∈ original j)) (b+k) :=
  infinite_family.2 i j ne a b

#print Ant.base
#print Ant.marks
#print Ant.original
#print Ant.Family
#print Ant.Covers
#print Ant.BoundedVisits
#print Ant.Different
#print Ant.readAt
#print Ant.run
#print Ant.step
#print Ant.turn
#check Ant.statement
#check Ant.infinite_family
#check Ant.all_parameters
#check Ant.many_in_box
#check Ant.rigid_tails
#check Ant.no_period
#check Ant.attained

#print axioms Ant.Valid.fits
#print axioms Ant.exhaustive
#print axioms Ant.global_sound
#print axioms Ant.identify
#print axioms Ant.sixteen
#print axioms Ant.Good.family
#print axioms Ant.certificate
#print axioms Ant.first
#print axioms Ant.witnesses
#print axioms Ant.verified
#print axioms Ant.infinite_family
#print axioms Ant.statement
#print axioms Ant.all_parameters
#print axioms Ant.rigid_tails
#print axioms Ant.many_in_box
#print axioms Ant.no_period
#print axioms Ant.attained
