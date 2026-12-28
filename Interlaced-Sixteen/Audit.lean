import Divergence
import Relative
open Ant

-- Public interface evaluated from a new process.
example : Family combined := combined_family
example : Family published := published_family
example : Family twin := twin_family
example (i j a b N : Nat) (h : i ≠ j ∨ a ≠ b) :
    ∃ k ≥ N, readAt (fun p => decide (p ∈ combined i)) (a+k) ≠
             readAt (fun p => decide (p ∈ combined j)) (b+k) :=
  late_difference i j a b h N
example (i j : Nat) :
    Different (fun p => decide (p ∈ published i)) (fun p => decide (p ∈ twin j)) :=
 disjoint_tails i j

#print Ant.base
#print Ant.marks
#print Ant.param
#print Ant.combined
#print Ant.published
#print Ant.twin
#print Ant.seed
#print Ant.Family
#print Ant.Covers
#print Ant.BoundedVisits
#print Ant.Different
#print Ant.readAt
#print Ant.repeatBit
#print Ant.run
#print Ant.step
#print Ant.turn
#check Ant.triple
#check Ant.interlace
#check Ant.statement
#check Ant.combined_family
#check Ant.attained
#check Ant.rigid_tails
#check Ant.bit_difference
#check Ant.disjoint_tails
#check Ant.box_count
#check Ant.exact_onset
#check Ant.previous_highway
#check Ant.between_fails
#print axioms Ant.Valid.fits
#print axioms Ant.exhaustive
#print axioms Ant.global_sound
#print axioms Ant.identify
#print axioms Ant.sixteen
#print axioms Ant.family_of_certificates
#print axioms Ant.Even.chunkA
#print axioms Ant.Even.chunkB
#print axioms Ant.Odd.chunkA
#print axioms Ant.Odd.chunkB
#print axioms Ant.Even.initial
#print axioms Ant.Odd.initial
#print axioms Ant.checked
#print axioms Ant.statement
#print axioms Ant.combined_family
#print axioms Ant.twin_family
#print axioms Ant.published_family
#print axioms Ant.disjoint_tails
#print axioms Ant.late_difference
#print axioms Ant.rigid_tails
#print axioms Ant.attained
#print axioms Ant.radius
#print axioms Ant.box_count
#print axioms Ant.no_mirror
#print axioms Ant.rigid_bits
#print axioms Ant.bit_difference
#print axioms Fast.escape
#print axioms Fast.view_run
#print axioms Ant.previous_highway
#print axioms Ant.between_highway
#print axioms Ant.between_fails
#print axioms Ant.previous_fails
#print axioms Ant.exact_onset

#check Ant.first_disagreement
#check Ant.original_twin
#print Ant.clock
#print Ant.firstTime
#print axioms Ant.first_disagreement
#print axioms Ant.original_twin
#print axioms Ant.firstTime_strict
#print axioms Ant.timingEven
#print axioms Ant.timingOdd
