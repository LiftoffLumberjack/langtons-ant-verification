import WordDecode
open Ant Ant.Mark
example (i : Nat) :
    Recurrent (seed (param i)) (code i) ∧
    (∀ d, Recurrent (seed (param i)) d → d ≤ code i) := word_spacing i
example (i j a b : Nat)
    (h : ∀ t, flags (seed (param i)) (a+t) = flags (seed (param j)) (b+t)) :
    i = j ∧ a = b := rigid_flags i j a b h
example : letters = [false,true,false,true,false,false,true,true] := rfl
example : code 0 = 88 ∧ code 1 = 196 ∧ code 9 = 324 ∧ code 10 = 248 := by decide
#print Ant.Mark.letters
#print Ant.Mark.matchesAt
#print Ant.Mark.flags
#print Ant.Mark.Recurrent
#print Ant.Mark.Largest
#print Ant.Mark.code
#check word_spacing
#check rigid_flags
#check flag_difference
#check via_flags
#print axioms Ant.Mark.probe_ok
#print axioms Ant.Mark.classify
#print axioms Ant.Mark.lower
#print axioms Ant.Mark.late
#print axioms Ant.Mark.recurring_upper
#print axioms Ant.Mark.largest_gap
#print axioms Ant.Mark.code_injective
#print axioms Ant.Mark.same_cut
#print axioms Ant.Mark.checkEven
#print axioms Ant.Mark.checkOdd
#print axioms Ant.Mark.word_spacing
#print axioms Ant.Mark.rigid_flags
#print axioms Ant.Mark.flag_difference
#print axioms Ant.Mark.via_flags

example (i d : Nat) : Consecutive (seed (param i)) d ↔ d = 44 ∨ d = code i - 44 :=
 (gaps i d).1
example (d : Nat) : Consecutive (seed (param 0)) d ↔ d = 44 := by
 rw [(gaps 0 d).1]; simp [code]
example (d : Nat) : Consecutive (seed (param 9)) d ↔ d = 44 ∨ d = 280 := by
 rw [(gaps 9 d).1]; rfl
example (d : Nat) : Consecutive (seed (param 10)) d ↔ d = 44 ∨ d = 204 := by
 rw [(gaps 10 d).1]; rfl
#print Ant.Mark.Consecutive
#print Ant.Mark.Scheduled
#print Ant.Mark.times
#check family_schedule
#check gaps
#print axioms Ant.Mark.complete
#print axioms Ant.Mark.exact_schedule
#print axioms Ant.Mark.nearby
#print axioms Ant.Mark.triples
#print axioms Ant.Mark.adjacent
#print axioms Ant.Mark.spectrum
#print axioms Ant.Mark.family_schedule
#print axioms Ant.Mark.gaps

example : decode 88 = 0 ∧ decode 196 = 1 ∧ decode 324 = 9 ∧ decode 248 = 10 := by decide
example (i n : Nat) : ∃ t ≥ n, Trigger (seed (param i)) t := (decoder i).1 n
#print Ant.Mark.Trigger
#print Ant.Mark.Reading
#print Ant.Mark.Decodes
#print Ant.Mark.decode
#check decoder
#check identify_from_reading
#print axioms Ant.Mark.decode_code
#print axioms Ant.Mark.triggers
#print axioms Ant.Mark.eventual_reading
#print axioms Ant.Mark.reads_code
#print axioms Ant.Mark.decoder
#print axioms Ant.Mark.identify_from_reading
