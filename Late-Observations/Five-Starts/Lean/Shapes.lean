import Six

/-!
When the triple comes at the end of a group of six, the unique matching
offset is 2. When it starts the next group, the matching offset is 5.
Two failed alignments can have an inner gap of 44 but either the left
or right neighbor is then too small.
-/
namespace Earlier.Readout
set_option maxHeartbeats 4000000

theorem lastTriple {x y : Six} {n : Int}
 (bound : 44 < x.a ∧ 44 < x.b ∧ x.d+x.e < x.c ∧ 44 ≤ x.d ∧ 44 ≤ x.e ∧
          x.d+x.e < x.f ∧ 44 < y.a ∧ 44 < y.b ∧ 44 < y.c)
 (ok : trial x.c x.d x.e x.f = some n) :
 x.positive ∧ checks x y n 2 := by
 refine ⟨by unfold Six.positive;omega, noSmall (by omega) (by omega),?_,ok,?_,
    noSmall (by omega) (by omega),noSmall (by omega) (by omega)⟩
 · rw [trial,if_neg (by omega)]
 · rw [trial,if_neg (by omega)]

theorem nextTriple {x y : Six} {n : Int}
 (bound : 44 ≤ x.a ∧ 44 ≤ x.b ∧ x.a+x.b < x.c ∧ 44 < x.d ∧ 44 < x.e ∧
          y.a+y.b < x.f ∧ 44 ≤ y.a ∧ 44 ≤ y.b ∧ y.a+y.b < y.c)
 (ok : trial x.f y.a y.b y.c = some n) :
 x.positive ∧ checks x y n 5 := by
 refine ⟨by unfold Six.positive;omega, ?_, noSmall (by omega) (by omega),
    noSmall (by omega) (by omega),noSmall (by omega) (by omega),?_,ok⟩
 · rw [trial,if_neg (by omega)]
 · rw [trial,if_neg (by omega)]

theorem readEast {p g h q n : Int}
    (a : p < q ∧ g+h < p ∧ g=44 ∧ h=44+16*n ∧ 0 ≤ n) :
    trial p g h q = some n := by
 rw [trial,if_pos (by omega),if_pos (by omega),if_pos (by omega)]
 congr 1;omega

theorem readWest {p g h q n : Int}
    (a : q < p ∧ g+h < q ∧ g=44 ∧ h=136+16*n ∧ 0 ≤ n) :
    trial p g h q = some n := by
 rw [trial,if_pos (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)]
 congr 1;omega

theorem readNegEnd {p g h q n : Int}
    (a : p < q ∧ g+h < p ∧ h=44 ∧ g= -72-16*n ∧ n ≤ -14) :
    trial p g h q = some n := by
 rw [trial,if_pos (by omega),if_pos (by omega),if_neg (by omega)]
 congr 1;omega

theorem readNegBegin {p g h q n : Int}
    (a : q < p ∧ g+h < q ∧ h=44 ∧ g= -164-16*n ∧ n ≤ -13) :
    trial p g h q = some n := by
 rw [trial,if_pos (by omega),if_neg (by omega),if_pos (by omega),if_pos (by omega)]
 congr 1;omega
end Earlier.Readout
