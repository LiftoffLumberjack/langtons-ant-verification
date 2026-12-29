import Shapes
namespace Earlier.Readout
open Ant.Mark (time)
set_option maxHeartbeats 4000000

/-! The variable z here is the earlier chart parameter. These are the
same rows as Ant.Mark.times in their eventual chronological order. -/
def evenBatch (z k : Int) : Six :=
 ⟨time k z 728 (-626) (-48),time k z 856 (-492) (-48),time k z 920 (-331) (-48),
  time k z 984 (-122) (-80),time k z 984 (-78) (-80),time k z 984 (-354) (-48)⟩

def oddBatch (z k : Int) : Six :=
 ⟨time k z 728 (-558) (-80),time k z 728 (-514) (-80),time k z 728 (-682) (-48),
  time k z 856 (-548) (-48),time k z 920 (-387) (-48),time k z 984 (-346) (-48)⟩

theorem nonnegative (j : Nat) : Solved (j:Int) := by
 obtain ⟨z,o,hz,he,law⟩ := late_positive j
 have late := law (100*z+1000) (by omega)
 unfold Ant.param at he
 cases o
 · simp only [Bool.false_eq_true,if_false] at he
   apply solve_six (F:=oddBatch z) (r:=5) late _ (Or.inr rfl)
   · intro k hk
     apply nextTriple
     · simp only [intervals,oddBatch,time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
     · apply readWest
       simp only [intervals,oddBatch,time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
   · intro k t
     simp [oddBatch,Six.mem,Ant.Mark.times,or_assoc,or_left_comm,or_comm]
 · simp only [if_true] at he
   apply solve_six (F:=evenBatch z) (r:=2) late _ (Or.inl rfl)
   · intro k hk
     apply lastTriple
     · simp only [intervals,evenBatch,time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
     · apply readEast
       simp only [intervals,evenBatch,time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
   · intro k t
     simp [evenBatch,Six.mem,Ant.Mark.times,or_assoc,or_left_comm,or_comm]

end Earlier.Readout
