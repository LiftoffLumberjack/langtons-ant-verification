import Phase
namespace Earlier.Readout
set_option maxHeartbeats 5000000

variable {D : Int → Int → Int → Int → Option (Int × Int)}

theorem recover_positive (inv : Formula D) (j : Nat) : SolvedFive (j:Int) D := by
 obtain ⟨z,o,hz,e,law⟩ := late_positive j
 have h := law (100*z+1000) (by omega)
 unfold Ant.param at e
 cases o
 · simp only [Bool.false_eq_true,if_false] at e
   have g : Enumerates (j:Int) (series (oddBatch z) (100*z+1000)) := by
     refine enumerate h ?_ ?_
     · intro k t
       simp [oddBatch,Six.mem,Ant.Mark.times,or_assoc,or_left_comm,or_comm]
     · intro k hk
       simp only [Six.positive,intervals,oddBatch,Ant.Mark.time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
   rw [show (j:Int) = indexOf .odd (z-10) by simp only [indexOf];omega] at g ⊢
   apply recoverable (K:=100*z+1000) inv
   change Enumerates _ (series (oddBatch (10+(z-10))) (100*z+1000))
   rw [show 10+(z-10)=z by omega]
   exact g
 · simp only [if_true] at e
   have g : Enumerates (j:Int) (series (evenBatch z) (100*z+1000)) := by
     refine enumerate h ?_ ?_
     · intro k t
       simp [evenBatch,Six.mem,Ant.Mark.times,or_assoc,or_left_comm,or_comm]
     · intro k hk
       simp only [Six.positive,intervals,evenBatch,Ant.Mark.time,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
       omega
   rw [show (j:Int) = indexOf .even (z-10) by simp only [indexOf];omega] at g ⊢
   apply recoverable (K:=100*z+1000) inv
   change Enumerates _ (series (evenBatch (10+(z-10))) (100*z+1000))
   rw [show 10+(z-10)=z by omega]
   exact g

theorem recover_early (inv : Formula D) (n : Int) (h : n = -18 ∨ n = -16 ∨ n = -14) :
    SolvedFive n D := by
 have hm : n ∈ indices := by simp [indices];omega
 have eq : Mark.coeffs n = endRows n := by rcases h with rfl|rfl|rfl <;> decide
 have g : Enumerates n (series (sorted (endRows n)) 1000) := by
   refine enumerate (late_seven hm (by decide)) ?_ ?_
   · intro k t
     simp [Mark.times,eq,endRows,sorted,Six.mem]
   · intro k hk
     simp only [Six.positive,intervals,sorted,endRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
 have en : n = indexOf .earlierEven ((n+18)/2) := by simp only [indexOf];omega
 conv => lhs; rw [en]
 apply recoverable (K:=1000) inv
 change Enumerates (indexOf .earlierEven ((n+18)/2)) (series (sorted (endRows (indexOf .earlierEven ((n+18)/2)))) 1000)
 rw [←en]
 exact g

theorem recover_other (inv : Formula D) (n : Int) (h : n = -17 ∨ n = -15 ∨ n = -13) :
    SolvedFive n D := by
 have hm : n ∈ indices := by simp [indices];omega
 have eq : Mark.coeffs n = beginRows n := by rcases h with rfl|rfl|rfl <;> decide
 have g : Enumerates n (series (sorted (beginRows n)) 1000) := by
   refine enumerate (late_seven hm (by decide)) ?_ ?_
   · intro k t
     simp [Mark.times,eq,beginRows,sorted,Six.mem]
   · intro k hk
     simp only [Six.positive,intervals,sorted,beginRows,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
     omega
 have en : n = indexOf .earlierOdd ((n+17)/2) := by simp only [indexOf];omega
 conv => lhs; rw [en]
 apply recoverable (K:=1000) inv
 change Enumerates (indexOf .earlierOdd ((n+17)/2)) (series (sorted (beginRows (indexOf .earlierOdd ((n+17)/2)))) 1000)
 rw [←en]
 exact g

theorem recover_any (inv : Formula D) (n : Int) (h : Mark.domain n) :
    SolvedFive n D := by
 rcases h with hn|hn
 · simp [indices] at hn
   by_cases e : n= -4
   · subst n
     exact recoverable (l:=.isolated) (u:=0) (K:=40) inv enum4
   by_cases u : n = -18 ∨ n = -16 ∨ n = -14
   · exact recover_early inv n u
   exact recover_other inv n (by omega)
 · simpa only [Int.toNat_of_nonneg hn] using recover_positive inv n.toNat
end Earlier.Readout
