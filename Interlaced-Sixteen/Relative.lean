import Family
import Symbol
namespace Ant
/-- Even the unlabeled same/switch sequence determines both indices. -/
theorem rigid_bits (i j a b : Nat)
    (h : ∀ k, repeatBit (seed (param i)) (a+k) = repeatBit (seed (param j)) (b+k)) :
    i = j ∧ a = b := by
 obtain ⟨k,hk⟩ := regain i j a b (checked i).1
 have t := rigid_tails i j (a+k) (b+k) (restore h hk)
 omega

theorem bit_difference (i j a b : Nat) (h : i ≠ j ∨ a ≠ b) (N : Nat) :
    ∃ k ≥ N, repeatBit (seed (param i)) (a+k) ≠ repeatBit (seed (param j)) (b+k) := by
 apply Classical.byContradiction
 intro hn
 have e : ∀ k, repeatBit (seed (param i)) (a+N+k) = repeatBit (seed (param j)) (b+N+k) := by
   intro k
   rw [Nat.add_assoc,Nat.add_assoc]
   exact Classical.byContradiction (fun he => hn ⟨N+k,by omega,he⟩)
 have t := rigid_bits i j (a+N) (b+N) e
 omega
end Ant
