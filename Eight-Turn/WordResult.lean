import WordRigid
import WordEven
import WordOdd
import Certificate

/-!
# The starts of RLRLRRLL identify the walk

This argument uses the visit tables but does not require the proof based on
nine-visit columns. Flags report just whether the word begins now.
-/
namespace Ant.Mark
set_option maxHeartbeats 2000000

theorem word_spacing (i : Nat) : Largest (seed (param i)) (code i) := by
 obtain ⟨z,hz,e|e⟩ := phase i
 · have c : code i = (span false z).toNat := by
     unfold param at e
     simp only [code,span,Bool.false_eq_true,if_false]
     split <;> omega
   rw [e,c]
   exact largest_gap (even_verified.valid hz) checkEven hz
 · have c : code i = (span true z).toNat := by
     unfold param at e
     simp only [code,span,if_true]
     split <;> omega
   rw [e,c]
   exact largest_gap (odd_verified.valid hz) checkOdd hz

theorem rigid_flags (i j a b : Nat)
    (h : ∀ t, flags (seed (param i)) (a+t) = flags (seed (param j)) (b+t)) :
    i = j ∧ a = b := by
 have e := code_injective (code_eq (word_spacing i) (word_spacing j) h)
 subst j
 exact ⟨rfl,same_cut (word_spacing i) h⟩

theorem flag_difference (i j a b : Nat) (h : i ≠ j ∨ a ≠ b) (N : Nat) :
    ∃ k ≥ N, flags (seed (param i)) (a+k) ≠ flags (seed (param j)) (b+k) := by
 apply Classical.byContradiction
 intro hn
 have e : ∀ k, flags (seed (param i)) (a+N+k) = flags (seed (param j)) (b+N+k) := by
   intro k
   rw [Nat.add_assoc,Nat.add_assoc]
   exact Classical.byContradiction (fun he => hn ⟨N+k,by omega,he⟩)
 have t := rigid_flags i j (a+N) (b+N) e
 omega

theorem via_flags (i j a b : Nat) (h : Same (seed (param i)) (seed (param j)) a b) :
    i = j ∧ a = b :=
 rigid_flags i j a b (flags_of_turns h)

end Ant.Mark
