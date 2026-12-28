import Certificate
import Boundary

/-!
# The two interlaced families of sixteen-mark plane covers

Project initiated by Payden Miller. OpenAI Codex developed the proof and code.
Bartosz Naskręcki's agent (Claude Code) suggested the intermediate phase.
This private extension includes the exact threshold along the even progression.
-/
namespace Ant

theorem combined_family : Family combined :=
 family_of_certificates param (by intro i; unfold param; omega)
    (fun i => (checked i).1) (by intro i j h; unfold param; omega)

theorem attained (i : Nat) :
    (∃ t, ∀ s ≥ t, (run (seed (param i)) s).hits (-2,2) = 1) ∧
    (∃ t, ∀ s ≥ t, (run (seed (param i)) s).hits (-1,-4) = 12) :=
 (checked i).2

theorem rigid_tails (i j a b : Nat)
    (e : Same (seed (param i)) (seed (param j)) a b) :
    i = j ∧ a = b := by
 have h := rigid (checked i).1 (checked j).1 (by unfold param; omega)
    (by unfold param; omega) e
 unfold param at h
 omega

/-- Even two different cuts of the same walk disagree infinitely often. -/
theorem late_difference (i j a b : Nat) (h : i ≠ j ∨ a ≠ b) (N : Nat) :
    ∃ k ≥ N, readAt (seed (param i)) (a+k) ≠ readAt (seed (param j)) (b+k) := by
 apply Classical.byContradiction
 intro hn
 have e : Same (seed (param i)) (seed (param j)) (a+N) (b+N) := by
   intro k
   rw [Nat.add_assoc,Nat.add_assoc]
   exact Classical.byContradiction (fun he => hn ⟨N+k,by omega,he⟩)
 have t := rigid_tails i j (a+N) (b+N) e
 omega

/-- The original family published on GitHub and the suggested shift. -/
def published (i : Nat) := marks (56 + 4*(i:Int))
def twin (i : Nat) := marks (58 + 4*(i:Int))

theorem interlace (i : Nat) :
    published i = combined (9+2*i) ∧ twin i = combined (10+2*i) := by
 unfold published twin combined param
 constructor <;> congr 1 <;> omega

theorem subfamily (f : Nat → List Pt) (a : Nat) (e : ∀ i, f i = combined (a+2*i)) :
    Family f := by
 constructor
 · intro i; rw [e]; exact combined_family.1 _
 · intro i j ne; rw [e,e]; exact combined_family.2 _ _ (by omega)

theorem published_family : Family published := subfamily published 9 (fun i => (interlace i).1)
theorem twin_family : Family twin := subfamily twin 10 (fun i => (interlace i).2)

theorem disjoint_tails (i j : Nat) :
    Different (fun p => decide (p ∈ published i)) (fun p => decide (p ∈ twin j)) := by
 rw [(interlace i).1,(interlace j).2]
 exact combined_family.2 _ _ (by omega)

/-- Exact onset of uninterrupted coverage along w = 2j.
    No assertion is made that every individual j below 19 fails. -/
theorem exact_onset (k : Int) :
    (∀ j : Int, k ≤ j → Covers (seed (2*j))) ↔ 19 ≤ k := by
 constructor
 · intro h
   by_cases h0 : k ≤ 18
   · exact False.elim (previous_fails (h 18 h0))
   · omega
 · intro hk j hj
   have e : 2*j = param (j-19).toNat := by unfold param; omega
   rw [e]
   exact (checked _).1.full

theorem statement :
    (∀ i : Nat, (combined i).length = 16 ∧ (combined i).Nodup ∧
       (∀ p : Pt, ∃ t : Nat, (run (fun q => decide (q ∈ combined i)) t).p = p) ∧
       (∀ p : Pt, ∃ n : Nat, 1 ≤ n ∧ n ≤ 12 ∧ ∃ t, ∀ s ≥ t,
        (run (fun q => decide (q ∈ combined i)) s).hits p = n)) ∧
    (∀ i j a b : Nat, i ≠ j ∨ a ≠ b → ∀ N : Nat, ∃ k ≥ N,
        readAt (fun q => decide (q ∈ combined i)) (a+k) ≠
        readAt (fun q => decide (q ∈ combined j)) (b+k)) :=
 ⟨combined_family.1,late_difference⟩
end Ant
