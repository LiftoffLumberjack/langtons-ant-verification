import OddSetup
/-!
The conclusion is expressed directly in terms of the unmodified
Langton dynamics on Diagonal.atX x. The only input to combine is an
escape proof for odd coordinates. The even-coordinate theorem also
supplies the sharp visit bounds and witnesses on the covering boards.
-/
namespace Earlier.OddSetup
open Diagonal (atX)
set_option maxHeartbeats 4000000

def Combined (x : Int) : Prop :=
 (added x ++ base).length = 16 ∧ (added x ++ base).Nodup ∧
 ((∀ p : Pt, ∃ t : Nat, (run (atX x) t).p = p) ↔
   x%2 = 0 ∧ (12 ≤ x ∨ (-24 ≤ x ∧ x ≤ -14) ∨ x = 4)) ∧
 ((∃ (T : Nat) (d : Pt), (d.1 = 2 ∨ d.1 = -2) ∧ (d.2 = 2 ∨ d.2 = -2) ∧
   ∀ t : Nat, T ≤ t →
     let a := run (atX x) t
     let b := run (atX x) (t+104)
     b.p = (a.p.1+d.1,a.p.2+d.2) ∧ b.d = a.d ∧ b.read (atX x) = a.read (atX x)) ↔
   ¬ (x%2 = 0 ∧ (12 ≤ x ∨ (-24 ≤ x ∧ x ≤ -14) ∨ x = 4))) ∧
 ((∀ p : Pt, ∃ t : Nat, (run (atX x) t).p = p) →
   (∀ p : Pt, ∃ k : Nat, 1 ≤ k ∧ k ≤ 12 ∧ ∃ T : Nat, ∀ t ≥ T, (run (atX x) t).hits p = k) ∧
   (∃ T : Nat, ∀ t ≥ T, (run (atX x) t).hits (-2,2) = 1) ∧
   (∃ T : Nat, ∀ t ≥ T, (run (atX x) t).hits (-1,-4) = 12))

theorem combine (odd : ∀ x : Int, x%2 = 1 → Escapes x) (x : Int) : Combined x := by
 refine ⟨rfl,?_,?_⟩
 · simp [added,base,List.nodup_cons]
   omega
 by_cases he : x%2 = 0
 · let n := (x-12)/2
   have hn : x = 12+2*n := by unfold n; omega
   have b : atX x = seed n := by
     funext p
     unfold atX seed marks
     rw [show 13+2*n=x+1 by omega,show 17+2*n=x+5 by omega,show 66+2*n=x+54 by omega,
         show 68+2*n=x+56 by omega,show 71+2*n=x+59 by omega,←hn]
   refine ⟨(Diagonal.even_anchors x he).trans (and_iff_right he).symm,?_,?_⟩
   · rw [b]
     apply (Diagonal.complete n).2.2.2.1.trans
     omega
   · rw [b]
     intro c
     have w := ((Diagonal.complete n).2.2.2.2 c).2.2
     exact ⟨fun p => (w.1 p).2,w.2⟩
 · have e := odd x (by omega)
   refine ⟨iff_of_false (missed e) (fun h => he h.1),?_,fun c => False.elim (missed e c)⟩
   refine ⟨fun _ h => he h.1, fun _ => ?_⟩
   obtain ⟨T,d,hd,h⟩ := e
   refine ⟨T,d,hd.1,hd.2,?_⟩
   have eq (t : Nat) : Fast.view (atX x) (Ant.run (atX x) t) =
       Density.Highway.run (Density.Highway.fromList (added x ++ base)) t := by
     induction t with
     | zero => rfl
     | succ t ih => rw [Ant.run,Fast.view_step,ih,Density.Highway.run]
   intro t ht
   have g := h t ht
   rw [← eq,← eq,← run_eq,← run_eq] at g
   exact ⟨g.pos,(Diagonal.direction_eq _ _).mp g.heading,
     by simpa only [Diagonal.same_read] using g.color⟩

end Earlier.OddSetup
#check Earlier.OddSetup.combine
#print axioms Earlier.OddSetup.combine
