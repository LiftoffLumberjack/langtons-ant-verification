import Period
import Data

namespace Ant
set_option maxHeartbeats 2000000

/-- Two fixed sites attain the endpoints in every member of the family. -/
def witness (x y : Int) (n : Nat) :=
 let z : L := ⟨14,1,0,0⟩
 stable (.const x) (.const y) z &&
 decide ((forms atlas (.const x) (.const y) z).length = n)

theorem witnesses : witness (-2) 2 1 && witness (-1) (-4) 12 := by native_decide

theorem witness_ok {x y z : Int} {n : Nat} (h : witness x y n)
    (g : Good atlas) (hz : 14 ≤ z) :
    ∃ t, ∀ s ≥ t, (run (seed z) s).hits (x,y) = n := by
 let r : Args := ⟨z-14,0,by omega,by decide,0,by decide⟩
 unfold witness at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hs,hn⟩ := h
 have eq := forms_ok atlas hs r
 have hv : (L.mk 14 1 0 0).atP r = z := by simp [L.atP,r]; omega
 rw [L.const_ev,L.const_ev,hv] at eq
 have w := (g.valid hz).eventually (x,y)
 rw [eq,List.length_map,of_decide_eq_true hn] at w
 exact w

/-- Upper limit on the radius needed for the first m members. -/
def FitsBox (R : Int) (l : List Pt) :=
 ∀ p ∈ l, -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R

def denseFamily (i : Nat) := marks (14+(i:Int))

theorem within_box (m i : Nat) (h : i < m) : FitsBox (85+4*(m:Int)) (denseFamily i) := by
 have small : ∀ p ∈ base, -9 ≤ p.1 ∧ p.1 ≤ 9 ∧ -9 ≤ p.2 ∧ p.2 ≤ 9 := by simp [base]
 intro p hp
 simp only [denseFamily,marks,List.mem_append,List.mem_cons,List.not_mem_nil] at hp
 rcases hp with (rfl|rfl|rfl|e)|t
 · simp only; omega
 · simp only; omega
 · simp only; omega
 · exact False.elim e
 · have := small p t; omega

/-- Equality of infinite continuations determines both parameters,
    including the times at which the continuations were cut. -/
theorem rigid {A : Atlas} (g : Good A) {z z' : Int} (hz : 14 ≤ z) (hz' : 14 ≤ z')
    {a b : Nat} (e : Same (seed z) (seed z') a b) : z = z' ∧ a = b := by
 have he := identify hz hz' (g.valid hz) (g.valid hz') (fun p => (g.localAt hz p).rays)
    (fun p => (g.localAt hz' p).rays) e
 subst z'
 refine ⟨rfl,?_⟩
 by_cases ab : a < b
 · obtain ⟨j,hj⟩ := g.aperiodic hz a (b-a) (by omega)
   rw [show a+(b-a) = b by omega] at hj
   exact False.elim (hj (e j))
 by_cases ba : b < a
 · obtain ⟨j,hj⟩ := g.aperiodic hz b (a-b) (by omega)
   rw [show b+(a-b) = a by omega] at hj
   exact False.elim (hj (e j).symm)
 omega
end Ant
