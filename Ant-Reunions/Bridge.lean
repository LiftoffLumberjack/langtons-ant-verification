/- The clock-model statements apply to a moving window of actual integer times
   once both canonical highways represent the ant runs. -/
import Spectrum
open Gap ReunionGeometry Neighborhood
namespace Reunion

def canonical (p : Point) (t : Int) : Pose := highway (heading p.u p.v) p.p p.b p.g t

def observations (p q : Point) (t : Int) : Nat :=
  (List.range 104).countP (fun i : Nat => decide (canonical p (t+i) = canonical q (t+i)))

def legal (p : Point) : Bool :=
  decide ((p.u = -2 ∨ p.u = 2) ∧ (p.v = -2 ∨ p.v = 2))

theorem legal_all : box.all legal = true ∧ (tails.all fun r => legal r.z) = true := by
  decide +kernel

theorem legal_ext {p : Point} (hp : Exterior box tails p) : legal p = true := by
  rcases hp with h | ⟨r,hr,i,rfl⟩
  · exact List.all_eq_true.mp legal_all.1 _ h
  · exact List.all_eq_true.mp legal_all.2 _ hr

theorem legal_pair {p q : Point} (h : Pair p q) : legal p = true ∧ legal q = true := by
  cases h with
  | inside x y ne => exact ⟨rfl,rfl⟩
  | outside x y ne => exact ⟨legal_ext x,legal_ext y⟩
  | cross x y => exact ⟨rfl,legal_ext y⟩

theorem drift_readback {p : Point} (h : legal p = true) :
    (u (heading p.u p.v),v (heading p.u p.v)) = (p.u,p.v) := by
  unfold legal at h
  rcases of_decide_eq_true h with ⟨a | a,b | b⟩ <;> rw [a,b] <;> rfl

theorem eventual {p q : Point} (h : Pair p q) :
    ∃ t₀ : Int, ∀ t ≥ t₀, observations p q t = freq p q := by
  by_cases e : p.u = q.u ∧ p.v = q.v
  · refine ⟨0,fun t _ => ?_⟩
    unfold observations canonical
    rw [freq,ite_eq_left e,e.1,e.2,count_block _ _ _ _ _ _ _ t]
  · have hd : heading p.u p.v ≠ heading q.u q.v := by
      intro eq
      have a := drift_readback (legal_pair h).1
      rw [eq,drift_readback (legal_pair h).2, Prod.mk.injEq] at a
      exact e ⟨a.1.symm,a.2.symm⟩
    obtain ⟨t₀,b⟩ := different_drifts hd p.p p.b p.g q.p q.b q.g
    refine ⟨t₀,fun t ht => ?_⟩
    simp only [freq,e,ite_false,observations,canonical]
    apply List.countP_eq_zero.mpr
    intro i _
    simp [b (t+i) (by omega)]

theorem eventual_sharp_bound {p q : Point} (h : Pair p q) :
    ∃ t₀ : Int, ∀ t ≥ t₀, observations p q t ≤ 14 ∧ Spectrum (observations p q t) := by
  obtain ⟨t₀,w⟩ := eventual h
  refine ⟨t₀,fun t ht => ?_⟩
  rw [w t ht]
  exact ⟨bound h,spectrum h⟩

theorem unique_exception {p q : Point} (h : Pair p q) (hp : 0 < freq p q)
    (hk : p.key ≠ q.key) :
    p.id = (86,103) ∧ q.id = (166,21) ∧ freq p q = 2 := by
  obtain ⟨n,l,rfl,hi,hq,hit⟩ := positive h hp
  have c := necessary (p:=home n l) (by simp [home]) (parity hq) hp
  simp only [close,home] at c
  have hq0 : q.p = 0 := by
    rcases hq with hbox | ⟨r,hr,k,rfl⟩
    · exact (finite_mixed hi hbox c.1.symm c.2.1.symm (by unfold Near; omega)).1
    · exact (sw hr k c.1.symm c.2.1.symm).1
  have hb : q.b ≠ iB n := by
    intro e
    apply hk
    simp only [Point.key,home,c.1.symm,c.2.1.symm,hq0,e]
  rcases hit with ⟨rfl,rfl,x,y,_,z⟩ | ⟨_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
  · exact ⟨rfl,Prod.ext x y,z⟩
  · exact False.elim (hb e)
  · exact False.elim (hb e)

end Reunion
#print axioms Reunion.eventual_sharp_bound
#print axioms Reunion.unique_exception
