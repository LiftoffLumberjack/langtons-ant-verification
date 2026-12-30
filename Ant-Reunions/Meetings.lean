/- Family 124. Equal-clock pose counts in the classified highway model.
   Canonical order for a mixed pair is interior, exterior. -/
import Cross
import Semantics
open Gap Neighborhood ReunionGeometry
namespace Reunion
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

def heading (a b : Int) : Drift :=
  if a = -2 then (if b = -2 then .sw else .nw)
  else (if b = -2 then .se else .ne)

def freq (p q : Point) : Nat :=
  if p.u = q.u ∧ p.v = q.v then
    count (heading p.u p.v) (q.p-p.p) (q.b-p.b) (q.g-p.g)
  else 0

theorem symmetric (p q : Point) : freq p q = freq q p := by
  unfold freq
  by_cases h : p.u = q.u ∧ p.v = q.v
  · rw [ite_eq_left h, ite_eq_left (show q.u = p.u ∧ q.v = p.v from ⟨h.1.symm,h.2.symm⟩),
        h.1, h.2, count_block _ _ _ _ _ _ _ 0, count_block _ _ _ _ _ _ _ 0]
    apply List.countP_congr
    intro i _
    simp only [eq_comm]
  · have e : ¬(q.u = p.u ∧ q.v = p.v) := by omega
    simp [h,e]

theorem necessary {p q : Point} (a : 0 ≤ p.p ∧ p.p ≤ 1) (b : 0 ≤ q.p ∧ q.p ≤ 1)
    (h : 0 < freq p q) : close p q := by
  unfold freq at h
  split at h
  next e => exact ⟨e.1,e.2,bounds_of_pos _ _ _ _ (by omega) h⟩
  next => omega

theorem miss {a b x y g : Int} (e : bad a b x y g) : count (heading a b) x y g = 0 := by
  rcases e with ⟨rfl,rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl | rfl | rfl | rfl⟩⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide +kernel

theorem ext_zero {p q : Point} (hp : Exterior box tails p) (hq : Exterior box tails q)
    (hne : p.id ≠ q.id) : freq p q = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have c := necessary (parity hp) (parity hq) h
  rcases exterior hp hq hne c with e | e
  · rw [freq, ite_eq_left ⟨c.1,c.2.1⟩, miss e] at h
    omega
  · rw [symmetric, freq, ite_eq_left ⟨c.1.symm,c.2.1.symm⟩, miss e] at h
    omega

def home (n l : Int) : Point := ⟨l,n-l,-2,-2,0,iB n,iG n l⟩

theorem int_zero {n l m r : Int} (hp : Interior n l) (hq : Interior m r)
    (hne : (home n l).id ≠ (home m r).id) : freq (home n l) (home m r) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  have c := necessary (p:=home n l) (q:=home m r) (by simp [home])
    (by simp [home]) h
  have a : Near (iB m-iB n) (iG n l-iG m r) := by
    simp only [close,home] at c
    unfold Near
    omega
  obtain ⟨rfl,rfl⟩ := interior_filter hp hq a
  exact hne rfl

theorem offset_test {k l g : Int} (h : Off k l g)
    (hp : 0 < count .sw 0 8 (-g)) : k = 4 ∧ l = 86 ∧ g = 176 ∧ count .sw 0 8 (-g) = 2 := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals revert hp; decide +kernel

abbrev Hit (n l : Int) (z : Point) (f : Nat) : Prop :=
  (n = 189 ∧ l = 86 ∧ z.l = 166 ∧ z.h = 21 ∧ z.b - iB n = 8 ∧ f = 2) ∨
  (n = z.l+27 ∧ z.h = 27 ∧ z.b = iB n ∧
     ((l = 34 ∧ z.l = 58 ∧ f = 1) ∨ (l = 50 ∧ z.l = 62 ∧ f = 9))) ∨
  (n = z.l+21 ∧ z.h = 21 ∧ 150 ≤ z.l ∧ z.l%4 = 2 ∧ z.b = iB n ∧
    iG n l-z.g = 6*z.l-140*l-194968 ∧
    f = anchorCount (6*z.l-140*l-194968).natAbs)

theorem mixed_positive {n l : Int} {z : Point} (hi : Interior n l)
    (hz : Exterior box tails z) (hp : 0 < freq (home n l) z) :
    Hit n l z (freq (home n l) z) := by
  have c := necessary (p:=home n l) (by simp [home]) (parity hz) hp
  simp only [close,home] at c
  have hu := c.1.symm
  have hv := c.2.1.symm
  have hn : Near (z.b-iB n) (iG n l-z.g) := by unfold Near; omega
  have he : freq (home n l) z = count .sw z.p (z.b-iB n) (-(iG n l-z.g)) := by
    simp only [freq,home,hu,hv,Int.sub_zero,Int.neg_sub,ite_true,true_and]
    rfl
  rw [he] at hp ⊢
  rcases hz with hbox | ⟨r,hr,k,rfl⟩
  · right; left
    obtain ⟨a,b,d,e,s⟩ := finite_mixed hi hbox hu hv hn
    refine ⟨d,e,b,?_⟩
    rw [a, Int.sub_eq_zero.mpr b] at hp ⊢
    rcases s with ⟨x,y,g⟩ | ⟨x,y,g⟩ | ⟨x,y,g⟩
    · left; exact ⟨x,y,by rw [g]; decide +kernel⟩
    · rw [g] at hp
      have hm : count .sw 0 0 (-(-444)) = 0 := by decide +kernel
      omega
    · right; exact ⟨x,y,by rw [g]; decide +kernel⟩
  · obtain ⟨a,s⟩ := sw hr k hu hv
    rw [a] at hp ⊢
    rcases mixed_filter hi s hn with ⟨e,row,b,g⟩ | ⟨e,row,b,off⟩
    · right; right
      have eq := tail21 hr hu hv k e
      subst r
      have lag := line_lag (l:=l) row
      refine ⟨row,e,by simp only [Ray.atK,r21]; omega,by simp only [Ray.atK,r21]; omega,
        by omega,lag,?_⟩
      rw [b, same_anchor _ _ (by omega), Int.natAbs_neg, lag]
    · left
      rw [b] at hp ⊢
      obtain ⟨hk,hl,_,hf⟩ := offset_test off hp
      have eq := tail21 hr hu hv k e
      subst r
      refine ⟨?_,hl,?_,e,rfl,hf⟩ <;> simp only [Ray.atK,r21] at row ⊢ <;> omega

end Reunion
#print axioms Reunion.ext_zero
#print axioms Reunion.int_zero
#print axioms Reunion.mixed_positive
