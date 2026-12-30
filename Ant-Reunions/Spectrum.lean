/-
  Family 124. Sharp equal-time reunion frequency for distinct boards.
  The earlier reduction from the actual ant to these records is external.
  Payden Miller, 2026. Developed by OpenAI Codex. MIT.
-/
import Meetings
import Mixed
import Divergence
open Gap ReunionGeometry Family124
namespace Reunion
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

-- Order does not matter by symmetric. Put the interior board first if mixed.
inductive Pair : Point → Point → Prop where
  | inside {n l m r : Int} (x : Interior n l) (y : Interior m r)
      (ne : (home n l).id ≠ (home m r).id) : Pair (home n l) (home m r)
  | outside {p q : Point} (x : Exterior box tails p) (y : Exterior box tails q)
      (ne : p.id ≠ q.id) : Pair p q
  | cross {n l : Int} {z : Point} (x : Interior n l) (y : Exterior box tails z) :
      Pair (home n l) z

abbrev Spectrum (f : Nat) : Prop :=
  f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 8 ∨ f = 9 ∨ f = 14

theorem anchor_values (k : Nat) :
    Spectrum (anchorCount k) ∧ (anchorCount k = 14 ↔ k = 4) := by
  unfold Spectrum anchorCount
  split <;> first | omega | grind

-- The positive alternatives also classify the two finite cases and the
-- sole exceptional pair whose two canonical anchors differ.
theorem positive {p q : Point} (h : Pair p q) (hf : 0 < freq p q) :
    ∃ n l : Int, p = home n l ∧ Interior n l ∧ Exterior box tails q ∧ Hit n l q (freq p q) := by
  cases h with
  | inside x y ne => rw [int_zero x y ne] at hf; omega
  | outside x y ne => rw [ext_zero x y ne] at hf; omega
  | cross x y => exact ⟨_,_,rfl,x,y,mixed_positive x y hf⟩

theorem spectrum {p q : Point} (h : Pair p q) : Spectrum (freq p q) := by
  by_cases hp : 0 < freq p q
  · obtain ⟨n,l,_,_,_,hit⟩ := positive h hp
    rcases hit with ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,⟨_,_,e⟩ | ⟨_,_,e⟩⟩ | ⟨_,_,_,_,_,_,e⟩
    · rw [e]; decide
    · rw [e]; decide
    · rw [e]; decide
    · rw [e]; exact (anchor_values _).1
  · exact Or.inl (by omega)

theorem bound {p q : Point} (h : Pair p q) : freq p q ≤ 14 := by
  have e := spectrum h
  unfold Spectrum at e
  omega

theorem only_maximizers {p q : Point} (h : Pair p q) (hf : freq p q = 14) :
    sharp (p.l+p.h) p.l q.l q.h (p.g-q.g) := by
  obtain ⟨n,l,rfl,hi,_,hit⟩ := positive h (by omega)
  rw [hf] at hit
  rcases hit with ⟨_,_,_,_,_,e⟩ | ⟨_,_,_,⟨_,_,e⟩ | ⟨_,_,e⟩⟩ |
    ⟨hn,he,hb,hb4,_,hg,hf'⟩
  · omega
  · omega
  · omega
  have four := (anchor_values _).2.mp hf'.symm
  simp only [home]
  have hm : mixed n l q.l q.h (3736*q.l+423228) 0 0 :=
    ⟨hi.1,hi.2.1,hi.2.2.1,hb4,Or.inl ⟨by omega,rfl,rfl,Or.inr ⟨he,by omega,rfl⟩⟩⟩
  have ee : lag n l q.l q.h (3736*q.l+423228) 0 0 = iG n l - q.g := by
    rw [hg]
    unfold lag onset contact
    rw [hn,he]
    grind
  rw [show l+(n-l)=n by omega, ← ee]
  exact sharp_only hm (by omega)

theorem line_count {n l : Int} {k : Nat} (hi : Interior n l)
    (hn : n = (r21.atK k).l+21) :
    freq (home n l) (r21.atK k) = anchorCount (iG n l-(r21.atK k).g).natAbs := by
  have a : (r21.atK k).b-iB n = 0 := by simp only [r21, Ray.atK, iB] at *; omega
  have hmod : ((r21.atK k).g - iG n l)%8 = 4 := by
    have e := line_lag (l:=l) hn
    have hl := hi.2.1
    simp only [r21,Ray.atK] at e ⊢
    omega
  change count .sw 0 ((r21.atK k).b-iB n) ((r21.atK k).g - iG n l) = _
  rw [a, same_anchor _ _ hmod, ← Int.neg_sub, Int.natAbs_neg]

theorem all_maximizers {n l b e g : Int} (s : sharp n l b e g) :
    ∃ p q : Point, Pair p q ∧ p.id = (l,n-l) ∧ q.id = (b,e) ∧ p.g-q.g = g ∧ freq p q = 14 := by
  obtain ⟨hm,hl⟩ := sharp_realized s
  rcases s with ⟨t,ht,hn,he,hs⟩
  let k := ((b-150)/4).toNat
  have hq : (r21.atK k).l = b := by simp only [r21,Ray.atK,k]; omega
  have hi : Interior n l := ⟨hm.1,hm.2.1,hm.2.2.1,by omega⟩
  have row : n = (r21.atK k).l+21 := by omega
  have lag' : iG n l-(r21.atK k).g = g := by
    rw [line_lag row,hq]
    omega
  refine ⟨home n l,r21.atK k,.cross hi (on_line k),rfl,?_,lag',?_⟩
  · unfold Point.id
    rw [hq,he]
    change (b,21+0*(k:Int)) = _
    simp
  · rw [line_count hi row,lag']
    have hg : g = -4 ∨ g = 4 := by omega
    rcases hg with rfl | rfl <;> decide

theorem realize_lag (g lower : Int) (hg : g%8 = 4) :
    ∃ p q : Point, Pair p q ∧ lower ≤ q.l ∧ p.g-q.g = g ∧ freq p q = anchorCount g.natAbs := by
  obtain ⟨n,l,b,k,B,G,hk,hi,h,row,_,e⟩ := mixed_realize g lower hg
  rcases h with ⟨hn,h | h | h | h⟩
  · omega
  · obtain ⟨rfl,_,rfl,rfl⟩ := h
    have nz : (k.toNat:Int) = k := by omega
    have rr : n = (r21.atK k.toNat).l + 21 := by simp only [r21,Ray.atK,nz]; omega
    have gg : iG n l-(r21.atK k.toNat).g = g := by
      simp only [r21,Ray.atK,nz]
      rw [← e]
      grind
    exact ⟨home n l,r21.atK k.toNat,.cross hi (on_line _),
      by simp only [r21,Ray.atK]; omega, gg, by rw [line_count hi rr,gg]⟩
  · omega
  · omega

theorem all_counts {f : Nat} (hf : Spectrum f) (lower : Int) :
    ∃ p q : Point, Pair p q ∧ lower ≤ q.l ∧ freq p q = f := by
  have he : ∃ g : Int, g%8 = 4 ∧ anchorCount g.natAbs = f := by
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨36,by decide⟩
    · exact ⟨116,by decide⟩
    · exact ⟨28,by decide⟩
    · exact ⟨20,by decide⟩
    · exact ⟨100,by decide⟩
    · exact ⟨92,by decide⟩
    · exact ⟨12,by decide⟩
    · exact ⟨4,by decide⟩
  obtain ⟨g,hg,rfl⟩ := he
  obtain ⟨p,q,h,l,_,e⟩ := realize_lag g lower hg
  exact ⟨p,q,h,l,e⟩

theorem exception_witness :
    Pair (home 189 86) (r21.atK 4) ∧ (r21.atK 4).id = (166,21) ∧
    (home 189 86).key ≠ (r21.atK 4).key ∧ freq (home 189 86) (r21.atK 4) = 2 := by
  exact ⟨.cross (by unfold Interior; decide) (on_line 4),by decide +kernel⟩

end Reunion
#print axioms Reunion.positive
#print axioms Reunion.bound
#print axioms Reunion.only_maximizers
#print axioms Reunion.all_maximizers
#print axioms Reunion.all_counts
#print axioms Reunion.exception_witness
