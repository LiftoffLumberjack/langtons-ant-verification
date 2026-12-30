/- Family 124. Exclude all exterior pairs except seven geometric tests.
   No finite index cutoff is assumed for pairs of progressions. -/
import Neighbors
open Gap
namespace Neighborhood
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

-- The orientation is X ≥ Y. A small clock gap forces X-Y to be exactly d.
-- Only these seven ordered triples can reach that case.
def row3 : Ray := ⟨⟨10,167,2,-2,0,13,9248607⟩,0,6,0,9216,581488,581488,18432⟩
def row7 : Ray := ⟨⟨150,21,-2,-2,0,-715,9006147⟩,4,0,-16,4096,377536,566304,12288⟩
def row14 : Ray := ⟨⟨10,163,2,-2,0,13,8864331⟩,0,6,0,9216,569200,569200,18432⟩
def row17 : Ray := ⟨⟨150,27,-2,-2,0,-739,9333631⟩,4,0,-16,4096,387712,581568,12288⟩
def row22 : Ray := ⟨⟨10,165,2,-2,0,13,9055375⟩,0,6,0,9216,575344,575344,18432⟩
def row24 : Ray := ⟨⟨22,163,-2,2,0,1529,10582015⟩,0,8,64,16384,824128,618096,24576⟩
def row25 : Ray := ⟨⟨14,163,2,-2,1,6,9276709⟩,0,2,0,1024,193456,580368,6144⟩
def row26 : Ray := ⟨⟨26,171,-2,2,0,1613,12409287⟩,0,16,128,65536,1765064,661899,49152⟩
def row27 : Ray := ⟨⟨150,11,2,2,0,-675,8153671⟩,4,0,-16,4096,360720,541080,12288⟩
def row28 : Ray := ⟨⟨22,169,2,2,1,-820,10837357⟩,0,8,-32,16384,838612,628959,24576⟩
def row31 : Ray := ⟨⟨26,163,-2,2,0,1549,11543139⟩,0,16,128,65536,1699528,637323,49152⟩

abbrev hard (r w : Ray) (d : Int) : Prop :=
  (r = row3 ∧ w = row25 ∧ d = 1120) ∨
  (r = row17 ∧ w = row7 ∧ d = 2976) ∨
  (r = row14 ∧ w = row25 ∧ d = 1120) ∨
  (r = row22 ∧ w = row25 ∧ d = 1120) ∨
  (r = row24 ∧ w = row26 ∧ d = 5349) ∨
  (r = row24 ∧ w = row31 ∧ d = 5349) ∨
  (r = row28 ∧ w = row27 ∧ d = 1863)

theorem linear_cases {r w : Ray} {d : Int} {i j : Nat}
    (a : hard r w d) (h : close (r.atK i) (w.atK j))
    (he : r.X i - w.X j = d)
    (hg : 36864*((r.atK i).g-(w.atK j).g) = d*(r.X i + w.X j)+r.c-w.c) :
    excluded (r.atK i) (w.atK j) := by
  rcases a with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    simp only [close, excluded, bad, Ray.atK, Ray.X, Ray.c, row3, row7, row14,
      row17, row22, row24, row25, row26, row27, row28, row31] at *
    try omega
  all_goals grind

abbrev compatible (r w : Ray) : Prop :=
  r.z.u = w.z.u ∧ r.z.v = w.z.v ∧
  (0 ≤ r.db → w.db ≤ 0 → r.z.b ≤ w.z.b + 9) ∧
  (0 ≤ w.db → r.db ≤ 0 → w.z.b ≤ r.z.b + 9)

theorem necessary {r w : Ray} {i j : Nat} (h : close (r.atK i) (w.atK j)) :
    compatible r w := by
  simp only [close,Ray.atK] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro h₁ h₂
    have := Int.mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg i)
    have := Int.mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg j)
    simp only [Int.zero_mul] at *
    omega
  · intro h₁ h₂
    have := Int.mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg j)
    have := Int.mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg i)
    simp only [Int.zero_mul] at *
    omega

def checked (r w : Ray) : Bool :=
  let m := modulus r.s w.s
  let d := (r.x-w.x)%m
  decide (0 < m ∧ r.s%m = 0 ∧ w.s%m = 0 ∧ 0 < d ∧
    36864*447 ≤ (d+m)*(r.x+w.x)+r.c-w.c ∧
    (36864*447 ≤ d*(r.x+w.x)+r.c-w.c ∨ hard r w d))

abbrev certain (r : Ray) : Prop :=
  valid r = true ∧ 447 ≤ r.t ∧ 0 ≤ r.z.p ∧ r.z.p ≤ 1

theorem rows_ok : (tails.all fun r => decide (certain r) && tails.all fun w =>
    decide (r ≠ w → compatible r w → checked r w = true)) = true := by decide +kernel

private theorem both {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by simpa using h

theorem sure {r : Ray} (hr : r ∈ tails) : certain r :=
  of_decide_eq_true (both (List.all_eq_true.mp rows_ok r hr)).1

theorem direction {r w : Ray} (hr : r ∈ tails) (hw : w ∈ tails) (hne : r ≠ w)
    {i j : Nat} (hc : close (r.atK i) (w.atK j)) (ord : w.X j ≤ r.X i) :
    excluded (r.atK i) (w.atK j) := by
  have check : checked r w = true :=
    of_decide_eq_true (List.all_eq_true.mp
      (both (List.all_eq_true.mp rows_ok r hr)).2 w hw) hne (necessary hc)
  have vr := (sure hr).1
  have vw := (sure hw).1
  have sq₁ := square vr i
  have sq₂ := square vw j
  obtain ⟨hr₁,hr₂,_⟩ := of_decide_eq_true vr
  obtain ⟨hw₁,hw₂,_⟩ := of_decide_eq_true vw
  let m := modulus r.s w.s
  let d := (r.x-w.x)%m
  unfold checked at check
  obtain ⟨hm,ha,hb,hd,bd,alt⟩ := of_decide_eq_true check
  have hmod : (r.X i-w.X j)%m = d := by
    unfold Ray.X
    rw [Int.sub_emod, residue _ _ _ i ha, residue _ _ _ j hb, ← Int.sub_emod]
  have sum : r.x+w.x ≤ r.X i+w.X j := by
    have hi := Int.mul_nonneg (show 0 ≤ r.s by omega) (Int.natCast_nonneg i)
    have hj := Int.mul_nonneg (show 0 ≤ w.s by omega) (Int.natCast_nonneg j)
    unfold Ray.X
    omega
  have dif : 36864*((r.atK i).g-(w.atK j).g) =
      (r.X i-w.X j)*(r.X i+w.X j)+r.c-w.c := by
    have h : (r.X i-w.X j)*(r.X i+w.X j) = r.X i*r.X i-w.X j*w.X j := by grind
    rw [h]
    omega
  have no (z : Int) (hz : 0 < z) (b : 36864*447 ≤ z*(r.x+w.x)+r.c-w.c) :
      r.X i-w.X j < z := by
    by_cases ge : z ≤ r.X i-w.X j
    case neg => omega
    have := Int.mul_le_mul ge sum (by omega) (by omega)
    have bound := hc.2.2.2.2.1
    omega
  have small := no (d+m) (Int.add_pos hd hm) bd
  have hdm : d < m := Int.emod_lt_of_pos _ hm
  have eq : r.X i-w.X j = d := by
    by_cases e : r.X i-w.X j < m
    · rw [Int.emod_eq_of_lt (by omega) e] at hmod
      exact hmod
    have le : (r.X i-w.X j-m)%m = d := by rw [Int.sub_emod_right, hmod]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at le
    omega
  rcases alt with a | a
  · have := no d hd a
    omega
  · rw [eq] at dif
    exact linear_cases a hc eq dif

theorem strict {r : Ray} (hr : r ∈ tails) {i j : Nat} (h : i < j) :
    (r.atK i).g + 447 ≤ (r.atK j).g := by
  have ht := (sure hr).2.1
  have ha := (of_decide_eq_true (sure hr).1).2.2.1
  have h₁ := Int.mul_le_mul ht (show (1:Int) ≤ (j:Int)-i by omega) (by decide) (by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (Int.mul_self_le_mul_self (Int.natCast_nonneg i) (show (i:Int) ≤ j by omega))
    (show 0 ≤ r.a by omega)
  simp only [Ray.atK, Int.mul_sub, Int.mul_one, Int.mul_assoc] at *
  omega

theorem two_tails {r w : Ray} (hr : r ∈ tails) (hw : w ∈ tails) (i j : Nat) :
    protectedPair (r.atK i) (w.atK j) := by
  intro ne hc
  by_cases he : r = w
  · subst w
    obtain ⟨_,_,_,_,lo,hi⟩ := hc
    rcases Nat.lt_trichotomy i j with e | e | e
    · have := strict hr e; omega
    · exact False.elim (ne (by rw [e]))
    · have := strict hr e; omega
  rcases Int.le_total (w.X j) (r.X i) with h | h
  · exact direction hr hw he hc h
  · have hc' : close (w.atK j) (r.atK i) := by unfold close at *; omega
    exact Or.symm (direction hw hr (Ne.symm he) hc' h)

theorem one_tail {p : Point} {r : Ray} (hp : p ∈ box) (hr : r ∈ tails) (i : Nat) :
    protectedPair p (r.atK i) := by
  by_cases hi : i < 16
  · exact finite_pair (List.mem_append_left _ hp) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))
  intro _ hc
  have maxp := of_decide_eq_true (List.all_eq_true.mp maximum_box p hp)
  have minr : 10830021 ≤ (r.atK 16).g := (of_decide_eq_true (sure hr).1).2.2.2.2.2.2
  have upper := hc.2.2.2.2.2
  by_cases e : i = 16
  · subst i; omega
  · have hle := strict hr (show 16 < i by omega)
    omega

theorem exterior {p q : Point} (hp : Exterior box tails p) (hq : Exterior box tails q) :
    protectedPair p q := by
  rcases hp with hp | ⟨r,hr,i,rfl⟩ <;> rcases hq with hq | ⟨w,hw,j,rfl⟩
  · exact finite_pair (List.mem_append_left _ hp) (List.mem_append_left _ hq)
  · exact one_tail hp hw j
  · exact rev (one_tail hq hr i)
  · exact two_tails hr hw i j

theorem parity {p : Point} (hp : Exterior box tails p) : 0 ≤ p.p ∧ p.p ≤ 1 := by
  rcases hp with h | ⟨r,hr,i,rfl⟩
  · exact of_decide_eq_true (List.all_eq_true.mp box_parity p h)
  · exact (sure hr).2.2

end Neighborhood
#print axioms Neighborhood.exterior
