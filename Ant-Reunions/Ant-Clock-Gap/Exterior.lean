/-
  Separation of exterior clocks, conditional on the trace records in Tables.lean.
  All indices are unbounded. The finite certificates are checked by kernel reduction.
  Payden Miller, 2026. Developed by OpenAI Codex. MIT.
-/
import Std

namespace Gap

structure Point where
  l : Int
  h : Int
  u : Int
  v : Int
  p : Int
  b : Int
  g : Int
deriving DecidableEq, Repr

def Point.key (z : Point) := (z.u,z.v,z.p,z.b)
def Point.id (z : Point) := (z.l,z.h)

-- The four numbers a, t, x, s describe the same quadratic in two ways.
-- G(k)=G(0)+t k+a k² and 36864 G(k)=(x+s k)²+c.
structure Ray where
  z : Point
  dl : Int
  dh : Int
  db : Int
  a : Int
  t : Int
  x : Int
  s : Int
deriving DecidableEq, Repr

def Ray.atK (r : Ray) (k : Nat) : Point :=
  {r.z with l := r.z.l+r.dl*k, h := r.z.h+r.dh*k,
            b := r.z.b+r.db*k, g := r.z.g+r.t*k+r.a*k*k}
def Ray.X (r : Ray) (k : Nat) := r.x + r.s*k
def Ray.c (r : Ray) := 36864*r.z.g - r.x*r.x

def valid (r : Ray) : Bool := decide (
  0 < r.s ∧ 0 < r.x ∧ 0 < r.a ∧ 285 ≤ r.t ∧
  36864*r.a = r.s*r.s ∧ 36864*r.t = 2*r.x*r.s ∧
  10830021 ≤ (r.atK 16).g)

theorem square {r : Ray} (hr : valid r = true) (k : Nat) :
    36864*(r.atK k).g = (r.X k)*(r.X k)+r.c := by
  unfold valid at hr
  obtain ⟨_,_,_,_,ha,ht,_⟩ := of_decide_eq_true hr
  simp only [Ray.atK, Ray.X, Ray.c]
  grind

theorem mono {r : Ray} (hr : valid r = true) {i j : Nat} (h : i < j) :
    (r.atK i).g + 285 ≤ (r.atK j).g := by
  unfold valid at hr
  obtain ⟨_,_,ha,ht,_,_,_⟩ := of_decide_eq_true hr
  have h₁ := Int.mul_le_mul (show (285:Int) ≤ r.t from ht)
    (show (1:Int) ≤ (j:Int)-i by omega) (by decide) (by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (Int.mul_self_le_mul_self (Int.natCast_nonneg i) (show (i:Int) ≤ j by omega))
    (show 0 ≤ r.a by omega)
  simp only [Ray.atK, Int.mul_sub, Int.mul_one, Int.mul_assoc] at *
  omega

-- No completeness property of the chosen moduli is needed.
def modulus (a b : Int) : Int := Nat.gcd a.natAbs b.natAbs

theorem residue (x a m : Int) (k : Nat) (h : a % m = 0) :
    (x+a*k)%m = x%m := by
  rw [Int.add_emod, Int.mul_emod, h]
  simp

def feasible (r w : Ray) : Bool :=
  let m := modulus r.db w.db
  decide (r.z.u = w.z.u ∧ r.z.v = w.z.v ∧ r.z.p = w.z.p ∧
    (r.db%m = 0 → w.db%m = 0 → r.z.b%m = w.z.b%m) ∧
    (0 ≤ r.db → w.db ≤ 0 → r.z.b ≤ w.z.b) ∧
    (0 ≤ w.db → r.db ≤ 0 → w.z.b ≤ r.z.b))

theorem can_meet {r w : Ray} {i j : Nat}
    (h : (r.atK i).key = (w.atK j).key) : feasible r w = true := by
  simp only [Point.key, Ray.atK, Prod.mk.injEq] at h
  obtain ⟨hu,hv,hp,hb⟩ := h
  unfold feasible
  apply decide_eq_true
  refine ⟨hu,hv,hp,?_,?_,?_⟩
  · intro h₁ h₂
    rw [← residue _ _ _ i h₁, hb, residue _ _ _ j h₂]
  · intro hr hw
    have h₁ := Int.mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg i)
    have h₂ := Int.mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg j)
    simp only [Int.zero_mul] at *
    omega
  · intro hw hr
    have h₁ := Int.mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg i)
    have h₂ := Int.mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg j)
    simp only [Int.zero_mul] at *
    omega

-- Test one direction. The reversed pair is checked separately.
def separated (r w : Ray) : Bool :=
  let m := modulus r.s w.s
  let d := (r.x-w.x)%m
  decide (0 < m ∧ r.s%m = 0 ∧ w.s%m = 0 ∧ 0 < d ∧
    36864*285 ≤ d*(r.x+w.x)+r.c-w.c)

theorem directional {r w : Ray} (hr : valid r = true) (hw : valid w = true)
    (hs : separated r w = true) {i j : Nat} (ord : w.X j ≤ r.X i) :
    (w.atK j).g + 285 ≤ (r.atK i).g := by
  let m := modulus r.s w.s
  let d := (r.x-w.x)%m
  have sq₁ := square hr i
  have sq₂ := square hw j
  unfold valid at hr hw
  obtain ⟨hr₁,hr₂,_⟩ := of_decide_eq_true hr
  obtain ⟨hw₁,hw₂,_⟩ := of_decide_eq_true hw
  unfold separated at hs
  obtain ⟨hm,ha,hb,hd,bd⟩ := of_decide_eq_true hs
  have hmod : (r.X i-w.X j)%m = d := by
    unfold Ray.X
    rw [Int.sub_emod, residue _ _ _ i ha, residue _ _ _ j hb, ← Int.sub_emod]
  have le : d ≤ r.X i-w.X j := by
    by_cases h : r.X i-w.X j < m
    · rw [← hmod, Int.emod_eq_of_lt (by omega) h]
      omega
    · exact Int.le_trans (Int.le_of_lt (Int.emod_lt_of_pos (r.x-w.x) hm)) (by omega)
  have sum : r.x+w.x ≤ r.X i+w.X j := by
    have hi := Int.mul_nonneg (show 0 ≤ r.s by omega) (Int.natCast_nonneg i)
    have hj := Int.mul_nonneg (show 0 ≤ w.s by omega) (Int.natCast_nonneg j)
    unfold Ray.X
    omega
  have prod := Int.mul_le_mul le sum (by omega) (by omega)
  have dif : (r.X i-w.X j)*(r.X i+w.X j) = r.X i*r.X i-w.X j*w.X j := by grind
  rw [dif] at prod
  change 36864*285 ≤ d*(r.x+w.x)+r.c-w.c at bd
  omega

-- This property also records the only permissible equality case.
abbrev Safe (p q : Point) : Prop :=
  p.key = q.key → p.id ≠ q.id →
   p.g + 285 ≤ q.g ∨ q.g + 285 ≤ p.g ∨
   (p.id = (82,15) ∧ q.id = (82,17) ∧ p.g = q.g+284) ∨
   (p.id = (82,17) ∧ q.id = (82,15) ∧ q.g = p.g+284)

theorem reverse_safe {p q : Point} (h : Safe p q) : Safe q p := by
  intro k n
  rcases h k.symm (Ne.symm n) with h | h | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨b,a,c⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨b,a,c⟩))

def checkR (rs : List Ray) : Bool := rs.all fun r =>
  valid r && rs.all fun w => decide (r ≠ w → feasible r w = true → separated r w = true)

def checkB (ps : List Point) (rs : List Ray) : Bool :=
  let pts := ps ++ rs.flatMap (fun r => (List.range 16).map r.atK)
  (ps.all fun p => decide (p.g ≤ 10826561)) &&
   pts.all fun p => pts.all fun q => decide (Safe p q)

def Exterior (ps : List Point) (rs : List Ray) (p : Point) : Prop :=
  p ∈ ps ∨ ∃ r ∈ rs, ∃ i : Nat, p = r.atK i

variable {ps : List Point} {rs : List Ray}

private theorem both {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  simpa using h

theorem ray_valid (h : checkR rs = true) {r : Ray} (hr : r ∈ rs) :
    valid r = true := by
  have e := List.all_eq_true.mp h r hr
  exact (both e).1

theorem test (h : checkR rs = true) {r w : Ray}
    (hr : r ∈ rs) (hw : w ∈ rs) (hne : r ≠ w) {i j : Nat}
    (hk : (r.atK i).key = (w.atK j).key) : separated r w = true := by
  have e := List.all_eq_true.mp h r hr
  have e' := List.all_eq_true.mp (both e).2 w hw
  exact of_decide_eq_true e' hne (can_meet hk)

theorem rays (h : checkR rs = true) {r w : Ray}
    (hr : r ∈ rs) (hw : w ∈ rs) (i j : Nat) : Safe (r.atK i) (w.atK j) := by
  intro hk ne
  have vr := ray_valid h hr
  have vw := ray_valid h hw
  by_cases he : r = w
  · subst w
    rcases Nat.lt_trichotomy i j with e | e | e
    · exact Or.inl (mono vr e)
    · exact False.elim (ne (by rw [e]))
    · exact Or.inr (Or.inl (mono vr e))
  rcases Int.le_total (r.X i) (w.X j) with le | le
  · exact Or.inl (directional vw vr (test h hw hr (Ne.symm he) hk.symm) le)
  · exact Or.inr (Or.inl (directional vr vw (test h hr hw he hk) le))

theorem point_ray (h : checkR rs = true) (hb : checkB ps rs = true) {p : Point} {r : Ray}
    (hp : p ∈ ps) (hr : r ∈ rs) (i : Nat) : Safe p (r.atK i) := by
  obtain ⟨hmax,hfin⟩ := both hb
  by_cases hi : i < 16
  · have hp' := List.all_eq_true.mp hfin p (List.mem_append_left _ hp)
    apply of_decide_eq_true
    exact List.all_eq_true.mp hp' _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))
  · intro _ _
    left
    have maxp := of_decide_eq_true (List.all_eq_true.mp hmax p hp)
    have vr := ray_valid h hr
    have minr : 10830021 ≤ (r.atK 16).g :=
      (of_decide_eq_true vr).2.2.2.2.2.2
    by_cases e : i = 16
    · subst i; omega
    · have hle := mono vr (show 16 < i by omega)
      omega

theorem all_exterior (h : checkR rs = true) (hb : checkB ps rs = true) {p q : Point}
    (hp : Exterior ps rs p) (hq : Exterior ps rs q) : Safe p q := by
  rcases hp with hp | ⟨r,hr,i,rfl⟩ <;> rcases hq with hq | ⟨w,hw,j,rfl⟩
  · have e := List.all_eq_true.mp (both hb).2 p (List.mem_append_left _ hp)
    exact of_decide_eq_true (List.all_eq_true.mp e q (List.mem_append_left _ hq))
  · exact point_ray h hb hp hw j
  · exact reverse_safe (point_ray h hb hq hr i)
  · exact rays h hr hw i j

end Gap
#print axioms Gap.all_exterior
