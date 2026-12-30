/-
  Family 124. Conditional formal part of the merging-path proof.
  Lean 4.37.1 and Std. No imported ant trajectories or certificates.
  The ant-rule and strip checks are external. See README.md.
  MIT. Payden Miller, 2026. Developed with OpenAI Codex.
-/
import Std
namespace Merge

def span (l : Int) := 38*l + 1604
def contact (n l : Int) := 256*n*n + 3064*n + 32*l + 8729
def onset (n l : Int) := contact n l + 3602*l + 3774*(n-l) + 149006

-- A pair (r,k) denotes the old reverse index and the horizontal copy.
-- The domain extends arbitrarily far into the future (negative r).
def nearSide (r : Int) : Prop := r ≤ 3872 ∨ (3875 ≤ r ∧ r ≤ 3876)
def farSide (r : Int) : Prop := (4025 ≤ r ∧ r ≤ 4026) ∨ (4029 ≤ r ∧ r ≤ 7153)
def band (r : Int) : Prop :=
  (3873 ≤ r ∧ r ≤ 3874) ∨ (3877 ≤ r ∧ r ≤ 4024) ∨ (4027 ≤ r ∧ r ≤ 4028)
def image (i r k : Int) : Prop :=
  (nearSide r ∧ k = 0) ∨ (farSide r ∧ k = i) ∨ (band r ∧ 0 ≤ k ∧ k ≤ i)
def slot (r k : Int) := r + 152*k

theorem bounds {i r k : Int} (hi : 0 ≤ i) (p : image i r k) :
    r ≤ 7153 ∧ 0 ≤ k ∧ k ≤ i ∧ slot r k ≤ span (146+4*i)+1 ∧
    (slot r k = span (146+4*i)+1 ↔ r = 7153) ∧
    (k ≠ 0 → 3873 ≤ r) := by
  unfold image nearSide farSide band at p
  unfold slot span
  omega

theorem order {r s k : Int} : slot r k < slot s k ↔ r < s := by
  unfold slot
  omega

theorem unique {i r s k j : Int} (hi : 0 ≤ i)
    (p : image i r k) (q : image i s j) (e : slot r k = slot s j) :
    r = s ∧ k = j := by
  unfold image nearSide farSide band at p q
  unfold slot at e
  by_cases h : k = j
  · omega
  rcases p with (⟨hp,_⟩|⟨hp,_⟩|⟨hp,_⟩) <;>
    rcases q with (⟨hq,_⟩|⟨hq,_⟩|⟨hq,_⟩) <;> omega

theorem cover {i u : Int} (_hi : 0 ≤ i) (hu : u ≤ span (146+4*i)+1) :
    ∃ r k, image i r k ∧ slot r k = u := by
  unfold span at hu
  by_cases h : u ≤ 3872
  · exact ⟨u,0,Or.inl ⟨Or.inl h,rfl⟩,by unfold slot; omega⟩
  by_cases g : 4029+152*i ≤ u
  · refine ⟨u-152*i,i,Or.inr (Or.inl ⟨Or.inr ?_,rfl⟩),?_⟩ <;> (try unfold slot) <;> omega
  let a := (u-3873)/152
  let b := (u-3873)%152
  have h1 : u = 3873 + 152*a + b := by unfold a b; omega
  have h2 : 0 ≤ b ∧ b < 152 := by unfold b; omega
  by_cases h3 : 2 ≤ b ∧ b ≤ 3
  · by_cases z : a = 0
    · refine ⟨u,0,Or.inl ⟨Or.inr ?_,rfl⟩,?_⟩ <;> (try simp only [slot]) <;> omega
    · refine ⟨4025+b,a-1,Or.inr (Or.inr ⟨Or.inr (Or.inr ?_),?_⟩),?_⟩ <;>
        (try simp only [slot]) <;> omega
  by_cases h4 : a ≤ i
  · refine ⟨3873+b,a,Or.inr (Or.inr ⟨?_,?_⟩),?_⟩ <;> (try simp only [slot,band]) <;> omega
  · refine ⟨4025+b,i,Or.inr (Or.inl ⟨Or.inl ?_,rfl⟩),?_⟩ <;> (try simp only [slot]) <;> omega

structure Pose where
  x : Int
  y : Int
  h : Int
  deriving DecidableEq

def move (p : Pose) (dx dy : Int) : Pose := ⟨p.x+dx,p.y+dy,p.h⟩

def periodic (w : Int → Pose) : Prop :=
    ∀ r, 1374 ≤ r → w (r+76) = move (w r) (-8) 0

theorem repeatBlock (w : Int → Pose) (hp : periodic w) (r : Int) (hr : 1374 ≤ r)
    (k : Nat) : w (r+152*k) = move (w r) (-16*k) 0 := by
  induction k with
  | zero => simp [move]
  | succ k ih =>
    rw [show r+152*((k+1:Nat):Int) = r+152*(k:Int)+76+76 by omega,
        hp _ (by omega), hp _ (by omega), ih]
    simp [move]
    omega

-- At the reverse index one earlier than the merger, the walk has
-- south (2) instead of the template's north (0) heading.
def corrected (w : Int → Pose) (l r : Int) : Pose :=
  if r=span l+1 then {w r with h := 2} else w r

theorem copyPose (w : Int → Pose) (hp : periodic w) {i r k : Int}
    (hi : 0 ≤ i) (p : image i r k) :
    corrected w (146+4*i) (slot r k) = move (corrected w 146 r) (-16*k) 0 ∧
    w (slot r k - 1) = move (w (r-1)) (-16*k) 0 := by
  obtain ⟨_,hk,_,_,he,hb⟩ := bounds hi p
  have ht (s : Int) (hs : r-1 ≤ s) : w (slot s k) = move (w s) (-16*k) 0 := by
    by_cases z : k = 0
    · simp [slot,z,move]
    have h := repeatBlock w hp s (by have := hb z; omega) k.toNat
    rw [Int.toNat_of_nonneg hk] at h
    exact h
  constructor
  · unfold corrected
    simp only [ht r (by omega), he, show span 146 + 1 = 7153 by decide]
    split <;> rfl
  · rw [show slot r k - 1 = slot (r-1) k by unfold slot; omega]
    exact ht _ (by omega)

-- All shifts in this theorem are time shifts. Coordinates are absolute.
def follows (w : Int → Pose) (n l : Int) (f : Int → Pose) : Prop :=
    ∀ r, r ≤ span l + 1 →
      f (onset n l - r) = move (corrected w l r) 0 (-4*n)

def fromHere (f g : Int → Pose) (lag start : Int) : Prop :=
    ∀ t, start ≤ t → f t = g (t-lag)

theorem clocks (n l d : Int) :
    contact n (l+4*d) = contact n l + 128*d ∧
    onset n (l+4*d) = onset n l - 560*d ∧
    span (l+4*d) = span l + 152*d := by
  unfold onset contact span
  omega

theorem meeting {w : Int → Pose} {n l d : Int} {f g : Int → Pose}
    (hf : follows w n l f) (hg : follows w n (l+4*d) g) (hd : 0 < d)
    (hn : (w (span l+1)).h = 0) :
    ∀ s, fromHere f g (560*d) s ↔ onset n l - span l ≤ s := by
  obtain ⟨_,ha,hm⟩ := clocks n l d
  intro s
  constructor
  · intro h
    apply Classical.byContradiction
    intro hs
    have he := h (onset n l - (span l + 1)) (by omega)
    rw [hf _ (by omega),show onset n l - (span l+1) - 560*d =
      onset n (l+4*d) - (span l+1) by omega,hg _ (by omega)] at he
    have diff : span l+1 ≠ span (l+4*d)+1 := by omega
    have hh := congrArg Pose.h he
    simp [move,corrected,diff,hn] at hh
  · intro hs t ht
    let r := onset n l - t
    have h1 := hf r (by unfold r; omega)
    have h2 := hg r (by unfold r; omega)
    rw [show onset n l-r=t by unfold r; omega] at h1
    rw [show onset n (l+4*d)-r=t-560*d by unfold r; omega] at h2
    rw [h1,h2]
    unfold corrected
    rw [ite_eq_right (show r ≠ span l+1 by unfold r; omega),
        ite_eq_right (show r ≠ span (l+4*d)+1 by unfold r; omega)]

theorem exactMerge {w : Int → Pose} {n : Int} {d : Int} {f g : Int → Pose}
    (a : Nat) (hp : periodic w)
    (anchor : w 2744 = ⟨-173,-22,1⟩) (prior : w 2745 = ⟨-174,-22,0⟩)
    (hf : follows w n (30+4*a) f) (hg : follows w n (30+4*a+4*d) g) (hd : 0 < d) :
    let l : Int := 30+4*a
    let t := onset n l - span l
    (∀ s, fromHere f g (560*d) s ↔ t ≤ s) ∧
    f t = ⟨-4*l-53,-4*n-22,1⟩ ∧
    f (t-1) = ⟨-4*l-54,-4*n-22,2⟩ ∧
    g (t-1-560*d) = ⟨-4*l-54,-4*n-22,0⟩ := by
  intro l t
  change follows w n l f at hf
  change follows w n (l+4*d) g at hg
  have hm : span l = 2744 + 152*a := by unfold l span; omega
  have h0 : w (span l) = ⟨-4*l-53,-22,1⟩ := by
    rw [hm,repeatBlock w hp _ (by decide),anchor]
    simp [move]; unfold l; omega
  have h1 : w (span l+1) = ⟨-4*l-54,-22,0⟩ := by
    rw [show span l+1 = 2745+152*a by omega,repeatBlock w hp _ (by decide),prior]
    simp [move]; unfold l; omega
  have h2 : (w (span l+1)).h = 0 := by rw [h1]
  have me := meeting hf hg hd h2
  refine ⟨me,?_,?_,?_⟩
  · change f (onset n l - span l) = _
    rw [hf _ (by omega)]
    simp [corrected, ite_eq_right (show span l ≠ span l+1 by omega), h0,move,Pose.mk.injEq]
    omega
  · rw [show t-1 = onset n l - (span l + 1) by unfold t;omega, hf _ (by omega)]
    simp [corrected, h1,move,Pose.mk.injEq]
    omega
  · obtain ⟨_,ha,hb⟩ := clocks n l d
    rw [show t-1-560*d = onset n (l+4*d) - (span l+1) by unfold t;omega,hg _ (by omega)]
    simp [corrected, show span l ≠ span (l+4*d) by omega, h1,move,Pose.mk.injEq]
    omega

-- A function that decreases by two every 104 reverse-index steps
-- cannot have a nonzero eventual period in the same direction.
private theorem repeatShift (x : Int → Int) (b d c : Int) (hd : 0 ≤ d)
    (rule : ∀ r ≤ b, x (r-d) = x r - c) (k : Nat) :
    x (b-d*k) = x b - c*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ d * (k:Int) := Int.mul_nonneg hd (by omega)
    rw [show b-d*((k+1:Nat):Int) = b-d*k-d by
          rw [show ((k+1:Nat):Int) = (k:Int)+1 by omega,Int.mul_add,Int.mul_one]; omega,
        rule _ (by omega),ih]
    rw [show ((k+1:Nat):Int) = (k:Int)+1 by omega,Int.mul_add,Int.mul_one]
    omega

theorem noPeriod (x : Int → Int) (b d : Int) (hb : b ≤ 0) (hd : 0 ≤ d)
    (drift : ∀ r ≤ 0, x (r-104) = x r - 2)
    (same : ∀ r ≤ b, x (r-d) = x r) : d = 0 := by
  have a := repeatShift x b d 0 hd (by simpa using same) 104
  have c := repeatShift x b 104 2 (by decide) (fun r h => drift r (by omega)) d.toNat
  rw [Int.toNat_of_nonneg hd] at c
  have hh : b-d*((104:Nat):Int) = b-104*d := by omega
  rw [hh] at a
  omega

theorem classification {w : Int → Pose} {n m l p lag : Int} {f g : Int → Pose}
    (hl : 30 ≤ l) (hk : 30 ≤ p)
    (hf : follows w n l f) (hg : follows w m p g)
    (drift : ∀ r ≤ 0, (w (r-104)).x = (w r).x - 2) :
    (∃ s, fromHere f g lag s) ↔ n = m ∧ lag = onset n l - onset m p := by
  have h1 (r : Int) (h : r ≤ 0) : f (onset n l-r) = move (w r) 0 (-4*n) := by
    rw [hf r (by unfold span; omega),corrected,ite_eq_right (by unfold span; omega)]
  have h2 (r : Int) (h : r ≤ 0) : g (onset m p-r) = move (w r) 0 (-4*m) := by
    rw [hg r (by unfold span; omega),corrected,ite_eq_right (by unfold span; omega)]
  constructor
  · rintro ⟨s,H⟩
    let d := onset n l - onset m p - lag
    let b := min (min 0 d) (onset n l-s)
    have h0 : b ≤ 0 ∧ b ≤ d ∧ b ≤ onset n l - s := by unfold b; omega
    have eq (r : Int) (hr : r ≤ b) : move (w r) 0 (-4*n) = move (w (r-d)) 0 (-4*m) := by
      rw [← h1 _ (by omega), ← h2 _ (by omega),
          show onset m p-(r-d) = onset n l-r-lag by unfold d; omega]
      exact H _ (by omega)
    have ex (r : Int) (hr : r ≤ b) : (w (r-d)).x = (w r).x := by
      simpa [move] using congrArg Pose.x (eq r hr).symm
    have ez : d=0 := by
      by_cases z : 0 ≤ d
      · exact noPeriod (fun r => (w r).x) b d (by omega) z drift ex
      have h := noPeriod (fun r => (w r).x) (b+d) (-d) (by omega) (by omega) drift
        (fun r hr => by
           have e := ex (r+d) (by omega)
           rw [show r+d-d=r by omega] at e
           rw [show r- -d=r+d by omega]
           exact e.symm)
      omega
    have ey := congrArg Pose.y (eq b (by omega))
    rw [show b-d=b by omega] at ey
    simp only [move] at ey
    unfold d at ez
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨onset n l,?_⟩
    intro t ht
    have a := h1 (onset n l-t) (by omega)
    have c := h2 (onset n l-t) (by omega)
    rw [show onset n l-(onset n l-t)=t by omega] at a
    rw [show t-(onset n l-onset n p)=onset n p-(onset n l-t) by omega,a,c]

end Merge
#print axioms Merge.bounds
#print axioms Merge.unique
#print axioms Merge.cover
#print axioms Merge.order
#print axioms Merge.copyPose
#print axioms Merge.clocks
#print axioms Merge.exactMerge
#print axioms Merge.classification
