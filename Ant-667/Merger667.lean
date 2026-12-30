/-
 Family 124. A conditional formalization of the 667-move merger.
 The finite checks and the ant dynamics giving rise to the templates
 and highways are external. Times before zero may be defined arbitrarily.
 Lean 4.37.1 with Std. MIT. Payden Miller, 2026. Developed with OpenAI Codex.
-/
import Merge
namespace Merger667
open Merge

-- Standard board (l,n-l), exceptional board (b,e), n=b+e.
def allowed (l b e : Int) : Prop :=
    30 ≤ l ∧ l % 4 = 2 ∧ 29 ≤ b+e-l ∧ b % 4 = 2 ∧
    ((e = 27 ∧ 34 ≤ b) ∨ (e = 21 ∧ 58 ≤ b))

-- Use these expressions only on the specified two exterior lines.
def outerDelay (b e : Int) : Int :=
    if e = 27 then 3208*b + 277000 else 3736*b + 423228

def outerOnset (b e : Int) := contact (b+e) b + outerDelay b e

def lag (l b e : Int) : Int :=
    if e = 27 then 534*b - 140*l - 26096 else 6*b - 140*l - 194968

theorem clocks {l b e : Int} (p : allowed l b e) :
    onset (b+e) l - outerOnset b e = lag l b e ∧
    contact (b+e) b - contact (b+e) l = 32*(b-l) ∧
    lag l b e % 8 = 4 ∧ lag l b e ≠ 0 := by
  unfold onset outerOnset contact outerDelay lag
  unfold allowed at p
  split <;> omega

-- The lower bound is arbitrary, giving infinitely many different rows.
theorem spectrum (j : Int) :
    (∀ lower : Int, ∃ l b : Int, lower < b ∧ allowed l b 21 ∧
      onset (b+21) l - outerOnset b 21 = j) ↔ j % 8 = 4 := by
  constructor
  · intro h
    obtain ⟨l,b,_,p,he⟩ := h 0
    rw [← he,(clocks p).1]
    exact (clocks p).2.2.1
  · intro hj lower
    let z := j / 8
    let t := max z (-z) + max lower 0
    let l := 38-4*z+12*t
    let b := 33382-92*z+280*t
    have hl : lower < b := by unfold b t; omega
    have ha : allowed l b 21 := by
      unfold allowed l b t
      omega
    refine ⟨l,b,hl,ha,?_⟩
    rw [(clocks ha).1,lag,ite_eq_right (by decide)]
    unfold l b z
    omega

def highway (f : Int → Pose) (A : Int) : Prop :=
    ∀ t ≥ A, f (t+104) = move (f t) (-2) (-2)

-- A normalized exterior template agrees with W through r=667 and
-- faces east at r=668. Only one forward highway period is needed.
def window (w : Int → Pose) (n B : Int) (g : Int → Pose) : Prop :=
    (∀ r, -103 ≤ r → r ≤ 667 → g (B-r) = move (w r) 0 (-4*n)) ∧
    g (B-668) = ⟨-13,-4*n-30,1⟩

-- A whole suffix in a single final tag translates the certified window.
theorem liftWindow {w g g' : Int → Pose} {n B B' k : Int}
    (cert : window w n B g)
    (shift : ∀ r, -103 ≤ r → r ≤ 668 → g' (B'-r) = move (g (B-r)) 0 (-16*k)) :
    window w (n+4*k) B' g' := by
  constructor
  · intro r h1 h2
    rw [shift r h1 (by omega),cert.1 r h1 h2]
    simp [move]
    omega
  · rw [shift 668 (by decide) (by decide),cert.2]
    simp [move]
    omega

-- Extend the finite matched interval by the two highway laws.
theorem propagate {f g : Int → Pose} {A B : Int}
    (hf : highway f A) (hg : highway g B)
    (eq : ∀ r : Int, -103 ≤ r → r ≤ 667 → f (A-r) = g (B-r)) :
    fromHere f g (A-B) (A-667) := by
  have future (k : Nat) : f (A+k) = g (B+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h : k < 104
      · have e := eq (-(k:Int)) (by omega) (by omega)
        simpa using e
      · have hstep (c : Int) : c+(k:Int) = c+((k-104:Nat):Int)+104 := by omega
        rw [hstep A,hstep B,hf _ (by omega),hg _ (by omega),ih (k-104) (by omega)]
  intro t ht
  by_cases h : t < A
  · have he := eq (A-t) (by omega) (by omega)
    rw [show A-(A-t)=t by omega, show B-(A-t)=t-(A-B) by omega] at he
    exact he
  · have he := future (t-A).toNat
    rw [show A+((t-A).toNat:Int)=t by omega,show B+((t-A).toNat:Int)=t-(A-B) by omega] at he
    exact he

-- Two clock offsets agreeing forever would make the horizontal coordinate
-- of the second walk eventually periodic. A highway forbids this.
private theorem ordered {f g : Int → Pose} {B j k s t : Int}
    (hg : highway g B) (h : j ≤ k)
    (hj : fromHere f g j s) (hk : fromHere f g k t) : j = k := by
  let x := fun r : Int => (g (B-r)).x
  let b := min 0 (B+k-max s t)
  have drift (r : Int) (hr : r ≤ 0) : x (r-104) = x r - 2 := by
    unfold x
    rw [show B-(r-104)=B-r+104 by omega,hg _ (by omega)]
    simp [move,Int.sub_eq_add_neg]
  have same (r : Int) (hr : r ≤ b) : x (r-(k-j)) = x r := by
    have hb : r ≤ B+k-max s t := by unfold b at hr; omega
    have he := (hj (B-r+k) (by omega)).symm.trans (hk (B-r+k) (by omega))
    rw [show B-r+k-j=B-(r-(k-j)) by omega,show B-r+k-k=B-r by omega] at he
    exact congrArg Pose.x he
  have := noPeriod x b (k-j) (by unfold b; omega) (by omega) drift same
  omega

theorem uniqueLag {f g : Int → Pose} {B j k s t : Int}
    (hg : highway g B) (hj : fromHere f g j s) (hk : fromHere f g k t) : j = k := by
  by_cases h : j ≤ k
  · exact ordered hg h hj hk
  · exact (ordered hg (by omega) hk hj).symm

theorem exact667 {w f g : Int → Pose} {n l B : Int}
    (hl : 30 ≤ l) (hf : follows w n l f)
    (hw : highway f (onset n l)) (he : highway g B)
    (win : window w n B g)
    (meet : w 667 = ⟨-13,-31,2⟩) (prev : w 668 = ⟨-13,-30,3⟩) :
    let A := onset n l
    (∀ j s, fromHere f g j s ↔ j = A-B ∧ A-667 ≤ s) ∧
    f (A-667) = ⟨-13,-4*n-31,2⟩ ∧ g (B-667) = ⟨-13,-4*n-31,2⟩ ∧
    f (A-668) = ⟨-13,-4*n-30,3⟩ ∧ g (B-668) = ⟨-13,-4*n-30,1⟩ := by
  intro A
  have regular (r : Int) (hr : r ≤ 668) : f (A-r) = move (w r) 0 (-4*n) := by
    unfold A
    rw [hf _ (by unfold span; omega), corrected, ite_eq_right (by unfold span; omega)]
  have h := propagate hw he (fun r a b => (regular r (by omega)).trans (win.1 r a b).symm)
  have h1 : f (A-668) = ⟨-13,-4*n-30,3⟩ := by
    rw [regular _ (by decide),prev]
    simp [move]; omega
  have h2 : f (A-667) = ⟨-13,-4*n-31,2⟩ := by
    rw [regular _ (by decide),meet]
    simp [move]; omega
  refine ⟨?_,h2,?_,h1,win.2⟩
  · intro j s
    constructor
    · intro h3
      have hj : j = A-B := uniqueLag he h3 h
      refine ⟨hj,?_⟩
      apply Classical.byContradiction
      intro hs
      have h4 := h3 (A-668) (by omega)
      rw [h1,show A-668-j=B-668 by omega,win.2] at h4
      exact (by decide : (3:Int) ≠ 1) (congrArg Pose.h h4)
    · rintro ⟨rfl,hs⟩ u hu
      exact h u (by unfold A at hs; omega)
  · rw [win.1 _ (by decide) (by decide),← regular _ (by decide),h2]

end Merger667
#print axioms Merger667.clocks
#print axioms Merger667.spectrum
#print axioms Merger667.liftWindow
#print axioms Merger667.propagate
#print axioms Merger667.uniqueLag
#print axioms Merger667.exact667
