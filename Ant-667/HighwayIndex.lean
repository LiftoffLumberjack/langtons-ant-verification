/-
 Family 124. A time-shift invariant for southwest highways.
 Lean 4.37.1 with Std. MIT. Payden Miller, 2026. Developed with OpenAI Codex.
-/
import Merge

namespace HighwayIndex
open Merge

def highway (f : Int → Pose) (A : Int) : Prop :=
    ∀ t ≥ A, f (t+104) = move (f t) (-2) (-2)

def diagonal (p : Pose) : Int := p.x - p.y

-- Sum the diagonal coordinates at times t through t+n-1.
def block (f : Int → Pose) (t : Int) : Nat → Int
  | 0 => 0
  | n+1 => block f t n + diagonal (f (t+n))

def index (f : Int → Pose) (t : Int) : Int := block f t 104

-- Moving a window forward removes its first term and adds one new term.
private theorem slide (f : Int → Pose) (t : Int) (n : Nat) :
    block f (t+1) n - block f t n = diagonal (f (t+n)) - diagonal (f t) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,block,show t+1+(n:Int)=t+((n+1:Nat):Int) by omega]
    omega

theorem phase {f : Int → Pose} {A t : Int} (hf : highway f A) (ht : A ≤ t) :
    index f t = index f A := by
  have step (s : Int) (hs : A ≤ s) : index f (s+1) = index f s := by
    have h := slide f s 104
    change index f (s+1) - index f s = diagonal (f (s+104)) - diagonal (f s) at h
    rw [hf s hs] at h
    simp only [diagonal,move] at h
    omega
  have allSteps (k : Nat) : index f (A+k) = index f A := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show A+((k+1:Nat):Int)=A+k+1 by omega,step _ (by omega),ih]
  have h := allSteps (t-A).toNat
  rw [show A+((t-A).toNat:Int)=t by omega] at h
  exact h

-- Even an agreement limited to one block suffices for the translation rule.
private theorem shiftedBlock {f g : Int → Pose} {t s u v : Int} (n : Nat)
    (matchPose : ∀ k : Nat, k < n → f (t+k) = move (g (s+k)) u v) :
    block f t n = block g s n + (n:Int)*(u-v) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,block,ih (fun k hk => matchPose k (by omega)),matchPose n (by omega),
        show ((n+1:Nat):Int)=(n:Int)+1 by omega,Int.add_mul,Int.one_mul]
    simp only [diagonal,move]
    omega

theorem translate {f g : Int → Pose} {t s u v : Int}
    (matchPose : ∀ k : Nat, k < 104 → f (t+k) = move (g (s+k)) u v) :
    index f t = index g s + 104*(u-v) :=
  shiftedBlock 104 matchPose

-- Move both windows far enough that their poses agree with the specified lag.
theorem invariant {f g : Int → Pose} {A B lag start : Int}
    (hf : highway f A) (hg : highway g B) (agree : fromHere f g lag start) :
    index f A = index g B := by
  let t := max start (max A (B+lag))
  rw [← phase hf (show A ≤ t by unfold t; omega),
      ← phase hg (show B ≤ t-lag by unfold t; omega)]
  have same (k : Nat) (_hk : k < 104) : f (t+k) = move (g (t-lag+k)) 0 0 := by
    rw [agree _ (by unfold t; omega),show t+(k:Int)-lag=t-lag+k by omega]
    simp [move]
  simpa using translate same

theorem uniqueRow {f g : Int → Pose} {A B lag start m n : Int}
    (hf : highway f A) (hg : highway g B) (agree : fromHere f g lag start)
    (fa : index f A = 2814 + 416*m) (gb : index g B = 2814 + 416*n) :
    m = n := by
  have h := invariant hf hg agree
  omega

end HighwayIndex
#print axioms HighwayIndex.phase
#print axioms HighwayIndex.translate
#print axioms HighwayIndex.invariant
#print axioms HighwayIndex.uniqueRow
