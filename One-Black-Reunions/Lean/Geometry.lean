import Std

/-!
# Same-direction highway geometry for family 124

Inputs are the four canonical incoming-heading words from Ant-Classification's
calculator.html. The anchor is (p,b) at clock G. Differences dp, db, δ always
mean second minus first. All directions use east = +x, north = +y.

This file concerns canonical periodic tails only. It makes no assumption that
arbitrary anchor differences can be realised by pairs of family members.
-/

namespace ReunionGeometry

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

inductive Drift where
  | nw | se | ne | sw
  deriving DecidableEq, Repr

def u : Drift → Int
  | .nw | .sw => -2
  | .ne | .se => 2

def v : Drift → Int
  | .nw | .ne => 2
  | .se | .sw => -2

def word : Drift → String
  | .nw => "ENENWNESWSESWNENWNWNESWSWSENWNESWSWNWNESWSENWNWNESWSWNESENWSWSWNESESENESENWSWNWSWNESENESESENENWNWNWSWNES"
  | .se => "ENENESWNWNWSWNWSENESENESWNWSWNWNWSWSESESENESWNWSWSESWNENWNESWSESESWNENENWSESWNENESESWNENWSESESWNENESWNWS"
  | .ne => "ENENENWNESWSESENESWNWSWNESENENESWNWNWSENESWNWNENESWNWSENENESWNWNESWSENWNWNESWSWSESWSENWNENWNESWSESWSWSES"
  | .sw => "ENENWNENWSESWSESWNENWNENENWNWSWSWSESWNENWNWSWNESENESWNWSWSWNESESENWSWNESESWSWNESENWSWSWNESESWNENWSESESWN"

structure Pose where
  x : Int
  y : Int
  heading : Char
  deriving DecidableEq, Repr

def move (p : Pose) (c : Char) : Pose :=
  match c with
  | 'N' => ⟨p.x, p.y+1, c⟩
  | 'S' => ⟨p.x, p.y-1, c⟩
  | 'W' => ⟨p.x-1, p.y, c⟩
  | _   => ⟨p.x+1, p.y, c⟩

/-- At phase 0 the pose is (0,0,E). Each move takes the next incoming heading. -/
def walk (h : Drift) : List Pose :=
  (word h).toList.tail.scanl move ⟨0,0,'E'⟩

theorem walk_valid (h : Drift) :
    (word h).toList.head? = some 'E' ∧
    (word h).toList.all (fun c => ['E','N','W','S'].contains c) = true ∧
    (walk h).length = 104 ∧
    ((walk h).getLast?.map (fun p => move p 'E')) = some ⟨u h, v h, 'E'⟩ := by
  cases h <;> decide +kernel

def shift (h : Drift) (p : Pose) : Pose := ⟨p.x + u h, p.y + v h, p.heading⟩

/-- Pair phase i of the first tail with phase i+r of the second, allowing
one wrap in the second word. The remaining whole periods are handled below. -/
def pairs (h : Drift) (r : Nat) : List (Pose × Pose) :=
  let w := walk h
  w.zip ((w ++ w.map (shift h)).drop r)

def phase (δ : Int) := ((-δ) % 104).toNat
def winding (δ : Int) := (-δ) / 104

/-- One Boolean per phase, with both comparisons in the frame of the first anchor. -/
def matchPose (h : Drift) (dp db δ : Int) (pq : Pose × Pose) : Bool :=
  decide (pq.1.heading = pq.2.heading ∧
          pq.1.x = pq.2.x + dp + winding δ * u h ∧
          pq.1.y = pq.2.y + db + winding δ * v h)

def count (h : Drift) (dp db δ : Int) : Nat :=
  (pairs h (phase δ)).countP (matchPose h dp db δ)

/-- Enumerate the unique candidate (db,δ) for each pose pair and given dp. -/
def candidate (h : Drift) (r : Nat) (dp : Int) (pq : Pose × Pose) : Option (Int × Int) :=
  let dx := pq.1.x - pq.2.x - dp
  if pq.1.heading = pq.2.heading ∧ dx % 2 = 0 then
    let z := dx / u h
    some (pq.1.y - pq.2.y - z * v h, -(r:Int) - 104*z)
  else none

theorem candidate_iff (h : Drift) (dp db δ : Int) (pq : Pose × Pose) :
    candidate h (phase δ) dp pq = some (db, δ) ↔ matchPose h dp db δ pq = true := by
  rw [matchPose, decide_eq_true_eq]
  by_cases he : pq.1.heading = pq.2.heading
  · cases h <;> simp [candidate, phase, winding, he, u, v]
      <;> constructor <;> intro <;> omega
  · simp [candidate, he]

def candidates (h : Drift) (r : Nat) (dp : Int) :=
  (pairs h r).filterMap (candidate h r dp)

theorem count_eq (h : Drift) (dp db δ : Int) :
    count h dp db δ = (candidates h (phase δ) dp).count (db,δ) := by
  unfold count candidates
  rw [List.count_filterMap]
  apply List.countP_congr
  intro pq _
  rw [beq_iff_eq, candidate_iff]

/-- Exact count for dp = db = 0 and δ ≡ 4 mod 8, indexed by |δ|. -/
def anchorCount : Nat → Nat
  | 4 => 14
  | 12 => 9
  | 20 => 3
  | 28 => 2
  | 44 => 2
  | 60 => 2
  | 68 => 3
  | 76 => 3
  | 84 => 3
  | 92 => 8
  | 100 => 4
  | 108 => 2
  | 116 => 1
  | 124 => 4
  | 132 => 3
  | 140 => 2
  | 244 => 1
  | 252 => 2
  | _ => 0

private def small (b t : Int) : Prop :=
  -9 ≤ b ∧ b ≤ 9 ∧ -446 ≤ t ∧ t ≤ 446

private instance (b t : Int) : Decidable (small b t) := by unfold small; infer_instance

private def boundCheck (h : Drift) : Bool :=
  (List.range 104).all fun r =>
    [-1,0,1].all fun dp =>
      (candidates h r dp).all fun z => decide (small z.1 z.2)

private theorem boundChecked (h : Drift) : boundCheck h = true := by
  cases h <;> decide +kernel

theorem bounds_of_pos (h : Drift) (dp db δ : Int) (hp : -1 ≤ dp ∧ dp ≤ 1)
    (hc : 0 < count h dp db δ) : -9 ≤ db ∧ db ≤ 9 ∧ -446 ≤ δ ∧ δ ≤ 446 := by
  rw [count_eq] at hc
  have hr : phase δ ∈ List.range 104 := List.mem_range.mpr (by unfold phase; omega)
  have hdp : dp ∈ ([-1,0,1] : List Int) := by simp only [List.mem_cons, List.not_mem_nil]; omega
  have ha := List.all_eq_true.mp (boundChecked h) (phase δ) hr
  have hb := List.all_eq_true.mp ha dp hdp
  exact of_decide_eq_true (List.all_eq_true.mp hb (db,δ) (List.count_pos_iff.mp hc))

private def anchorCheck (h : Drift) : Bool :=
  (List.range 893).all fun i =>
    let δ := (i:Int) - 446
    if δ % 8 = 4 then decide (count h 0 0 δ = anchorCount δ.natAbs) else true

private theorem anchorChecked (h : Drift) : anchorCheck h = true := by
  cases h <;> decide +kernel

theorem same_anchor (h : Drift) (δ : Int) (ht : δ % 8 = 4) :
    count h 0 0 δ = anchorCount δ.natAbs := by
  by_cases hb : -446 ≤ δ ∧ δ ≤ 446
  · have hi : (δ+446).toNat ∈ List.range 893 := List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp (anchorChecked h) _ hi
    have he : ((δ+446).toNat:Int) - 446 = δ := by omega
    simpa only [he, ht, ite_true, decide_eq_true_eq] using hh
  · have hn : count h 0 0 δ = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      have := bounds_of_pos h 0 0 δ (by decide) hpos
      omega
    rw [hn]
    unfold anchorCount
    split <;> omega

end ReunionGeometry

#print axioms ReunionGeometry.bounds_of_pos
#print axioms ReunionGeometry.same_anchor
