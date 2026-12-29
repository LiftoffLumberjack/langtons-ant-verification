import Model
/-! The ten relevant sites. The eight transitions are evaluated on relative
coordinates. Matching local inputs suffice for the same transitions anywhere. -/
namespace Sync
open Ant
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def add (o p : Pt) : Pt := (o.1+p.1,o.2+p.2)
def sub (o p : Pt) : Pt := (p.1-o.1,p.2-o.2)
@[simp] theorem sub_add (o p : Pt) : sub o (add o p) = p := by
  apply Prod.ext <;> simp only [sub,add] <;> omega
@[simp] theorem add_sub (o p : Pt) : add o (sub o p) = p := by
  apply Prod.ext <;> simp only [sub,add] <;> omega
@[simp] theorem add_eq (o p q : Pt) : add o p = add o q ↔ p = q := by
  constructor
  · intro e
    simpa only [sub_add] using congrArg (sub o) e
  · exact congrArg (add o)
theorem go_add (o p : Pt) (d : Dir) : go (add o p) d = add o (go p d) := by
  simp only [go, add, Int.add_assoc]

def cells : List Pt := [(0,1),(1,1),(2,1),(0,0),(1,0),(2,0),(3,0),(1,-1),(2,-1),(3,-1)]
def old : Pt → Nat
  | (2,0) => 2 | (3,0) => 4 | (1,-1) => 1 | (2,-1) => 5 | (3,-1) => 6
  | _ => 0
def total : Pt → Nat
  | (0,1) => 6 | (1,1) => 6 | (2,1) => 2 | (0,0) => 4 | (1,0) => 4
  | (2,0) => 4 | (3,0) => 4 | (1,-1) => 2 | (2,-1) => 6 | (3,-1) => 6
  | _ => 0
def shape : Option Bool → List Pt
  | none => []
  | some false => [(0,0),(0,1),(1,1)]
  | some true => [(1,0),(1,1),(2,1)]
def marksAt (o : Pt) (a : Option Bool) := (shape a).map (add o) ++ marks
def board (o : Pt) (a : Option Bool) : Board := fun z => decide (z ∈ marksAt o a)
@[simp] theorem ref_board (o : Pt) : board o none = seed := rfl
def bits (a : Option Bool) : Board := fun p => decide (p ∈ shape a)
def sim (a : Option Bool) : Nat → State
 | 0 => ⟨(1,0), .w, old⟩
 | k+1 => step (bits a) (sim a k)
def finalInk (a : Option Bool) (p : Pt) := ink (bits a p) ((sim a 8).hits p)
def clean (a : Option Bool) (p : Pt) : Bool :=
  let b := (sim none 8).hits p
  let h := (sim a 8).hits p
  decide (b ≤ total p ∧ b < total p + h ∧ total p + h ≤ b + 12 ∧
     (finalInk a p ≠ finalInk none p → b = total p))
theorem checked (a : Option Bool) :
    (List.range 8).all (fun k => decide ((sim a k).p ∈ cells)) = true ∧
    (sim a 8).p = (1,0) ∧ (sim a 8).d = .w ∧ cells.all (clean a) = true ∧
    (shape a).all (fun p => decide (p ∈ cells ∧ old p = 0)) = true := by
  cases a with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

theorem local_run (a : Option Bool) (k : Nat) (h : k < 8) : (sim a k).p ∈ cells :=
  of_decide_eq_true (List.all_eq_true.mp (checked a).1 k (List.mem_range.mpr h))
theorem fresh (a : Option Bool) {p : Pt} (h : p ∈ shape a) : p ∈ cells ∧ old p = 0 :=
  of_decide_eq_true (List.all_eq_true.mp (checked a).2.2.2.2 p h)

structure Ready (o : Pt) (s : Nat) : Prop where
  pos : (run seed s).p = add o (1,0)
  face : (run seed s).d = .w
  blank : ∀ p ∈ cells, seed (add o p) = false
  earlier : ∀ p ∈ cells, (run seed s).hits (add o p) = old p
  number : ∀ p ∈ cells, (chart atlas (add o p)).length = total p

variable {o : Pt} {s : Nat}
theorem mem_at (o : Pt) (a : Option Bool) (z : Pt) :
    z ∈ marksAt o a ↔ sub o z ∈ shape a ∨ z ∈ marks := by
  simp only [marksAt, List.mem_append,List.mem_map]
  constructor
  · rintro (⟨p,h,rfl⟩|h)
    · exact Or.inl (by simpa only [sub_add])
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl ⟨_,h,add_sub o z⟩
    · exact Or.inr h

theorem same_away (o : Pt) (a : Option Bool) {z : Pt}
    (h : sub o z ∉ shape a) : board o a z = seed z := by
  simp [board,seed,mem_at,h]

theorem Ready.input (R : Ready o s) (a : Option Bool) (p : Pt) (h : p ∈ cells) :
    board o a (add o p) = bits a p := by
  have no : add o p ∉ marks := of_decide_eq_false (R.blank p h)
  simp [board,bits,mem_at,no]

theorem Ready.prefix (R : Ready o s) (a : Option Bool) (k : Nat) (hk : k ≤ s) :
    run (board o a) k = run seed k := by
  apply before
  intro t ht
  apply same_away
  intro h
  have f := fresh a h
  have g := R.earlier _ f.1
  rw [add_sub, f.2] at g
  exact no_prior g (show t < s by omega) rfl

theorem Ready.window (R : Ready o s) (a : Option Bool) (k : Nat) (hk : k ≤ 8) :
    (run (board o a) (s+k)).p = add o (sim a k).p ∧
    (run (board o a) (s+k)).d = (sim a k).d ∧
    (∀ p ∈ cells, (run (board o a) (s+k)).hits (add o p) = (sim a k).hits p) ∧
    (∀ z, sub o z ∉ cells → (run (board o a) (s+k)).hits z = (run seed s).hits z) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, R.prefix a s (Nat.le_refl _)]
    exact ⟨R.pos,R.face,R.earlier,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨pos,face,count,out⟩ := ih (by omega)
    have visit := local_run a k (by omega)
    have read : (run (board o a) (s+k)).read (board o a) = (sim a k).read (bits a) := by
      rw [State.read,pos,count _ visit,R.input a _ visit]
      rfl
    rw [← Nat.add_assoc, run,sim]
    simp only [step, pos, face, read, go_add, add_eq, true_and]
    constructor
    · intro p hp
      rw [count p hp]
    · intro z hz
      have e : add o (sim a k).p ≠ z := by
        rintro rfl
        exact hz (by simpa only [sub_add])
      rw [ite_eq_right e, out z hz,Nat.add_zero]
end Sync
