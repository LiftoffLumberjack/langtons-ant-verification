module

public import AntSurgery.Reduction
public import AntSurgery.Grid

/-!
This file is by the Codex agent.

# A finite certificate and its checker

The certificate contains only integer data. A reference can point to an
earlier line only. The proof of the Boolean checker goes through the
semantic derivation, whose requests include infinite sets of starts.
-/

@[expose] public section

namespace AntSurgery

open Walk Trail

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Finite

instance below (q : Nat → Prop) [DecidablePred q] (b : Nat) :
    Decidable (∀ i, i < b → q i) :=
  decidable_of_iff (∀ i : Fin b, q i.val)
    ⟨fun h i hi => h ⟨i,hi⟩,fun h i=>h i.val i.isLt⟩

instance some (q : Nat → Prop) [DecidablePred q] (b : Nat) :
    Decidable (∃ i, i < b ∧ q i) :=
  decidable_of_iff (∃ i : Fin b, q i.val)
    ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,l,h⟩=>⟨⟨i,l⟩,h⟩⟩

instance valid (F : Finish) (S : Board) : Decidable (F.Valid S) := by
   unfold Finish.Valid
   infer_instance

instance clear (F : Finish) (S : Board) (r : Nat) (s t w : Int) :
    Decidable (F.Clear S r s t w) := by unfold Finish.Clear; infer_instance

instance closed (C : Cut) (S : Board) (F : Finish) : Decidable (C.Clear S F) := by
  unfold Cut.Clear
  infer_instance

instance equal (C : Cut) (S : Board) (F : Finish) : Decidable (C.Equal S F) := by
  unfold Cut.Equal
  infer_instance

instance direction (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ h : Int, (h = 1 ∨ h = -1) ∧ P h) :=
  decidable_of_iff (P 1 ∨ P (-1)) (by
    constructor
    · rintro (a|a)
      · exact ⟨1,Or.inl rfl,a⟩
      · exact ⟨-1,Or.inr rfl,a⟩
    · rintro ⟨h,rfl|rfl,a⟩
      · exact .inl a
      · exact .inr a)

instance pass (a : World) (s : Int) (i j : Nat) : Decidable (Passage a s i j) :=
  decidable_of_iff (∀ n, n < j → i ≤ n → n+104<j →
    (run (n+104) a).pos=plus (run n a).pos (2*s,2*s) ∧
    (run (n+104) a).dir=(run n a).dir)
    ⟨fun h n l r => h n (by omega) l r,fun h n _ => h n⟩

instance centred (C : Cut) (S : Board) (F : Finish) : Decidable (C.Centred S F) := by
  unfold Cut.Centred
  infer_instance

instance good (C : Cut) (S : Board) (F : Finish) : Decidable (C.Valid S F) := by
  unfold Cut.Valid EmptyAlong
  infer_instance

instance fits (C : Cut) (S : Board) (q v : Square) : Decidable (C.Fits S q v) := by
  unfold Cut.Fits
  infer_instance

instance fresh (F : Finish) (S : Board) (r i : Nat) : Decidable (F.Fresh S r i) := by
  unfold Finish.Fresh
  infer_instance

/-- The order on the clocks need only be read up to this step. -/
def due (S : Board) (n : Nat) : Prop :=
  let q := (run n (start S)).pos
  q ∉ S ∧ First (start S) q n ∧ ∀ z ∈ S, ∃ m, m < n ∧ First (start S) z m

instance first (a : World) (z : Square) (n : Nat) : Decidable (First a z n) := by
  unfold First
  infer_instance

instance contact (S : Board) (n : Nat) : Decidable (due S n) := by
  unfold due
  infer_instance

theorem clock {S : Board} {j : Nat} (h : New S (run j (start S)).pos) :
    ∃ n, n ≤ j ∧ due S n ∧ (run n (start S)).pos = (run j (start S)).pos := by
  obtain ⟨no,n,f,g⟩:=h
  have early : n ≤ j := by
    by_cases late : j < n
    · exact absurd rfl (f.2 _ late)
    omega
  refine ⟨n,early,?_,f.1⟩
  unfold due
  simp only [f.1]
  exact ⟨no,f,g⟩

end Finite

/-- Discrete objects on the work list. A row is the sequence of starts
with one more square, displaced in a constant way. -/
inductive Aim where
  | exactOne (S : Board)
  | line (S : Board) (q v : Square)
  | stack (S : Board) (s t w : Int) (k wait : Nat)
  deriving DecidableEq

def Aim.request : Aim → Request
  | .exactOne S => point S
  | .line S q v => row S q v
  | .stack S s t w k wait => sheets S ⟨s,t,w,k,wait⟩

abbrev History := List (Nat × Aim)

/-- Each constructor stores the numerical data for a rule. -/
inductive Rule where
  | stop (F : Finish)
  | single (R : Grid.Record) (x y : Nat)
  | copies (F : Finish)
  | translate (F : Finish) (C : Cut)
  | advance (m : Nat)
  | contact (F : Finish) (r : Nat)

structure Line where
  left : Nat
  aim : Aim
  how : Rule

namespace Line
open Finite

/-- The earlier lines form a small database of checked judgements. -/
def needed (A : History) (k : Nat) (S : Board) (F : Finish) (r : Nat) : Prop :=
  (∀ j, j < F.time+r →
    due S j → (k,Aim.exactOne (S++[(run j (start S)).pos])) ∈ A) ∧
  ∀ i, i < 104 → F.Fresh S r i →
    (k,Aim.line S (F.atStep S (r+i)) (drift F.heading)) ∈ A

instance children (A : History) (k : Nat) (S : Board) (F : Finish) (r : Nat) :
    Decidable (needed A k S F r) := by unfold needed; infer_instance

/-- The checker is total. Missing references, wrong budgets and wrong
combinations of rule and request all reject. -/
def test (A : History) : Nat → Aim → Rule → Bool
  | 0, .exactOne S, .stop F => decide (F.Valid S)
  | 0, .exactOne S, .single R x y => decide (S=[Grid.placed R x y]) && Grid.one R x y
  | 0, .stack S s t w k N, .copies F => decide (Cut.Valid ⟨s,t,w,k,N⟩ S F)
  | 0, .line S z v, .translate F C =>
     decide (C.Fits S z v ∧ C.Valid (S ++ [target z v 1]) F)
  | k, .line S z v, .advance m =>
     decide ((∀ i, i < m → (k,Aim.exactOne (S++[target z v i])) ∈ A) ∧
       (k,Aim.line S (target z v m) v) ∈ A)
  | k+1, .exactOne S, .contact F r => decide (F.Valid S ∧ needed A k S F r)
  | _,_,_ => false

def Justified (A : History) : Prop :=
  ∀ k a, (k,a) ∈ A → Settled k a.request

theorem checked (A : History) (history : Justified A) (k : Nat) (a : Aim) (r : Rule)
    (ok : test A k a r = true) : Settled k a.request := by
  cases r <;> cases a <;> cases k <;> simp only [test,decide_eq_true_eq,Bool.and_eq_true,
      Bool.false_eq_true] at ok <;> try contradiction
  case stop.exactOne.zero S F =>
    exact .last _ _ ok
  case single.exactOne.zero R x y S =>
    obtain ⟨rfl,w⟩:=ok
    exact .last _ _ (Grid.one_sound _ _ _ w)
  case copies.stack.zero F S s t w k N =>
    exact .strip S F ⟨s,t,w,k,N⟩ ok
  case translate.line.zero F C S z v =>
    exact .translate _ _ _ _ _ ok.1 ok.2
  case advance.line.zero m S z v =>
    exact .later 0 _ _ _ m (fun i hi=>history _ _ (ok.1 i hi)) (history _ _ ok.2)
  case advance.line.succ m S z v k =>
    exact .later (k+1) _ _ _ m (fun i hi=>history _ _ (ok.1 i hi)) (history _ _ ok.2)
  case contact.exactOne.succ F r S k =>
    refine .grow k S F r ok.1 ?_ (fun i hi fresh => history _ _ (ok.2.2 i hi fresh))
    intro j hj new
    obtain ⟨n,le,due,eq⟩:=clock new
    rw [←eq]
    exact history _ _ (ok.2.1 n (by omega) due)

end Line

structure Certificate where
  squares : Nat
  lines : List Line

namespace Certificate

def accepts (goal : Nat × Aim) : List Line → History → Bool
  | [],A => decide (goal ∈ A)
  | line :: rest,A =>
      cond (Line.test A line.left line.aim line.how)
        (accepts goal rest ((line.left,line.aim)::A)) false

def check (c : Certificate) : Bool := accepts (c.squares,.exactOne []) c.lines []

theorem correct (goal : Nat × Aim) (lines : List Line) (A : History) (valid : Line.Justified A)
    (pass : accepts goal lines A = true) : Settled goal.1 goal.2.request := by
  induction lines generalizing A with
  | nil => exact valid _ _ (of_decide_eq_true pass)
  | cons line rest ih =>
    rw [accepts] at pass
    cases t : Line.test A line.left line.aim line.how with
    | false => rw [t] at pass; cases pass
    | true =>
      rw [t] at pass
      apply ih _ _ pass
      intro k a mem
      rcases List.mem_cons.mp mem with e|m
      · cases e
        exact Line.checked _ valid _ _ _ t
      · exact valid _ _ m

end Certificate

theorem reduction (c : Certificate) (checked : c.check = true)
    (S : Board) (few : S.length ≤ c.squares) : Highway (start S) :=
  reduction_of_settled c.squares
    (Certificate.correct _ _ [] (fun _ _ h=>by cases h) checked) S few

#print axioms reduction

end AntSurgery
end
