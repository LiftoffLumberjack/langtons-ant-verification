module

public import AntSurgery.Finish
public import AntSurgery.Tree
public import AntSurgery.Books

/-!
This file is by the Codex agent.

# Reduction to finite derivations

The budget in a judgement counts squares still to come. A child always costs
one. Deletion or repetition preserves the highway of a settled launch. On its
own it says nothing about a square painted at some later contact. For this
reason the repetition rules below pay off a whole row at the last level only.
-/

public section
namespace AntSurgery
open Walk Trail

set_option autoImplicit false
set_option maxHeartbeats 0

abbrev Board := List Square

/-- All descendants through `k` further contacts. -/
@[expose] def Safe : Nat → Board → Prop
  | 0,S => Highway (start S)
  | k+1,S => Highway (start S) ∧ ∀ z, New S z → Safe k (S ++ [z])

theorem Safe.way {k : Nat} {S : Board} (safe : Safe k S) : Highway (start S) := by
  cases k with
  | zero => exact safe
  | succ k => exact safe.1

theorem reach {p : Board} (tr : InTree p) (K : Nat) (small : p.length ≤ K)
    (root : Safe K []) : Safe (K - p.length) p := by
  induction tr with
  | root => simpa
  | @child S z parent fresh ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at small ⊢
    have old := ih (by omega)
    rw [show K-S.length=K-(S.length+1)+1 by omega] at old
    exact old.2 z fresh

/-- A request for a single launch or for a family of launches. -/
abbrev Request := Board → Prop

def point (S : Board) : Request := fun P => P = S

/-- The ant visits the sites of one phase on a translated trail. -/
@[expose] def target (z v : Square) (m : Nat) : Square := plus z (v.1 * m, v.2 * m)
def row (S : Board) (z v : Square) : Request :=
  fun P => ∃ m, P = S ++ [target z v m]

def sheets (S : Board) (C : Cut) : Request :=
  fun P => ∃ m, P = copiesAlong S C.s C.t C.line C.width m

def page {n : Nat} (draw : (Fin n → Nat) → Board) (A : Family n) : Request :=
  fun P => ∃ x, A.Has x ∧ P = draw x

/-- A line of first contacts in the final part of a walk.
`Fresh` asks about a bounded initial segment, including the settling part. -/
@[expose] def Finish.Fresh (F : Finish) (S : Board) (r i : Nat) : Prop :=
  ∀ j, j < r+i → F.atStep S j ≠ F.atStep S (r+i)

theorem Finish.children (F : Finish) (S : Board) (valid : F.Valid S) (r : Nat) (z : Square)
    (new : New S z) :
    (∃ n, n < F.time+r ∧ (run n (start S)).pos = z) ∨
    (∃ i, i < 104 ∧ F.Fresh S r i ∧
      row S (F.atStep S (r+i)) (drift F.heading) (S++[z])) := by
  obtain ⟨_,n,first,_⟩:=new
  by_cases soon : n < F.time+r
  · exact Or.inl ⟨n,soon,first.1⟩
  let a := n-(F.time+r)
  let i := a%104
  let m := a/104
  have hi : i < 104 := Nat.mod_lt a (by decide)
  have when : n = F.time+(r+i+m*104) := by unfold i m a; omega
  have atN : F.atStep S (r+i+m*104) = z := by unfold atStep; rw [← when,first.1]
  refine Or.inr ⟨i,hi,?_,m,?_⟩
  · intro j early eq
    have smaller : j+m*104 < r+i+m*104 := by omega
    apply first.2 (F.time+(j+m*104)) (by omega)
    rw [← atN,F.ray S valid]
    change F.atStep S (j+m*104) = _
    rw [F.ray S valid,eq]
  · rw [← atN,F.ray S valid]; rfl

/-- A strip computation includes an infinite suffix proof, derived
from one period rather than a bound on elapsed time. -/
@[expose] def Cut.Valid (C : Cut) (S : Board) (F : Finish) : Prop :=
  (C.s = 1 ∨ C.s = -1) ∧ (C.t = 1 ∨ C.t = -1) ∧ 0 < C.line ∧
    EmptyAlong S C.s C.t C.line C.width ∧ F.Valid S ∧
    ((C.Clear S F ∧ C.Equal S F) ∨ C.Centred S F)

theorem Cut.printed (C : Cut) (S : Board) (F : Finish) (ok : C.Valid S F) (m : Nat) :
    Highway (start (copiesAlong S C.s C.t C.line C.width m)) := by
  obtain ⟨hs,ht,below,free,valid,byList|byPassage⟩ := ok
  · exact (strip_along S C.s C.t hs ht C.line C.width below free
      (C.full S F valid byList.1 byList.2) m).mpr (F.highway S valid)
  · exact (strip_along S C.s C.t hs ht C.line C.width below free
      (C.constant S F valid byPassage) m).mpr (F.highway S valid)

/-- No motion on the old side. The one new square is beyond the strip.
The equality for all lengths will follow from these finite conditions. -/
@[expose] def Cut.Fits (C : Cut) (S : Board) (z v : Square) : Prop :=
  (∀ p ∈ S, along C.s C.t p < C.line) ∧ C.line ≤ along C.s C.t z ∧
    v = (2 * C.s * C.width,2 * C.t * C.width)

theorem Cut.row_eq (C : Cut) (S : Board) (z v : Square) (fits : C.Fits S z v)
    (hs : C.s=1 ∨ C.s= -1) (ht : C.t=1 ∨ C.t= -1) (m : Nat) :
    copiesAlong (S ++ [target z v 1]) C.s C.t C.line C.width m =
      S ++ [target z v m] := by
  obtain ⟨old,far,rfl⟩:=fits
  have same : S.map (shiftAlong C.s C.t C.line (((m:Int)-1)*C.width)) = S := by
    refine List.map_congr_left (g:=id) ?_ |>.trans (List.map_id _)
    intro p hp
    have h:=old p hp
    simp [shiftAlong,show ¬C.line ≤ along C.s C.t p by omega]
  unfold copiesAlong
  rw [List.map_append,same,List.map_cons,List.map_nil]
  have next : C.line ≤ along C.s C.t (target z (2*C.s*C.width,2*C.t*C.width) 1) := by
    have nonneg : 0 ≤ (C.width : Int) := by omega
    unfold target plus along at *
    rcases hs with hs|hs <;> rcases ht with ht|ht <;> rw [hs,ht] at far ⊢ <;>
      simp only [Int.one_mul, Int.neg_mul, Int.mul_one, Int.mul_neg, show ((1:Nat):Int)=1 by rfl] at far ⊢ <;> omega
  simp only [shiftAlong,case_yes next]
  have one (a : Int) :
      2*a*C.width*1 + 2*a*(((m:Int)-1)*C.width) = 2*a*C.width*m := by
    rw [Int.mul_comm ((m:Int)-1),←Int.mul_assoc,Int.mul_sub]
    omega
  unfold target plus
  simp only [show ((1:Nat):Int)=1 by rfl]
  rw [Int.add_assoc,Int.add_assoc,one,one]

/-- The only universal ranges below are lists, finite boxes and finite clock windows.
Leaf rules that use equality of lists are restricted to zero remaining squares. -/
inductive Settled : Nat → Request → Prop where
  | last (S : Board) (F : Finish) (ok : F.Valid S) : Settled 0 (point S)
  | strip (S : Board) (F : Finish) (C : Cut) (ok : C.Valid S F) : Settled 0 (sheets S C)
  | translate (S : Board) (z v : Square) (F : Finish) (C : Cut)
      (fits : C.Fits S z v) (ok : C.Valid (S ++ [target z v 1]) F) : Settled 0 (row S z v)
  | later (k : Nat) (S : Board) (z v : Square) (b : Nat)
      (head : ∀ i, i < b → Settled k (point (S++[target z v i])))
      (tail : Settled k (row S (target z v b) v)) : Settled k (row S z v)
  | book {n : Nat} (k : Nat) (draw : (Fin n → Nat) → Board)
      (R : Family n) (As : List (Family n)) (B U : Fin n → Nat)
      (pos : ∀ a, 0 < U a)
      (steps : ∀ A ∈ R :: As, ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0)
      (firsts : ∀ A ∈ R :: As, ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a))
      (limits : ∀ A ∈ R :: As, ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a)
      (all : ∀ x, (∀ a, x a < B a + U a) → R.Has x → ∃ A ∈ As, A.Has x)
      (parts : ∀ A ∈ As, Settled k (page draw A)) : Settled k (page draw R)
  | fixed {n : Nat} (k : Nat) (draw : (Fin n → Nat) → Board)
      (A : Family n) (zero : ∀ i, A.by_ i=0)
      (one : Settled k (point (draw A.first))) : Settled k (page draw A)
  | grow (k : Nat) (S : Board) (F : Finish) (r : Nat) (ok : F.Valid S)
      (past : ∀ j, j < F.time+r → New S (run j (start S)).pos →
        Settled k (point (S++[(run j (start S)).pos])))
      (future : ∀ i, i < 104 → F.Fresh S r i →
        Settled k (row S (F.atStep S (r+i)) (drift F.heading))) :
      Settled (k+1) (point S)

theorem Settled.sound {K : Nat} {P : Request} (h : Settled K P) :
    ∀ S, P S → Safe K S := by
  induction h with
  | last S F ok =>
    intro V e
    change V = S at e
    rw [e]
    exact F.highway S ok
  | strip S F C ok =>
    rintro _ ⟨m,rfl⟩
    exact C.printed S F ok m
  | translate S z v F C fits ok =>
    rintro _ ⟨m,rfl⟩
    rw [← C.row_eq S z v fits ok.1 ok.2.1 m]
    exact C.printed _ F ok m
  | later k S z v b _ _ ih tail =>
    rintro _ ⟨m,rfl⟩
    by_cases small : m < b
    · exact ih m small _ rfl
    refine tail _ ⟨m-b,?_⟩
    have num : (m:Int)=b+((m-b:Nat):Int) := by omega
    have sites : target z v m = target (target z v b) v (m-b) := by
      unfold target plus
      simp only
      rw [num,Int.mul_add,Int.mul_add,Int.add_assoc,Int.add_assoc]
    rw [sites]
  | book k draw R As B U pos steps firsts limits all _ ih =>
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,ha,hA⟩:=box R As B U pos steps firsts limits all x hx
    exact ih A ha _ ⟨x,hA,rfl⟩
  | fixed k draw A zero _ ih =>
    rintro _ ⟨x,hx,rfl⟩
    have eq : x=A.first := by
      funext i
      obtain ⟨j,h⟩:=hx.1 i
      simpa [zero] using h
    exact ih _ (by rw [eq];rfl)
  | grow k S F r ok _ _ past future =>
    intro V e
    change V = S at e
    rw [e]
    refine ⟨F.highway S ok,fun z hz=>?_⟩
    rcases F.children S ok r z hz with ⟨j,hj,e⟩|⟨i,hi,fresh,member⟩
    · rw [←e] at hz ⊢
      exact past j hj hz _ rfl
    · exact future i hi fresh _ member

/-- The finite derivation starts with the empty grid. Invisible black squares
are eliminated by the tree lemma before any growth or strip rule is used. -/
theorem reduction_of_settled (K : Nat) (proof : Settled K (point []))
    (S : Board) (few : S.length ≤ K) : Highway (start S) := by
  refine tree_highway K ?_ S few
  intro p tr hp
  exact (reach tr K hp (proof.sound [] rfl)).way

end AntSurgery
