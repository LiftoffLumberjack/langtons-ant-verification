import OddTiming
import Motion
/-!
Exact positive periods of the infinite turn tail. The key obstruction to
period 52 is that any four moves have even horizontal displacement.
-/
namespace Earlier.OddTiming
set_option maxHeartbeats 5000000
def turns (n : Int) (T P : Nat) : Prop :=
 ∀ t : Nat, T ≤ t → (run (Diagonal.atX n) t).read (Diagonal.atX n) = (run (Diagonal.atX n) (t+P)).read (Diagonal.atX n)

variable {n : Int} {T P : Nat}

theorem turns.multiple (g : turns n T P) (k : Nat) : turns n T (P*k) := by
 induction k with
 | zero => intro t _; simp
 | succ k ih =>
   intro t h
   rw [Nat.mul_succ,← Nat.add_assoc]
   exact (ih t h).trans (g _ (by omega))

theorem turns.onset {τ : Int} {d : Pt} (g : turns n T P) (hp : 0 < P) (q : Exact n τ d) :
    byTurns n T := by
 let k := τ.toNat
 have late := (q.2.2 k).2.mpr (by unfold k;omega)
 have le : k ≤ P*k := by simpa using Nat.mul_le_mul_right k hp
 intro t ht
 rw [g.multiple k t ht,g.multiple k (t+104) (by omega),
   show t+104+P*k=t+P*k+104 by omega]
 exact late _ (by omega)

theorem turns.same (g : turns n T P) : Ant.Same (Diagonal.atX n) (Diagonal.atX n) T (T+P) := by
 intro i
 unfold Ant.readAt
 rw [←run_eq,←run_eq,←read_eq,←read_eq, show T+P+i=T+i+P by omega]
 exact g _ (by omega)

private theorem two (B : Board) (t : Nat) :
  ((run B (t+2)).p.1 = (run B t).p.1+1) ∨
  ((run B (t+2)).p.1 = (run B t).p.1-1) := by
 let d := (run B (t+1)).d
 let b := (run B (t+1)).read B
 change (run B t).p.1 + dx d + dx (turn d b) = _ ∨
        (run B t).p.1 + dx d + dx (turn d b) = _
 generalize d = u
 generalize b = v
 cases u <;> cases v <;> simp [dx,turn] <;> omega

private theorem four (B : Board) (t k : Nat) :
  (run B (t+4*k)).p.1 % 2 = (run B t).p.1 % 2 := by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [show t+4*(k+1)=t+4*k+2+2 by omega]
   have a := two B (t+4*k)
   have b := two B (t+4*k+2)
   omega

private theorem many (x : Nat → Int) (a : Int) (s : Nat)
    (h : ∀ j, x (j+s) = x j + a) (k : Nat) :
    x (s*k) = x 0 + k*a := by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [Nat.mul_succ,h,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]
   omega

private theorem drift_same {d : Pt}
    (b : d.2=2 ∨ d.2= -2)
    (r : Ant.Dir) (u v : Int) (p q : Pt)
    (e : Ant.move r u v p = q)
    (f : Ant.move r u v (p.1+d.1,p.2+d.2) = (q.1+d.1,q.2+d.2)) :
    r = Ant.Dir.n := by
 cases r <;> simp only [Ant.move,Prod.mk.injEq] at e f ⊢ <;>
   first | rfl | (obtain ⟨w,z⟩ := q; simp only [Prod.mk.injEq] at e f;omega)

theorem turns.divides {τ : Int} {δ : Pt} (g : turns n T P) (hp : 0 < P) (q : Exact n τ δ) :
    104 ∣ P := by
 have hw := q.2.2 T
 obtain ⟨d,hd,h⟩ := hw.1.mpr (hw.2.mp (g.onset hp q))
 let pos := fun i => (run (Diagonal.atX n) i).p
 have echo (i : Nat) (hi : T ≤ i) : pos (i+104) = ((pos i).1+d.1,(pos i).2+d.2) := by
   have e := (h i hi).pos
   unfold initial at e
   rw [←OddPatch.view_eq,←OddPatch.view_eq,←run_eq,←run_eq] at e
   exact e
 obtain ⟨r,u,v,m⟩ := g.same.motion
 have link (j : Nat) : Ant.move r u v (pos (T+j)) = pos (T+P+j) := by
   have z := m j
   rw [←run_eq,←run_eq] at z
   exact z
 have f := link 104
 rw [echo T (by omega),echo (T+P) (by omega)] at f
 have rot := drift_same hd.2 r u v (pos T) (pos (T+P)) (link 0) f
 subst r
 let x := fun j => (pos (T+j)).1
 have dxP (j : Nat) : x (j+P) = x j + u := by
   have q := congrArg Prod.fst (link j)
   unfold x
   rw [show T+(j+P)=T+P+j by omega,←q,Int.add_comm]
   rfl
 have dx104 (j : Nat) : x (j+104) = x j + d.1 := by
   unfold x
   rw [←Nat.add_assoc,echo _ (by omega)]
 have A := many x u P dxP 104
 have B := many x d.1 104 dx104 P
 rw [Nat.mul_comm P 104] at A
 have drift : (104:Int)*u = (P:Int)*d.1 := by omega
 have div : P=4*(P/4) := by rcases hd.1 with z|z <;> rw [z] at drift <;> omega
 have even : x P % 2 = x 0 % 2 := by
   rw [div]
   exact four _ _ _
 have step := dxP 0
 rw [Nat.zero_add] at step
 rcases hd.1 with z|z <;> rw [z] at drift <;> omega

theorem periods {x t : Int} {d : Pt} (q : Exact x t d) (T P : Nat) (hp : 0 < P) :
    turns x T P ↔ t ≤ (T:Int) ∧ 104 ∣ P := by
 constructor
 · intro g
   exact ⟨((q.2.2 T).2.mp (g.onset hp q)), g.divides hp q⟩
 · rintro ⟨h,k,rfl⟩
   have b : turns x T 104 := (q.2.2 T).2.mpr h
   exact b.multiple k
end Earlier.OddTiming
#check Earlier.OddTiming.periods
#print axioms Earlier.OddTiming.periods
