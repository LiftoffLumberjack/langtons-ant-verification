import ColExit
/-!
Positive eventual turn periods on the column. Identical turn tails align
via a rigid motion. Four copies of that motion give a translation, so an
eventually periodic walk misses points of the plane. For a highway, its
nonzero diagonal shift rules out any rotation in the alignment. The
parity of horizontal displacement excludes the remaining half period.

Adapted to the column dynamics from Motion.lean and TurnPeriod.lean.
-/
namespace Earlier.Column
open Dir
set_option maxHeartbeats 5000000
/-- False is a right turn on white. True is a left turn on black. -/
def readAt (B : Board) (t : Nat) := (run B t).read B
def Same (B C : Board) (a b : Nat) := ∀ j, readAt B (a+j) = readAt C (b+j)

def spin : Dir → Dir → Dir
 | n,d => d
 | e,d => turn d false
 | s,d => turn (turn d false) false
 | w,d => turn d true

def move (r : Dir) (u v : Int) (p : Pt) : Pt :=
 match r with
 | n => (u+p.1,v+p.2)
 | e => (u+p.2,v-p.1)
 | s => (u-p.1,v-p.2)
 | w => (u-p.2,v+p.1)

theorem spinTurn (r d : Dir) (b : Bool) :
 spin r (turn d b) = turn (spin r d) b := by cases r <;> cases d <;> cases b <;> rfl

theorem moveGo (r : Dir) (u v : Int) (p : Pt) (d : Dir) :
 move r u v (go p d) = go (move r u v p) (spin r d) := by
 cases r <;> cases d <;> simp [move,go,spin,dx,dy,turn] <;> omega

theorem align (p q : Pt) (d f : Dir) :
 ∃ (r : Dir) (u v : Int), move r u v p = q ∧ spin r d = f := by
 have : ∃ r, spin r d = f := by
   cases d <;> cases f <;> first | exact ⟨n,rfl⟩ | exact ⟨e,rfl⟩ | exact ⟨s,rfl⟩ | exact ⟨w,rfl⟩
 obtain ⟨r,h⟩ := this
 refine ⟨r,q.1-(move r 0 0 p).1,q.2-(move r 0 0 p).2,?_,h⟩
 cases q; cases r <;> simp [move] <;> omega

variable {B C : Board} {a b : Nat}
theorem Same.motion (h : Same B C a b) :
 ∃ (r : Dir) (u v : Int), ∀ j, move r u v (run B (a+j)).p = (run C (b+j)).p := by
 obtain ⟨r,u,v,hp,hd⟩ := align (run B a).p (run C b).p (run B a).d (run C b).d
 refine ⟨r,u,v,fun j => ?_⟩
 suffices move r u v (run B (a+j)).p = (run C (b+j)).p ∧
     spin r (run B (a+j)).d = (run C (b+j)).d from this.1
 induction j with
 | zero => exact ⟨hp,hd⟩
 | succ j ih =>
   let d := turn (run B (a+j)).d (readAt B (a+j))
   let f := turn (run C (b+j)).d (readAt C (b+j))
   have e : spin r d = f := by unfold d f; rw [spinTurn,ih.2,h j]
   change move r u v (go (run B (a+j)).p d) = go (run C (b+j)).p f ∧ spin r d = f
   rw [moveGo,ih.1,e]
   exact ⟨rfl,rfl⟩

def turns (n : Int) (T P : Nat) : Prop :=
 ∀ t : Nat, T ≤ t → (run (board n) t).read (board n) = (run (board n) (t+P)).read (board n)

variable {n : Int} {T P : Nat}

theorem turns.multiple (g : turns n T P) (k : Nat) : turns n T (P*k) := by
 induction k with
 | zero => intro t _; simp
 | succ k ih =>
   intro t h
   rw [Nat.mul_succ,← Nat.add_assoc]
   exact (ih t h).trans (g _ (by omega))


theorem turns.same (g : turns n T P) : Same (board n) (board n) T (T+P) := by
 intro i
 unfold readAt
 rw [show T+P+i=T+i+P by omega]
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
    (r : Dir) (u v : Int) (p q : Pt)
    (e : move r u v p = q)
    (f : move r u v (p.1+d.1,p.2+d.2) = (q.1+d.1,q.2+d.2)) :
    r = Dir.n := by
 cases r <;> simp only [move,Prod.mk.injEq] at e f ⊢ <;>
   first | rfl | (obtain ⟨w,z⟩ := q; simp only [Prod.mk.injEq] at e f;omega)


theorem turns.divides (ex : Escapes n) (g : turns n T P) : 104 ∣ P := by
 obtain ⟨start,d,hx,hy,h⟩ := (highway_iff n).mp ex
 let a := T + start
 have periodic : turns n a P := fun t ht => g t (by unfold a at ht; omega)
 let pos := fun i => (run (board n) i).p
 have echo (i : Nat) (hi : a ≤ i) : pos (i+104) = ((pos i).1+d.1,(pos i).2+d.2) :=
   (h i (by unfold a at hi; omega)).1
 obtain ⟨r,u,v,m⟩ := periodic.same.motion
 have link (j : Nat) : move r u v (pos (a+j)) = pos (a+P+j) := m j
 have f := link 104
 rw [echo a (by omega),echo (a+P) (by omega)] at f
 have rot := drift_same hy r u v (pos a) (pos (a+P)) (link 0) f
 subst r
 let x := fun j => (pos (a+j)).1
 have dxP (j : Nat) : x (j+P) = x j + u := by
   have q := congrArg Prod.fst (link j)
   unfold x
   rw [show a+(j+P)=a+P+j by omega,←q,Int.add_comm]
   rfl
 have dx104 (j : Nat) : x (j+104) = x j + d.1 := by
   unfold x
   rw [←Nat.add_assoc,echo _ (by omega)]
 have A := many x u P dxP 104
 have B := many x d.1 104 dx104 P
 rw [Nat.mul_comm P 104] at A
 have drift : (104:Int)*u = (P:Int)*d.1 := by omega
 have div : P=4*(P/4) := by rcases hx with z|z <;> rw [z] at drift <;> omega
 have even : x P % 2 = x 0 % 2 := by
   rw [div]
   exact four _ _ _
 have step := dxP 0
 rw [Nat.zero_add] at step
 rcases hx with z|z <;> rw [z] at drift <;> omega


theorem periods {y : Int} (h : Escapes y) (P : Nat) :
    (∃ T, turns y T P) ↔ 104 ∣ P := by
 constructor
 · rintro ⟨T,g⟩
   exact g.divides h
 · rintro ⟨k,rfl⟩
   obtain ⟨T,d,_,_,hw⟩ := (highway_iff y).mp h
   have h104 : turns y T 104 := fun t ht => (hw t ht).2.2.symm
   exact ⟨T,h104.multiple k⟩

theorem least_period {y : Int} (h : Escapes y) :
    (∃ T, turns y T 104) ∧ ∀ T P, 0 < P → turns y T P → 104 ≤ P := by
 refine ⟨(periods h 104).mpr (by decide),fun T P hp q => ?_⟩
 exact Nat.le_of_dvd hp (q.divides h)

/-- Four successive copies of a turn period produce a translation. -/
theorem turns.translated (g : turns n T P) :
    ∃ d : Pt, ∀ t, T ≤ t →
       (run (board n) (t+4*P)).p = goAdd (run (board n) t).p d := by
 obtain ⟨r,u,v,m⟩ := g.same.motion
 let f := fun t => (run (board n) t).p
 have l (t : Nat) (ht : T ≤ t) : f (t+P) = move r u v (f t) := by
   obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
   rw [show T+j+P=T+P+j by omega]
   exact (m j).symm
 refine ⟨if r = Dir.n then (4*u,4*v) else (0,0),?_⟩
 intro t ht
 change f (t+4*P) = goAdd (f t) _
 rw [show t+4*P=t+P+P+P+P by omega,l _ (by omega),l _ (by omega),
     l _ (by omega),l _ ht]
 cases r <;> simp [move,goAdd,Prod.mk.injEq] <;> omega

private def normal (d p : Pt) : Int :=
 if d.1 = 0 then p.1 else d.1*p.2 - d.2*p.1

private theorem normal_add (d p : Pt) : normal d (goAdd p d) = normal d p := by
 unfold normal goAdd
 split
 next h => simp [h]
 next => simp only [Int.mul_add,Int.mul_comm d.2 d.1]; omega

private theorem normal_large (d : Pt) (W : Nat) : ∃ p : Pt, (W : Int) < normal d p := by
 by_cases hx : d.1 = 0
 · exact ⟨(W+1,0), by simp [normal,hx]; omega⟩
 by_cases hp : 0 < d.1
 · refine ⟨(0,W+1),?_⟩
   have big := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d.1 by omega)
     (show 0 ≤ (W:Int)+1 by omega)
   simp only [normal,if_neg hx,Int.mul_zero,Int.sub_zero,Int.one_mul] at big ⊢
   omega
 · refine ⟨(0,-((W:Int)+1)),?_⟩
   have big := Int.mul_le_mul_of_nonneg_right (show d.1 ≤ -1 by omega)
     (show 0 ≤ (W:Int)+1 by omega)
   simp only [normal,if_neg hx,Int.mul_zero,Int.sub_zero,Int.mul_neg,Int.neg_mul,
     Int.one_mul] at big ⊢
   omega

private theorem initial_max (f : Nat → Int) (N : Nat) :
    ∃ W : Nat, ∀ t, t < N → f t ≤ (W : Int) := by
 induction N with
 | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
 | succ n ih =>
   obtain ⟨W,hw⟩ := ih
   refine ⟨max W (f n).toNat,?_⟩
   intro t ht
   by_cases he : t = n
   · subst t; omega
   · have lt := hw t (by omega)
     omega

/-- No eventually periodic turn tape can cover the lattice. -/
theorem turns.not_cover (g : turns n T P) (hp : 0 < P) : ¬ Covers n := by
 obtain ⟨d,hd⟩ := g.translated
 let f := fun t => normal d (run (board n) t).p
 obtain ⟨W,hw⟩ := initial_max f (T+4*P)
 have bound (t : Nat) : f t ≤ W := by
   induction t using Nat.strongRecOn with
   | ind t ih =>
     by_cases he : t < T+4*P
     · exact hw t he
     · have z := hd (t-4*P) (by omega)
       rw [Nat.sub_add_cancel (by omega : 4*P ≤ t)] at z
       unfold f
       rw [z,normal_add]
       exact ih _ (by omega)
 intro hc
 obtain ⟨p,high⟩ := normal_large d W
 obtain ⟨t,hit⟩ := hc p
 have low := bound t
 unfold f at low
 rw [hit] at low
 omega

end Earlier.Column
