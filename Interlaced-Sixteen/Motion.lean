import Core
namespace Ant
open Dir
set_option maxHeartbeats 2000000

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

theorem inject (r : Dir) (u v : Int) (p q : Pt) :
 move r u v p = move r u v q ↔ p = q := by
 cases p; cases q; cases r <;> simp [move] <;> omega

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

def Outside (p : Pt) (t : Nat) :=
  p.1 > t ∨ p.1 < -(t:Int) ∨ p.2 > t ∨ p.2 < -(t:Int)

theorem bounds (B : Board) (t : Nat) : ¬Outside (run B t).p t := by
 induction t with
 | zero => simp [Outside,run]
 | succ t ih =>
    unfold Outside at *
    let d := (run B (t+1)).d
    change ¬ ((run B t).p.1 + dx d > _ ∨ (run B t).p.1 + dx d < _ ∨
             (run B t).p.2 + dy d > _ ∨ (run B t).p.2 + dy d < _)
    have e : -1 ≤ dx d ∧ dx d ≤ 1 ∧ -1 ≤ dy d ∧ dy d ≤ 1 := by cases d <;> decide
    omega

theorem untouched (B : Board) {p : Pt} {t} (hp : Outside p t) :
 (run B t).hits p = 0 := by
 induction t with
 | zero => rfl
 | succ t ih =>
   have ht : Outside p t := by unfold Outside at *; omega
   have ne : (run B t).p ≠ p := by intro he; exact bounds B t (he.symm ▸ ht)
   change (run B t).hits p + (if (run B t).p = p then 1 else 0) = 0
   rw [if_neg ne,ih ht]

theorem transfer {F G : Chart} (h : Valid B F) (g : Valid C G)
    {r : Dir} {u v : Int}
    (m : ∀ j, move r u v (run B (a+j)).p = (run C (b+j)).p)
    (p : Pt) (ha : Outside p a) (hb : Outside (move r u v p) b) :
    (G (move r u v p)).length = (F p).length := by
 have eq (j : Nat) : (run C (b+j)).hits (move r u v p) = (run B (a+j)).hits p := by
   induction j with
   | zero => exact (untouched C hb).trans (untouched B ha).symm
   | succ j ih =>
     change (run C (b+j)).hits (move r u v p) +
        (if (run C (b+j)).p = move r u v p then 1 else 0) =
        (run B (a+j)).hits p + (if (run B (a+j)).p = p then 1 else 0)
     simp only [ih,← m j, inject]
 obtain ⟨s,hs⟩ := h.eventually p
 obtain ⟨t,ht⟩ := g.eventually (move r u v p)
 exact (ht (b+(s+t)) (by omega)).symm.trans ((eq (s+t)).trans (hs (a+(s+t)) (by omega)))
end Ant
