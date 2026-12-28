import Theorem
namespace Ant
open Dir
set_option maxHeartbeats 2000000

/- Even if left and right are interchanged globally, no two of these
   tails agree. The reason works for any covering walk on finite ink. -/

def flip : Dir → Dir
 | n => n
 | s => s
 | e => w
 | w => e
def reflect (p : Pt) : Pt := (-p.1,p.2)

theorem flip_turn (d : Dir) (b c : Bool) (ne : b ≠ c) :
    flip (turn d b) = turn (flip d) c := by
 cases d <;> cases b <;> cases c <;> first | rfl | exact False.elim (ne rfl)

theorem flip_go (p : Pt) (d : Dir) :
    reflect (go p d) = go (reflect p) (flip d) := by
 cases d <;> simp [reflect,go,flip,dx,dy] <;> omega

variable {B C : Board} {a b : Nat}

theorem mirror_motion (h : ∀ j, readAt B (a+j) ≠ readAt C (b+j)) :
 ∃ (r : Dir) (u v : Int), ∀ j,
    move r u v (reflect (run B (a+j)).p) = (run C (b+j)).p := by
 obtain ⟨r,u,v,hp,hd⟩ := align (reflect (run B a).p) (run C b).p (flip (run B a).d) (run C b).d
 refine ⟨r,u,v,fun j => ?_⟩
 suffices move r u v (reflect (run B (a+j)).p) = (run C (b+j)).p ∧
     spin r (flip (run B (a+j)).d) = (run C (b+j)).d from this.1
 induction j with
 | zero => exact ⟨hp,hd⟩
 | succ j ih =>
   let d := turn (run B (a+j)).d (readAt B (a+j))
   let f := turn (run C (b+j)).d (readAt C (b+j))
   have e : spin r (flip d) = f := by unfold d f; rw [flip_turn _ _ _ (h j),spinTurn,ih.2]
   change move r u v (reflect (go (run B (a+j)).p d)) = go (run C (b+j)).p f ∧
     spin r (flip d) = f
   rw [flip_go,moveGo,ih.1,e]
   exact ⟨rfl,rfl⟩

/-- Simultaneous first reads beyond both finite prefixes must both be white. -/
theorem no_mirror (cov : Covers B) (R : Nat)
    (wb : ∀ p, Outside p R → B p = false) (wc : ∀ p, Outside p R → C p = false)
    (a b : Nat) : ∃ j, readAt B (a+j) = readAt C (b+j) := by
 apply Classical.byContradiction
 intro hn
 have ne : ∀ j, readAt B (a+j) ≠ readAt C (b+j) := fun j h => hn ⟨j,h⟩
 obtain ⟨r,u,v,m⟩ := mirror_motion ne
 let p : Pt := ((a:Int)+b+R+u.natAbs+v.natAbs+1,0)
 let q := move r u v (reflect p)
 have farB : Outside p a ∧ Outside p R := by simp only [p,Outside]; omega
 have farC : Outside q b ∧ Outside q R := by
   cases r <;> simp only [p,q,Outside,move,reflect] <;> omega
 have iffAt (j : Nat) : (run C (b+j)).p = q ↔ (run B (a+j)).p = p := by
   rw [← m]
   unfold q
   rw [inject]
   simp [reflect,Prod.ext_iff]
 have clean (j : Nat) : (run B (a+j)).hits p = 0 ∧ (run C (b+j)).hits q = 0 := by
   induction j with
   | zero => exact ⟨untouched _ farB.1,untouched _ farC.1⟩
   | succ j ih =>
     have miss : (run B (a+j)).p ≠ p := by
       intro eq
       apply ne j
       simp only [readAt,State.read,eq,(iffAt j).mpr eq,ih.1,ih.2,ink,wb p farB.2,wc q farC.2]
     have miss' := mt (iffAt j).mp miss
     change ((run B (a+j)).hits p + if (run B (a+j)).p = p then 1 else 0) = 0 ∧
       ((run C (b+j)).hits q + if (run C (b+j)).p = q then 1 else 0) = 0
     rw [if_neg miss,if_neg miss',ih.1,ih.2]
     exact ⟨rfl,rfl⟩
 obtain ⟨t,ht⟩ := cov p
 have ht' : a ≤ t := by
   have h := bounds B t
   rw [ht] at h
   simp only [p,Outside] at h
   omega
 have hc := (clean (t-a+1)).1
 rw [← Nat.add_assoc,Nat.add_sub_of_le ht',run] at hc
 simp [step,ht] at hc
end Ant
