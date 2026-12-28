import Motion
import Sound

namespace Ant
open Dir
set_option maxHeartbeats 3500000

/-- The two extremal columns in the north can be recognized, even
    if the origin and the incoming direction have been forgotten. -/
def Band (r : Dir) (u v x z : Int) : Prop :=
 match r with
 | n => -3 ≤ u+x ∧ u+x ≤ z-21
 | e => -8 ≤ v-x ∧ v-x ≤ 8
 | s => -8 ≤ u-x ∧ u-x ≤ 8
 | w => -8 ≤ v+x ∧ v+x ≤ 8

theorem constraint {B C : Board} {F G : Chart} {z z' : Int}
    (hz : 38 ≤ z) (hz' : 38 ≤ z') (h : Valid B F) (g : Valid C G)
    (f : ∀ p : Pt, Rays p.1 p.2 z (F p).length)
    (k : ∀ p : Pt, Rays p.1 p.2 z' (G p).length)
    {a b : Nat} {r : Dir} {u v : Int}
    (m : ∀ j, move r u v (run B (a+j)).p = (run C (b+j)).p)
    (x : Int) (e : x = -3 ∨ x = z-21) :
    Band r u v x z' := by
 let residue : Int := if x = -3 then 3 else (z+3)%4
 have hr : 0 ≤ residue := by unfold residue; split <;> omega
 let y : Int := 4*(a+b+z+z'+(u.natAbs:Int)+(v.natAbs:Int)+100)+residue
 have span : -3 ≤ x ∧ x ≤ z-21 := by omega
 have high : y > (a:Int) + b + z + z' + (u.natAbs:Int) + (v.natAbs:Int) + 200 := by
    unfold y; omega
 have fy : Far x y z := by unfold Far; omega
 have phase : (x = -3 ∧ y%4 = 3) ∨ (x = z-21 ∧ y%4 = (z+3)%4) := by
    unfold y residue; split <;> omega
 have va := (f (x,y)).2.1 fy phase
 have ha : Outside (x,y) a := Or.inr (Or.inr (Or.inl (show y > a by omega)))
 have hb : Outside (move r u v (x,y)) b := by
    cases r <;> simp only [move,Outside] <;> omega
 have vb := (transfer h g m _ ha hb).trans va
 have w := k (move r u v (x,y))
 cases r with
 | n => exact w.1 (by simp only [move,Far]; omega) vb
 | e => exact w.2.2.1 (by simp only [move,Far]; omega) vb
 | s => exact w.2.2.2.1 (by simp only [move,Far]; omega) vb
 | w => exact w.2.2.2.2 (by simp only [move,Far]; omega) vb

theorem monotone_width {B C : Board} {F G : Chart} {z z' : Int}
    (hz : 38 ≤ z) (hz' : 38 ≤ z') (h : Valid B F) (g : Valid C G)
    (f : ∀ p : Pt, Rays p.1 p.2 z (F p).length)
    (k : ∀ p : Pt, Rays p.1 p.2 z' (G p).length)
    {a b : Nat} (e : Same B C a b) : z ≤ z' := by
 obtain ⟨r,u,v,m⟩ := e.motion
 have lo := constraint hz hz' h g f k m (-3) (Or.inl rfl)
 have hi := constraint hz hz' h g f k m (z-21) (Or.inr rfl)
 cases r <;> simp only [Band] at lo hi <;> omega

theorem identify {B C : Board} {F G : Chart} {z z' : Int}
    (hz : 38 ≤ z) (hz' : 38 ≤ z') (h : Valid B F) (g : Valid C G)
    (f : ∀ p : Pt, Rays p.1 p.2 z (F p).length)
    (k : ∀ p : Pt, Rays p.1 p.2 z' (G p).length)
    {a b : Nat} (e : Same B C a b) : z = z' :=
 Int.le_antisymm (monotone_width hz hz' h g f k e)
   (monotone_width hz' hz g h k f (a:=b) (b:=a) fun j => (e j).symm)

end Ant
