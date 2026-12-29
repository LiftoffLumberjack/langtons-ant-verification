import ColSeek
import ColCheck
import ColColors
import ColExit
namespace Earlier.Column
open Patch
open Earlier.Segment
set_option maxHeartbeats 4000000
abbrev valueH (h : Int) (t : L) := lin h 0 t
@[simp] theorem atH_ev (r : Args) (h t : L) : (atH h t).atP r = valueH (h.atP r) t := by
 simp [atH,valueH]

def ending (D : Plan) (h : Int) : Pt := (valueH h D.X,valueH h D.Y)
def delta (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
abbrev field (D : Plan) (j : Int) := board (height D.S j)
abbrev offset (D : Plan) (j : Int) := clock D.S j

@[simp] theorem side_ev (a : Dir) (x y : L) (r : Args) :
    (side a x y).atP r = front a (x.atP r,y.atP r) := by
 cases a <;> simp [side,front]

variable {D : Plan} {A : Rows} {j : Int} {h x y : L} {e : Visit}
def prevAt (D : Plan) (j : Int) (F : Chart) (p : Pt) (a : E) : Prop :=
 (a.t=0 ∧ p=(run (field D j) (offset D j)).p ∧ a.d=(run (field D j) (offset D j)).d) ∨
 (∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d)

theorem linked_ok (r : Args) (pre : preCheck D.S) (hj : 3 ≤ h.atP r) (q : linked D A h x y e) :
 prevAt D (h.atP r) (expand D.f A (h.atP r)) (x.atP r,y.atP r) (ev r e) := by
 simp only [linked,Bool.or_eq_true,decide_eq_true_eq] at q
 rcases q with ⟨t,d,rfl,rfl⟩|q
 · have s := firstContact pre hj
   left
   simp only [ev,t,d,L.const_ev,field,offset,s.1,s.2,atH_ev,valueH,true_and]
 · right
   obtain ⟨es,v,eq⟩ := seek_ok r q
   simp only [List.any_eq_true,decide_eq_true_eq] at v
   obtain ⟨a,ha,atime,ad⟩ := v
   simp only [L.shift_ev,← Int.sub_eq_add_neg] at eq
   simp only [ev,back,eq]
   exact ⟨ev r a,List.mem_map_of_mem ha,by change a.t.atP r + 1 = _; rw [← atime,L.shift_ev],ad⟩

theorem safe_ok (r : Args) (s : safe D h x y)
    (ge : -12 ≤ front D.a (delta (x.atP r,y.atP r) (ending D (h.atP r)))) :
    delta (x.atP r,y.atP r) (ending D (h.atP r)) ∈ D.mask := by
 simp only [safe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
 rcases s with s|⟨⟨a,b⟩,c⟩
 · have hh := L.below_ev _ r _ s
   simp only [side_ev,L.minus_ev,atH_ev] at hh
   unfold ending delta at ge
   simp only at ge
   omega
 · have ex := L.constant_ev _ r a
   have ey := L.constant_ev _ r b
   simp only [L.minus_ev,atH_ev] at ex ey
   simp only [delta,ending,ex,ey]
   exact c

structure LocalOK (D : Plan) (j : Int) (F : Chart) (p : Pt) : Prop where
 ch : Chain (F p) 0 (color (field D j) (offset D j) p)
 pr : ∀ e ∈ F p, prevAt D j F p e
 lo : ∀ e ∈ F p, e.t < valueH j D.T
 dark : -12 ≤ front D.a (delta p (ending D j)) →
   ink (color (field D j) (offset D j) p) (F p).length →
    delta p (ending D j) ∈ D.mask

theorem point (r : Args) {w : Block} {z : L}
    (pre : preCheck D.S) (hj : 3 ≤ h.atP r) (q : test D A w h z)
    (eq : expand D.f A (h.atP r) ((substL h z w.x).atP r,(substL h z w.y).atP r) =
      (w.visits.map (sub h z)).map (ev r)) :
    LocalOK D (h.atP r) (expand D.f A (h.atP r))
      ((substL h z w.x).atP r,(substL h z w.y).atP r) := by
 simp only [test,Bool.and_eq_true,Bool.or_eq_true] at q
 obtain ⟨⟨⟨cc,ord⟩,prev⟩,bl⟩ := q
 have col := testColor_ok r pre hj cc
 have pair := order_ok r ord
 rw [L.const_ev,atH_ev] at pair
 constructor
 · rw [eq]
   unfold field offset
   rw [col]
   exact pair.1
 · intro a ha
   rw [eq] at ha
   obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp ha
   exact linked_ok r pre hj (List.all_eq_true.mp prev a hmem)
 · rw [eq]
   exact pair.2
 · intro ge vl
   rcases bl with neg|s
   · unfold field offset at vl
     rw [eq,List.length_map,col] at vl
     rw [vl] at neg; contradiction
   exact safe_ok r s ge
end Earlier.Column
