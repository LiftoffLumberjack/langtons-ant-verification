import Lookup
import OddRoute
import OddExit
namespace Earlier.OddPatch
open Earlier.Segment
open Patch (Visit Rows Block sub substL order_ok seek_ok expand ev)
open OddSetup (Branch xAt startBoard)
set_option maxHeartbeats 4000000

def ending (D : Route) (h : Int) : Pt := (valueH h D.X,valueH h D.Y)
def delta (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
def board (D : Route) (m : Nat) := startBoard (xAt D.branch m)
def offset (D : Route) (m : Nat) := OddSetup.time D.branch m

@[simp] theorem side_ev (b : Branch) (x y : L) (r : Args) :
    (side b x y).atP r = front b (x.atP r,y.atP r) := by
 cases b <;> simp [side,front]

theorem origin_ev {b : Branch} {u : L} {m : Nat} {r : Args}
    (hm : u.atP r = m) (k : Int) :
    (origin b u k).atP r = xAt b m+k := by
 rw [origin,L.shift_ev,L.times_ev,hm]
 simp only [xAt,L.atP,Thirteen.arg,Int.mul_zero]
 omega

variable {D : Route} {A : Rows} {m : Nat} {h x y u : L} {e : Visit}

def prevAt (D : Route) (m : Nat) (F : Chart) (p : Pt) (a : E) : Prop :=
 (a.t=0 ∧ p=(run (board D m) (offset D m)).p ∧ a.d=(run (board D m) (offset D m)).d) ∨
 (∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d)

theorem linked_ok (r : Args) (hm : u.atP r = m) (q : linked D A h x y u e) :
 prevAt D m (expand D.f A (h.atP r)) (x.atP r,y.atP r) (ev r e) := by
 simp only [linked,Bool.or_eq_true,decide_eq_true_eq] at q
 rcases q with ⟨t,d,rfl,rfl⟩|q
 · have s := OddSetup.firstContact D.branch m
   dsimp only at s
   left
   simp only [ev,t,d,L.const_ev,board,offset,s.2.2.1,s.2.2.2.1,origin_ev hm,OddSetup.site,true_and]
 · right
   obtain ⟨es,v,eq⟩ := seek_ok r q
   simp only [List.any_eq_true,decide_eq_true_eq] at v
   obtain ⟨a,ha,atime,ad⟩ := v
   simp only [L.shift_ev,← Int.sub_eq_add_neg] at eq
   simp only [ev,back,eq]
   exact ⟨ev r a,List.mem_map_of_mem ha,by change a.t.atP r + 1 = _; rw [← atime,L.shift_ev],ad⟩

theorem safe_ok (r : Args) (s : safe D h x y)
    (ge : -12 ≤ front D.branch (delta (x.atP r,y.atP r) (ending D (h.atP r)))) :
    delta (x.atP r,y.atP r) (ending D (h.atP r)) ∈ D.mask := by
 simp only [safe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
 rcases s with s|⟨⟨a,b⟩,c⟩
 · have hh := L.below_ev _ r _ s
   simp only [side_ev,L.minus_ev,applyH_ev] at hh
   unfold ending delta at ge
   simp only at ge
   omega
 · have ex := L.constant_ev _ r a
   have ey := L.constant_ev _ r b
   simp only [L.minus_ev,applyH_ev] at ex ey
   simp only [delta,ending,ex,ey]
   exact c

structure LocalOK (D : Route) (m : Nat) (j : Int) (F : Chart) (p : Pt) : Prop where
 ch : Chain (F p) 0 (color (board D m) (offset D m) p)
 pr : ∀ e ∈ F p, prevAt D m F p e
 lo : ∀ e ∈ F p, e.t < valueH j D.T
 dark : -12 ≤ front D.branch (delta p (ending D j)) →
   ink (color (board D m) (offset D m) p) (F p).length →
    delta p (ending D j) ∈ D.mask

theorem point (r : Args) {w : Block} {z : L}
    (hm : valueH (h.atP r) D.u = m) (q : test D A w h z)
    (eq : expand D.f A (h.atP r) ((substL h z w.x).atP r,(substL h z w.y).atP r) =
      (w.visits.map (sub h z)).map (ev r)) :
    LocalOK D m (h.atP r) (expand D.f A (h.atP r))
      ((substL h z w.x).atP r,(substL h z w.y).atP r) := by
 have hu : (applyH h D.u).atP r = m := by rw [applyH_ev,hm]
 simp only [test,Bool.and_eq_true,Bool.or_eq_true] at q
 obtain ⟨⟨⟨cc,ord⟩,prev⟩,bl⟩ := q
 have col := OddSetup.testColor_ok r m hu cc
 have pair := order_ok r ord
 rw [L.const_ev,applyH_ev] at pair
 constructor
 · rw [eq]
   unfold color board offset
   rw [col]
   exact pair.1
 · intro a ha
   rw [eq] at ha
   obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp ha
   exact linked_ok r hu (List.all_eq_true.mp prev a hmem)
 · rw [eq]
   exact pair.2
 · intro ge vl
   rcases bl with neg|s
   · unfold color board offset at vl
     rw [eq,List.length_map,col] at vl
     rw [vl] at neg; contradiction
   exact safe_ok r s ge
end Earlier.OddPatch
