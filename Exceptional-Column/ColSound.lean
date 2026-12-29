import ColLocal
namespace Earlier.Column
open Patch
open Earlier.Segment
set_option maxHeartbeats 4000000
variable {D : Plan} {A : Rows} {j : Int}
def clearEdge (D : Plan) (j : Int) :=
 valueH j (boundary D.S) + 12 ≤ front D.a (ending D j)

theorem white (pre : preCheck D.S) (hj : 3 ≤ j) (cl : clearEdge D j) {p : Pt}
    (ge : -12 ≤ front D.a (delta p (ending D j))) :
    color (field D j) (offset D j) p = false := by
 apply farWhite pre hj
 unfold clearEdge valueH at cl
 cases ha : D.a <;> simp only [front,ha,delta] at cl ge <;> dsimp only <;> omega

theorem every (good : check D A) (hj : 3 ≤ j)
   (cl : clearEdge D j) (p : Pt) :
   LocalOK D j (expand D.f A j) p := by
 have pre := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
 have g := (Bool.and_eq_true_iff.mp good).2
 rcases expand_spec (f:=D.f) (p:=p) (fn:=test D A) hj g with empty|⟨w,a,b,r,t,aj,ex,ey,full⟩
 · constructor
   · rw [empty]; exact True.intro
   · simp [empty]
   · simp [empty]
   · intro ge
     rw [white pre hj cl ge,empty]; simp [ink]
 · have atp : ((substL a b w.x).atP r,(substL a b w.y).atP r) = p := Prod.ext ex ey
   have loc := point r pre (by rw [aj];exact hj) t (by rw [atp,aj,full])
   rw [atp,aj] at loc
   exact loc

structure Final (D : Plan) (A : Rows) (j : Int) : Prop where
 clear : clearEdge D j
 backstep : ∃ e ∈ expand D.f A j (back (ending D j) D.heading),
             e.t+1 = valueH j D.T ∧ e.out=D.heading
 mask : ∀ p ∈ D.mask, ink false (expand D.f A j (goAdd (ending D j) p)).length

theorem final_ok (good : check D A) (hj : 3 ≤ j)
    : Final D A j := by
 let r : Args := ⟨j-3,0,by omega,by decide⟩
 have ar : (Patch.axis 3).atP r = j := by simp [L.atP,Patch.axis,r]; omega
 have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
 simp only [gate,Bool.and_eq_true] at g
 obtain ⟨⟨cl,last⟩,msk⟩ := g
 constructor
 · have u := L.above_ev _ r _ cl
   simp only [L.minus_ev,side_ev,L.times_ev,atH_ev,ar] at u
   unfold clearEdge ending
   omega
 · obtain ⟨es,v,eq⟩ := seek_ok r last
   simp only [List.any_eq_true,decide_eq_true_eq] at v
   obtain ⟨a,ha,et,ed⟩ := v
   have eval := congrArg (fun t : L => t.atP r) et
   simp only [L.shift_ev,atH_ev,ar] at eval
   simp only [L.shift_ev,atH_ev,ar,← Int.sub_eq_add_neg] at eq
   simp only [back,ending,eq]
   exact ⟨ev r a,List.mem_map_of_mem ha,eval,ed⟩
 · intro p hp
   obtain ⟨es,v,eq⟩ := seek_ok r (List.all_eq_true.mp msk p hp)
   simp only [L.shift_ev,atH_ev,ar] at eq
   simp only [goAdd,ending,eq,List.length_map]
   exact v

theorem sound (good : check D A) (ok : exitOK D.a D.heading D.drift D.mask)
   (hj : 3 ≤ j) :
   Density.Highway.HighwayFrom (Density.Highway.fromList (sites (height D.S j)))
     (offset D j + (valueH j D.T).toNat) := by
 have pre := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
 have fin := final_ok good hj
 have all := every good hj fin.clear
 have tr : Trace (field D j) (offset D j) (expand D.f A j) :=
   ⟨fun p => (all p).ch,fun p => (all p).pr⟩
 have endpt := finish tr fin.backstep (fun p => (all p).lo)
 dsimp only at endpt
 apply via_front endpt.2.1 ok
 intro p hp
 change ink (field D j (goAdd (run (field D j) _).p p)) ((run (field D j) _).hits (goAdd (run (field D j) _).p p)) = _
 rw [endpt.1,endpt.2.2]
 have dp : delta (goAdd (ending D j) p) (ending D j) = p := by
    apply Prod.ext <;> simp only [delta,goAdd] <;> omega
 have ge : -12 ≤ front D.a (delta (goAdd (ending D j) p) (ending D j)) := by rw [dp];exact hp
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq]
 constructor
 · intro g
   have u := (all _).dark ge g
   rwa [dp] at u
 · intro g
   rw [white pre hj fin.clear ge]
   exact fin.mask p g
end Earlier.Column
