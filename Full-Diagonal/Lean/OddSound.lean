import OddLocal
namespace Earlier.OddPatch
open Earlier.Segment
open Patch (Rows expand expand_spec substL seek_ok ev)
set_option maxHeartbeats 3000000
variable {D : Route} {A : Rows} {m : Nat} {j : Int}
def clearEdge (D : Route) (j : Int) (m : Nat) :=
 313+4*(m:Int) ≤ front D.branch (ending D j)

theorem white (cl : clearEdge D j m) {p : Pt}
    (ge : -12 ≤ front D.branch (delta p (ending D j))) :
    color (board D m) (offset D m) p = false := by
 apply OddSetup.blank_of_far
 unfold clearEdge at cl
 cases eq : D.branch <;> simp only [eq,front,delta] at cl ge <;> omega

theorem every (good : verifyRoute D A) (hj : 3 ≤ j)
   (hm : valueH j D.u = m) (cl : clearEdge D j m) (p : Pt) :
   LocalOK D m j (expand D.f A j) p := by
 have g := (Bool.and_eq_true_iff.mp good).2
 rcases expand_spec (f:=D.f) (p:=p) (fn:=test D A) hj g with empty|⟨w,a,b,r,t,aj,ex,ey,full⟩
 · constructor
   · rw [empty]; exact True.intro
   · simp [empty]
   · simp [empty]
   · intro ge
     rw [white cl ge,empty]; simp [ink]
 · have atp : ((substL a b w.x).atP r,(substL a b w.y).atP r) = p := Prod.ext ex ey
   have loc := point r (m:=m) (by rw [aj,hm]) t (by rw [atp,aj,full])
   rw [atp,aj] at loc
   exact loc

structure Final (D : Route) (A : Rows) (j : Int) (m : Nat) : Prop where
 clear : clearEdge D j m
 backstep : ∃ e ∈ expand D.f A j (back (ending D j) D.heading),
             e.t+1 = valueH j D.T ∧ e.out=D.heading
 mask : ∀ p ∈ D.mask, ink false (expand D.f A j (goAdd (ending D j) p)).length

theorem final_ok (good : verifyRoute D A) (hj : 3 ≤ j)
    (hm : valueH j D.u = m) : Final D A j m := by
 let r : Args := ⟨j-3,0,by omega,by decide⟩
 have ar : (Patch.axis 3).atP r = j := by simp [L.atP,Patch.axis,r]; omega
 have g := (Bool.and_eq_true_iff.mp good).1
 simp only [gate,Bool.and_eq_true] at g
 obtain ⟨⟨⟨_,cl⟩,last⟩,msk⟩ := g
 constructor
 · have u := L.above_ev _ r _ cl
   simp only [L.minus_ev,side_ev,L.times_ev,applyH_ev,ar,hm] at u
   unfold clearEdge ending
   omega
 · obtain ⟨es,v,eq⟩ := seek_ok r last
   simp only [List.any_eq_true,decide_eq_true_eq] at v
   obtain ⟨a,ha,et,ed⟩ := v
   have eval := congrArg (fun t : L => t.atP r) et
   simp only [L.shift_ev,applyH_ev,ar] at eval
   simp only [L.shift_ev,applyH_ev,ar,← Int.sub_eq_add_neg] at eq
   simp only [back,ending,eq]
   exact ⟨ev r a,List.mem_map_of_mem ha,eval,ed⟩
 · intro p hp
   obtain ⟨es,v,eq⟩ := seek_ok r (List.all_eq_true.mp msk p hp)
   simp only [L.shift_ev,applyH_ev,ar] at eq
   simp only [goAdd,ending,eq,List.length_map]
   exact v

theorem sound (good : verifyRoute D A) (ok : exitOK D.branch D.heading D.mask)
   (hj : 3 ≤ j) (hm : valueH j D.u = m) :
   Density.Highway.HighwayFrom (Density.Highway.fromList (OddSetup.added (OddSetup.xAt D.branch m) ++ base))
     (offset D m + (valueH j D.T).toNat) := by
 have fin := final_ok good hj hm
 have all := every good hj hm fin.clear
 have tr : Trace (board D m) (offset D m) (expand D.f A j) :=
   ⟨fun p => (all p).ch,fun p => (all p).pr⟩
 have endpt := finish tr fin.backstep (fun p => (all p).lo)
 dsimp only at endpt
 apply via_front endpt.2.1 ok
 intro p hp
 change ink (board D m (goAdd (run (board D m) _).p p)) ((run (board D m) _).hits (goAdd (run (board D m) _).p p)) = _
 rw [endpt.1,endpt.2.2]
 have dp : delta (goAdd (ending D j) p) (ending D j) = p := by
    apply Prod.ext <;> simp only [delta,goAdd] <;> omega
 have ge : -12 ≤ front D.branch (delta (goAdd (ending D j) p) (ending D j)) := by rw [dp];exact hp
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq]
 constructor
 · intro g
   have u := (all _).dark ge g
   rwa [dp] at u
 · intro g
   rw [white fin.clear ge]
   exact fin.mask p g
end Earlier.OddPatch
