import ColSetup
/-!
A forward-ray argument for an arbitrary outward facing half-plane.
The move-by-move identification uses the thirteen-site development's
visits and the highway development's explicit board directly.
-/
namespace Earlier.Column
open Density.Highway (HighwayFrom fromList ray radius shift Heading unitVec)
set_option maxHeartbeats 2000000

def front (a : Dir) (p : Pt) :=
 match a with
 | .n => p.2
 | .s => -p.2
 | .e => p.1
 | .w => -p.1

def goAdd (u v : Pt) : Pt := (u.1+v.1,u.2+v.2)

def compass : Dir → Heading
 | .n => .north
 | .e => .east
 | .s => .south
 | .w => .west

def template (dir : Dir) (mask : List Pt) : Density.Highway.State :=
 ⟨(0,0), compass dir, fun p => decide (p ∈ mask)⟩

def exitOK (a dir : Dir) (d : Pt) (mask : List Pt) : Bool :=
 let u := template dir mask
 decide (Density.Highway.Diagonal d ∧ front a d = 2) &&
 Density.Highway.check u 104 d (radius mask) &&
 (List.range 104).all fun i => decide (-12 ≤ front a (Density.Highway.run u i).pos)

def view (B : Board) (s : State) : Density.Highway.State :=
 ⟨s.p,compass s.d,fun p => ink (B p) (s.hits p)⟩

theorem view_step (B : Board) (s : State) :
    view B (step B s) = Density.Highway.step (view B s) := by
 have ht (d : Dir) (b : Bool) : compass (turn d b) = Density.Highway.turn (compass d) b := by
   cases d <;> cases b <;> rfl
 have hg (p : Pt) (d : Dir) : go p d = shift p (unitVec (compass d)) := by
   cases d <;> rfl
 simp only [view,step,State.read,Density.Highway.step,Density.Highway.State.read,
   Density.Highway.State.mk.injEq,hg,ht,true_and]
 funext p
 by_cases h : p = s.p
 · subst p; simp [ink]
 · simp [h,Ne.symm h]

theorem view_eq (y : Int) (t : Nat) :
    view (board y) (run (board y) t) = Density.Highway.run (fromList (sites y)) t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [run,view_step,ih,Density.Highway.run]

theorem front_mono {a : Dir} {d : Pt} (hd : front a d = 2) (p : Pt) (k : Nat) :
    front a p ≤ front a (ray p d k) := by
 have eq : front a (ray p d k) = front a p + k * front a d := by
   cases a <;> simp [front,ray,Int.mul_neg] <;> omega
 rw [eq,hd]; omega

theorem via_front {y : Int} {t : Nat} {a dir : Dir} {d : Pt} {mask : List Pt}
    (hd : (run (board y) t).d = dir) (ok : exitOK a dir d mask)
    (colors : ∀ p : Pt, -12 ≤ front a p →
       ink (board y (goAdd (run (board y) t).p p))
         ((run (board y) t).hits (goAdd (run (board y) t).p p)) = decide (p ∈ mask)) :
    HighwayFrom (fromList (sites y)) t := by
 simp only [exitOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
 obtain ⟨⟨⟨diag,fwd⟩,check⟩,band⟩ := ok
 have bnd : Density.Highway.Bounded (template dir mask) (radius mask) :=
   ⟨(Density.Highway.fromList_bounded mask).here,(Density.Highway.fromList_bounded mask).black⟩
 have cert := Density.Highway.check_sound bnd diag check
 apply Density.Highway.highway_of_certificate diag
 rw [← view_eq]
 apply cert.transport (a := (run (board y) t).p)
 constructor
 · simp [template,view,shift]
 · simp only [template,view,hd]
 · rintro _ ⟨i,hi,k,rfl⟩
   let p := ray (Density.Highway.run (template dir mask) i).pos d k
   have hp : -12 ≤ front a p := Int.le_trans (band i hi) (front_mono fwd _ k)
   have eq : shift p (run (board y) t).p = goAdd (run (board y) t).p p := by
     simp only [shift,goAdd,Int.add_comm]
   change ink (board y (shift p (run (board y) t).p))
       ((run (board y) t).hits (shift p (run (board y) t).p)) = decide (p ∈ mask)
   rw [eq]
   exact colors p hp

theorem missed {y : Int} (h : Escapes y) : ¬ Covers y := by
 obtain ⟨t,ht⟩ := h
 intro cover
 apply ht.not_cover
 intro p
 obtain ⟨u,hu⟩ := cover p
 refine ⟨u,?_⟩
 rw [← view_eq]
 exact hu

def highway (y : Int) : Prop :=
 ∃ (T : Nat) (d : Pt), (d.1 = 2 ∨ d.1 = -2) ∧ (d.2 = 2 ∨ d.2 = -2) ∧
 ∀ t : Nat, T ≤ t →
   let u := run (board y) t
   let v := run (board y) (t+104)
   v.p = (u.p.1+d.1,u.p.2+d.2) ∧ v.d = u.d ∧ v.read (board y) = u.read (board y)

theorem compass_eq (x y : Dir) : compass x = compass y ↔ x=y := by
 cases x <;> cases y <;> decide

theorem same_read (B : Board) (s : State) : (view B s).read = s.read B := rfl

theorem highway_iff (y : Int) : Escapes y ↔ highway y := by
 constructor
 · rintro ⟨T,d,hd,h⟩
   refine ⟨T,d,hd.1,hd.2,?_⟩
   intro t ht
   have g := h t ht
   rw [← view_eq,← view_eq] at g
   exact ⟨g.pos,(compass_eq _ _).mp g.heading,by simpa only [same_read] using g.color⟩
 · rintro ⟨T,d,hx,hy,h⟩
   refine ⟨T,d,⟨hx,hy⟩,?_⟩
   intro t ht
   obtain ⟨p,u,v⟩ := h t ht
   rw [← view_eq,← view_eq]
   exact ⟨p,(compass_eq _ _).mpr u,by simpa only [same_read] using v⟩

end Earlier.Column
