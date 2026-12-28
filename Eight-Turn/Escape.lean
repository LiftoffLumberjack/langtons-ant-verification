import Highway
import Theorem

/- Use the forward-ray highway criterion from the density-one proof.
   First certify a fast finite prefix, then bridge the two ant definitions. -/
namespace Fast
open Density.Highway
set_option maxHeartbeats 2000000

structure Config where
 pos : Pt
 heading : Heading
 marks : Std.HashSet Pt

def state (s : Config) : State := ⟨s.pos,s.heading,s.marks.contains⟩
def next (s : Config) : Config :=
 let c := s.marks.contains s.pos
 let d := turn s.heading c
 ⟨shift s.pos (unitVec d),d,if c then s.marks.erase s.pos else s.marks.insert s.pos⟩

theorem next_eq (s : Config) : state (next s) = step (state s) := by
 simp only [state,next,step,State.read,State.mk.injEq,true_and]
 funext z
 by_cases e : z = s.pos
 · subst z
   cases h : s.marks.contains s.pos <;> simp [h,Std.HashSet.contains_insert,Std.HashSet.contains_erase]
 · have n : (s.pos == z) = false := by simp [Ne.symm e]
   cases h : s.marks.contains s.pos <;> simp [h,e,n,Std.HashSet.contains_insert,Std.HashSet.contains_erase]

def collect : List Pt → Std.HashSet Pt
 | [] => ∅
 | a :: l => (collect l).insert a

def init (l : List Pt) : Config := ⟨(0,0),.north,collect l⟩
theorem init_eq (l : List Pt) : state (init l) = fromList l := by
 simp only [state,init,fromList,start,State.mk.injEq,true_and]
 funext z
 apply Bool.eq_iff_iff.mpr
 simp only [decide_eq_true_eq,← Std.HashSet.mem_iff_contains]
 induction l with
 | nil => simp [collect]
 | cons a l ih => simp only [collect, Std.HashSet.mem_insert, beq_iff_eq, ih, List.mem_cons]; exact or_congr eq_comm Iff.rfl

def drive : Nat → Config → Config
 | 0, s => s
 | t+1, s => drive t (next s)

theorem drive_eq (t : Nat) (s : Config) : state (drive t s) = run (state s) t := by
 induction t generalizing s with
 | zero => rfl
 | succ t ih =>
   rw [drive,ih,next_eq]
   conv => rhs; rw [Nat.add_comm, run_add]
   rfl

def inBand (R : Nat) (p : Pt) : Bool := decide (-(R:Int) ≤ p.1 ∧ p.1 ≤ (R:Int))
def verifyAt (s : Config) (R : Nat) (d : Pt) :=
 inBand R s.pos && s.marks.toList.all (inBand R) && decide (Diagonal d) &&
 check (state s) 104 d R

theorem at_sound {s : Config} {R : Nat} {d : Pt} (h : verifyAt s R d) :
    Diagonal d ∧ Certificate (state s) 104 d := by
 simp only [verifyAt,inBand,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
 refine ⟨h.1.2,check_sound ⟨h.1.1.1,?_⟩ h.1.2 h.2⟩
 intro p hp
 exact h.1.1.2 p (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hp))

theorem escape {l : List Pt} {T R : Nat} {d : Pt}
    (h : verifyAt (drive T (init l)) R d) : HighwayFrom (fromList l) T := by
 obtain ⟨hd,cert⟩ := at_sound h
 rw [drive_eq,init_eq] at cert
 exact highway_of_certificate hd cert

def compass : Ant.Dir → Heading
 | .n => .north
 | .e => .east
 | .s => .south
 | .w => .west

def view (B : Board) (s : Ant.State) : State :=
 ⟨s.p,compass s.d,fun p => Ant.ink (B p) (s.hits p)⟩

theorem view_step (B : Board) (s : Ant.State) :
    view B (Ant.step B s) = step (view B s) := by
 have ht (d : Ant.Dir) (b : Bool) : compass (Ant.turn d b) = turn (compass d) b := by
   cases d <;> cases b <;> rfl
 have hg (p : Pt) (d : Ant.Dir) : Ant.go p d = shift p (unitVec (compass d)) := by
   cases d <;> rfl
 simp only [view,Ant.step,Ant.State.read,step,State.read,State.mk.injEq,hg,ht,true_and]
 funext p
 by_cases h : p = s.p
 · subst p; simp [Ant.ink]
 · simp [h,Ne.symm h]

theorem view_run (w : Int) (t : Nat) :
    view (Ant.seed w) (Ant.run (Ant.seed w) t) = run (fromList (Ant.marks w)) t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [Ant.run,view_step,ih,run]

theorem missed {w : Int} {T : Nat} (h : HighwayFrom (fromList (Ant.marks w)) T) :
    ¬Ant.Covers (Ant.seed w) := by
 intro cover
 apply h.not_cover
 intro p
 obtain ⟨t,ht⟩ := cover p
 exact ⟨t,by rw [← view_run]; exact ht⟩
end Fast
