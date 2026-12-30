module
public import AntSurgery.Walk

/-!
# Keeping both halves of a finite walk
Proofs by Codex for the article. The results proved here are
stitch, the two ordered projection lemmas, stretch, and remove_strip. A step
crossing a seam is consumed in both records at once. All other steps are
internal to one region. After the last crossing this proof keeps the exact
colour read at every subsequent step.
-/

public section
namespace AntSurgery.CutProof
set_option autoImplicit false
set_option maxHeartbeats 0

structure Pose where
  pos : Square
  dir : Fin 4

end AntSurgery.CutProof

namespace AntSurgery
@[expose] def World.toPose (a : World) : CutProof.Pose := ⟨a.pos,a.dir⟩
end AntSurgery

namespace AntSurgery.CutProof
@[expose] def Pose.next (p : Pose) (colour : Bool) : Pose :=
  let d := if colour then p.dir+3 else p.dir+1
  ⟨plus p.pos (unit d),d⟩

@[expose] def joinState (p : Pose) (ink : Square → Bool) : World := ⟨p.pos,p.dir,ink⟩
@[simp] theorem join_pos (p : Pose) (ink : Square → Bool) : (joinState p ink).pos=p.pos := rfl
@[simp] theorem join_dir (p : Pose) (ink : Square → Bool) : (joinState p ink).dir=p.dir := rfl
@[simp] theorem join_black (p : Pose) (ink : Square → Bool) : (joinState p ink).black=ink := rfl
@[simp] theorem join_pose (p : Pose) (ink : Square → Bool) : (joinState p ink).toPose=p := rfl
@[simp] theorem pose_pos (s : World) : s.toPose.pos=s.pos := rfl
@[simp] theorem pose_dir (s : World) : s.toPose.dir=s.dir := rfl

open AntSurgery.Walk

abbrev Region := Square → Bool

structure Edge where
  src : Square
  dst : Pose

@[expose] def nextEdge (a : World) : Edge := ⟨a.pos,(step a).toPose⟩
@[expose] def crosses (c : Region) (e : Edge) : Bool := c e.src != c e.dst.pos
@[expose] def inside (c : Region) (e : Edge) := c e.src = true ∧ c e.dst.pos = true
@[expose] def outside (c : Region) (e : Edge) := c e.src = false ∧ c e.dst.pos = false

@[expose] def path : Nat → World → List Edge
  | 0,_ => []
  | i+1,a => nextEdge a :: path i (step a)

@[expose] def word (c : Region) (i : Nat) (a : World) :=
  (path i a).filter (crosses c)

@[expose] def paste (c : Region) (a b : World) : World :=
  joinState (if c a.pos then a.toPose else b.toPose)
    (fun z => if c z then a.black z else b.black z)

/-- A legal merging of edges. Only matching crossings consume two letters. -/
inductive Interleave (c : Region) : List Edge → List Edge → List Edge → Prop where
  | done : Interleave c [] [] []
  | lower {e a b z} : crosses c e = false → Interleave c a b z →
      Interleave c (e::a) b (if c e.src then e::z else z)
  | upper {e a b z} : crosses c e = false → Interleave c a b z →
      Interleave c a (e::b) (if c e.src then z else e::z)
  | both {e a b z} : crosses c e = true → Interleave c a b z →
      Interleave c (e::a) (e::b) (e::z)

theorem internal {c : Region} {e : Edge} (stay : crosses c e = false) :
    c e.src = c e.dst.pos := by simpa [crosses] using stay

theorem Interleave.front {c : Region} {a b z : List Edge}
    (j : Interleave c a b z) (read : Edge → Bool)
    (quiet : ∀ e, outside c e → read e = false) : z.filter read = a.filter read := by
  induction j with
  | done => rfl
  | @lower e a b z stay _ ih =>
    cases h : c e.src
    · simp [quiet _ ⟨h,(internal stay).symm.trans h⟩,ih]
    · simp [ih,List.filter_cons]
  | @upper e a b z stay _ ih =>
    cases h : c e.src
    · simp [quiet _ ⟨h,(internal stay).symm.trans h⟩,ih]
    · simp [ih]
  | both _ _ ih => simp only [List.filter_cons,ih]

theorem Interleave.rear {c : Region} {a b z : List Edge}
    (j : Interleave c a b z) (read : Edge → Bool)
    (quiet : ∀ e, inside c e → read e = false) : z.filter read = b.filter read := by
  induction j with
  | done => rfl
  | @lower e a b z stay _ ih =>
    cases h : c e.src
    · simp [ih]
    · simp [quiet _ ⟨h,(internal stay).symm.trans h⟩,ih]
  | @upper e a b z stay _ ih =>
    cases h : c e.src
    · simp [ih,List.filter_cons]
    · simp [quiet _ ⟨h,(internal stay).symm.trans h⟩,ih]
  | both _ _ ih => simp only [List.filter_cons,ih]

theorem Interleave.duration {c : Region} {a b z : List Edge}
    (j : Interleave c a b z) :
    z.length = (a.filter (fun e => c e.src)).length +
               (b.filter (fun e => !(c e.src))).length := by
  induction j with
  | done => rfl
  | @lower e a b z stay _ ih =>
    cases h : c e.src <;> simp [h,ih] <;> omega
  | @upper e a b z stay _ ih =>
    cases h : c e.src <;> simp [h,ih] <;> omega
  | @both e a b z cross _ ih =>
    cases h : c e.src <;> simp [h,ih] <;> omega

theorem length_path (m : Nat) (s : World) : (path m s).length=m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => rw [path,List.length_cons,ih]

private theorem mkEq {a b : World} (pose : a.toPose=b.toPose)
    (paint : ∀ p,a.black p=b.black p) : a=b := by
  cases a; cases b
  simp only [World.toPose,Pose.mk.injEq] at pose
  simp only [World.mk.injEq]; exact ⟨pose.1,pose.2,funext paint⟩

private theorem left_move {c : Region} {a b : World} (ha : c a.pos=true) :
    (step (paste c a b)).toPose=(step a).toPose ∧
    (∀ p,c p=true → (step (paste c a b)).black p=(step a).black p) ∧
    (∀ p,c p=false → (step (paste c a b)).black p=b.black p) := by
  have paint : (paste c a b).black a.pos=a.black a.pos := by simp [paste,ha]
  have equal : (paste c a b).toPose=a.toPose := by simp [paste,ha]
  have pos := congrArg Pose.pos equal
  refine ⟨?_,?_,?_⟩
  · change (paste c a b).toPose.next ((paste c a b).black (paste c a b).pos) = _
    rw [show (paste c a b).pos=a.pos from pos,paint,equal]
    rfl
  · intro p hp
    change (if p=(paste c a b).pos then !((paste c a b).black p) else (paste c a b).black p) = _
    rw [show (paste c a b).pos=a.pos from pos]
    simp [step,paste,hp]
  · intro p hp
    have ne : p≠a.pos := fun h => by rw [h,ha] at hp;contradiction
    simp [step,paste,ha,ne,hp]

private theorem right_move {c : Region} {a b : World} (hb : c a.pos=false)
    (hs : c b.pos=false) :
    (step (paste c a b)).toPose=(step b).toPose ∧
    (∀ p,c p=false → (step (paste c a b)).black p=(step b).black p) ∧
    (∀ p,c p=true → (step (paste c a b)).black p=a.black p) := by
  refine ⟨?_,?_,?_⟩
  · simp [step,paste,hb,hs,World.toPose]
  · intro p hp;simp [step,paste,hb,hs,hp]
  · intro p hp
    have ne : p≠b.pos := fun h => by rw [h,hs] at hp;contradiction
    simp [step,paste,hb,ne,hp]

private theorem advanceA {c : Region} {a b : World} (_side : c a.pos=c b.pos)
    (stay : crosses c (nextEdge a)=false) :
    if c a.pos then step (paste c a b) = paste c (step a) b ∧
      nextEdge (paste c a b)=nextEdge a else paste c a b=paste c (step a) b := by
  have same : c a.pos=c (step a).pos := internal stay
  cases h : c a.pos
  · have nxt : c (step a).pos=false := same.symm.trans h
    simp only [Bool.false_eq_true,ite_false]
    apply mkEq (by simp [paste,h,nxt])
    intro p
    have ne (yes : c p=true) : p≠a.pos := by rintro rfl;rw [h] at yes;contradiction
    by_cases inA : c p=true
    · simp [paste,inA,step,ne inA]
    · simp [paste,inA]
  · have nxt := same.symm.trans h
    obtain ⟨pose,yes,no⟩ := left_move (b:=b) h
    simp only [ite_true]
    constructor
    · apply mkEq
      · exact pose.trans (by simp [paste,nxt])
      intro p
      by_cases ok : c p=true
      · rw [yes p ok];simp [paste,ok]
      · rw [no p (by simpa using ok)];simp [paste,ok]
    · unfold nextEdge;exact congr (congrArg Edge.mk (show (paste c a b).pos=a.pos by simp [paste,h])) pose

private theorem advanceB {c : Region} {a b : World} (side : c a.pos=c b.pos)
    (stay : crosses c (nextEdge b)=false) :
    if c b.pos then paste c a b=paste c a (step b) else
      step (paste c a b) = paste c a (step b) ∧ nextEdge (paste c a b)=nextEdge b := by
  have same : c b.pos=c (step b).pos := internal stay
  cases h : c b.pos
  · have now := side.trans h
    obtain ⟨pose,yes,no⟩ := right_move (b:=b) now h
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · apply mkEq
      · exact pose.trans (by simp [paste,now])
      intro p
      by_cases ok : c p=true
      · rw [no p ok];simp [paste,ok]
      · rw [yes p (by simpa using ok)];simp [paste,ok]
    · unfold nextEdge;exact congr (congrArg Edge.mk (show (paste c a b).pos=b.pos by simp [paste,now])) pose
  · have now := side.trans h
    simp only [ite_true]
    apply mkEq (by simp [paste,now])
    intro p
    have ne (yes : c p=false) : p≠b.pos := fun eq => by rw [eq,h] at yes;contradiction
    cases hp : c p
    · simp [paste,hp,step,ne hp]
    · simp [paste,hp]

private theorem advanceBoth {c : Region} {a b : World}
    (same : nextEdge a=nextEdge b) :
    step (paste c a b) = paste c (step a) (step b) ∧
    nextEdge (paste c a b)=nextEdge a := by
  have src : a.pos=b.pos := congrArg Edge.src same
  have dst : (step a).toPose=(step b).toPose := congrArg Edge.dst same
  have next : (step a).pos=(step b).pos := congrArg Pose.pos dst
  cases h : c a.pos
  · have k : c b.pos=false := by rw [←src,h]
    obtain ⟨pose,yes,no⟩ := right_move (b:=b) h k
    constructor
    · apply mkEq
      · rw [pose];simp [paste,dst]
      intro p
      cases hp : c p
      · rw [yes p hp];simp [paste,hp]
      · rw [no p hp]
        have ne : p≠a.pos := fun eq=>by rw [eq,h] at hp;contradiction
        simp [paste,hp,step,ne]
    · unfold nextEdge; exact (congr (congrArg Edge.mk (show (paste c a b).pos=b.pos by simp [paste,h])) pose).trans same.symm
  · obtain ⟨pose,yes,no⟩ := left_move (b:=b) h
    constructor
    · apply mkEq
      · rw [pose];simp [paste,dst]
      intro p
      cases hp : c p
      · rw [no p hp]
        have ne : p≠b.pos := fun eq=>by rw [eq,←src,h] at hp;contradiction
        simp [paste,hp,step,ne]
      · rw [yes p hp];simp [paste,hp]
    · unfold nextEdge;exact congr (congrArg Edge.mk (show (paste c a b).pos=a.pos by simp [paste,h])) pose


structure Report (c : Region) (a b : World) (m n : Nat) (t : Nat) : Prop where
  finish : run t (paste c a b) = paste c (run m a) (run n b)
  edges : Interleave c (path m a) (path n b) (path t (paste c a b))
  side : c (run m a).pos=c (run n b).pos

@[expose] def Joined (c : Region) (a b : World) (m n : Nat) : Prop :=
  ∃ t, Report c a b m n t

private theorem sew_left {c : Region} {a b : World} {m n : Nat}
    (side : c a.pos=c b.pos) (off : crosses c (nextEdge a)=false)
    (tail : Joined c (step a) b m n) : Joined c a b (m+1) n := by
  obtain ⟨t,endState,record,finish⟩:=tail
  have act:=advanceA side off
  have inter:=Interleave.lower off record
  cases h : c a.pos
  · simp only [h,Bool.false_eq_true,ite_false] at act
    have e : c (nextEdge a).src=false:=h
    rw [e,ite_eq_right (by decide : ¬ false=true)] at inter
    refine ⟨t,?_,?_,finish⟩
    · rw [act];exact endState
    · rw [act];exact inter
  · simp only [h,ite_true] at act
    have e : c (nextEdge a).src=true:=h
    rw [e,ite_eq_left rfl] at inter
    refine ⟨t+1,?_,?_,finish⟩
    · rw [run,act.1];exact endState
    · rw [path,path,act.2,act.1];exact inter

private theorem sew_right {c : Region} {a b : World} {m n : Nat}
    (side : c a.pos=c b.pos) (off : crosses c (nextEdge b)=false)
    (tail : Joined c a (step b) m n) : Joined c a b m (n+1) := by
  obtain ⟨t,endState,record,finish⟩:=tail
  have act:=advanceB side off
  have inter:=Interleave.upper off record
  cases h : c b.pos
  · simp only [h,Bool.false_eq_true,ite_false] at act
    have e : c (nextEdge b).src=false:=h
    rw [e,ite_eq_right (by decide : ¬ false=true)] at inter
    refine ⟨t+1,?_,?_,finish⟩
    · rw [run,act.1];exact endState
    · rw [path,path,act.2,act.1];exact inter
  · simp only [h,ite_true] at act
    have e : c (nextEdge b).src=true:=h
    rw [e,ite_eq_left rfl] at inter
    refine ⟨t,?_,?_,finish⟩
    · rw [act];exact endState
    · rw [act];exact inter

private theorem sew_together {c : Region} {a b : World} {m n : Nat}
    (live : crosses c (nextEdge a)=true) (same : nextEdge a=nextEdge b)
    (tail : Joined c (step a) (step b) m n) : Joined c a b (m+1) (n+1) := by
  obtain ⟨t,endState,record,finish⟩:=tail
  have act:=advanceBoth (c:=c) same
  refine ⟨t+1,?_,?_,finish⟩
  · rw [run,act.1];exact endState
  · rw [path,path,path,act.2,act.1,←same]
    exact Interleave.both live record

private theorem word_keep {c : Region} {a : World} {m : Nat}
    (off : crosses c (nextEdge a)=false) :
    word c (m+1) a = word c m (step a) := by simp [word,path,off]

private theorem word_put {c : Region} {a : World} {m : Nat}
    (on : crosses c (nextEdge a)=true) :
    word c (m+1) a = nextEdge a :: word c m (step a) := by simp [word,path,on]

/-- Every internal move runs on just the part of the grid that owns the departing square.
When both next moves leave their halves, consume a common letter together. -/
theorem stitch {c : Region} {a b : World} {m n : Nat}
    (side : c a.pos=c b.pos) (same : word c m a = word c n b) :
    Joined c a b m n := by
  cases m with
  | zero =>
    cases n with
    | zero => exact ⟨0,rfl,.done,side⟩
    | succ n =>
      cases h : crosses c (nextEdge b)
      · rw [word_keep h] at same
        exact sew_right side h (stitch (side.trans (internal h)) same)
      · rw [word_put h] at same
        change [] = _::_ at same
        contradiction
  | succ m =>
    cases f : crosses c (nextEdge a)
    · rw [word_keep f] at same
      exact sew_left side f (stitch ((internal f).symm.trans side) same)
    · cases n with
      | zero =>
        rw [word_put f] at same
        change _::_ = [] at same
        contradiction
      | succ n =>
        cases g : crosses c (nextEdge b)
        · rw [word_keep g] at same
          exact sew_right side g (stitch (side.trans (internal g)) same)
        · rw [word_put f,word_put g,List.cons.injEq] at same
          have align : c (step a).pos=c (step b).pos :=
            congrArg (fun e => c e.dst.pos) same.1
          exact sew_together f same.1 (stitch align same.2)
termination_by m+n
decreasing_by all_goals omega

theorem same_edge {c : Region} {a b : World} {m n t : Nat}
    (h : Report c a b m n t) : word c t (paste c a b) = word c m a :=
  h.edges.front _ (fun e ⟨x,y⟩=>by simp [crosses,x,y])

theorem Report.lower {c d : Region} {a b : World} {m n t : Nat}
    (h : Report c a b m n t) (nested : ∀ p,c p=false → d p=false) :
    word d t (paste c a b) = word d m a :=
  h.edges.front _ (fun e ⟨x,y⟩=>by simp [crosses,nested _ x,nested _ y])

theorem Report.upper {c d : Region} {a b : World} {m n t : Nat}
    (h : Report c a b m n t) (nested : ∀ p,c p=true → d p=true) :
    word d t (paste c a b) = word d n b :=
  h.edges.rear _ (fun e ⟨x,y⟩=>by simp [crosses,nested _ x,nested _ y])





/-- The ant can continue on either retained half forever once it stops crossing. -/
theorem followA {c : Region} {a b : World}
    (insideAll : ∀ i,c (run i a).pos=true) (sideB : c b.pos=true) (i : Nat) :
    run i (paste c a b)=paste c (run i a) b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have active := insideAll i
    have later := insideAll (i+1)
    rw [run_succ] at later
    have stay : crosses c (nextEdge (run i a))=false := by
      change (c (run i a).pos != c (step (run i a)).pos)=false
      rw [active,later];rfl
    have j := advanceA (active.trans sideB.symm) stay
    rw [ite_eq_left active] at j
    rw [run_succ,ih,j.1,run_succ]

theorem followB {c : Region} {a b : World}
    (sideA : c a.pos=false) (outsideAll : ∀ i,c (run i b).pos=false) (i : Nat) :
    run i (paste c a b)=paste c a (run i b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have active := outsideAll i
    have later := outsideAll (i+1)
    rw [run_succ] at later
    have stay : crosses c (nextEdge (run i b))=false := by
      change (c (run i b).pos != c (step (run i b)).pos)=false
      rw [active,later];rfl
    have j := advanceB (sideA.trans active.symm) stay
    rw [ite_eq_right (by rw [active];decide)] at j
    rw [run_succ,ih,j.1,run_succ]

@[expose] def Park (c : Region) (a : World) (m : Nat) (side : Bool) :=
  ∀ i,c (run (m+i) a).pos=side

theorem Report.atA {c : Region} {a b : World} {m n t : Nat}
    (h : Report c a b m n t) (park : Park c a m true) (i : Nat) :
    (run (t+i) (paste c a b)).pos=(run (m+i) a).pos ∧
    reads (paste c a b) (t+i)=reads a (m+i) := by
  unfold reads
  have within : ∀ j,c (run j (run m a)).pos=true :=
    fun j=>by rw [← run_add]; exact park j
  have sideB : c (run n b).pos=true:=h.side.symm.trans (by simpa using park 0)
  rw [run_add,h.finish,followA within sideB,←run_add]
  simp [paste,park i]

theorem Report.atB {c : Region} {a b : World} {m n t : Nat}
    (h : Report c a b m n t) (park : Park c b n false) (i : Nat) :
    (run (t+i) (paste c a b)).pos=(run (n+i) b).pos ∧
    reads (paste c a b) (t+i)=reads b (n+i) := by
  unfold reads
  have away : ∀ j,c (run j (run n b)).pos=false :=
    fun j=>by rw [← run_add]; exact park j
  have sideA : c (run m a).pos=false:=h.side.trans (by simpa using park 0)
  rw [run_add,h.finish,followB sideA away,←run_add]
  simp [paste,sideA,park i]




@[expose] def opp (v : Square) : Square := (-v.1,-v.2)
@[expose] def moved (v : Square) (s : World) : World :=
  ⟨plus v s.pos,s.dir,fun p=>s.black (plus (opp v) p)⟩
@[expose] def arrow (v : Square) (e : Edge) : Edge :=
  ⟨plus v e.src,⟨plus v e.dst.pos,e.dst.dir⟩⟩
@[expose] def farCut (c : Region) (v : Square) : Region := fun p=>c (plus (opp v) p)

@[simp] theorem cancelA (v p : Square) : plus (opp v) (plus v p)=p := by
   apply Prod.ext <;> simp only [plus,opp] <;> omega
@[simp] theorem cancelB (v p : Square) : plus v (plus (opp v) p)=p := by
   apply Prod.ext <;> simp only [plus,opp] <;> omega
@[simp] theorem opposite (v : Square) : opp (opp v)=v := by simp [opp]
@[simp] theorem far_pos (c : Region) (v p : Square) : farCut c v (plus v p)=c p := by
  simp [farCut]

private theorem aligns (d : Fin 4) (v p : Square) :
    plus (plus v p) (unit d) = plus v (plus p (unit d)) := by
   apply Prod.ext <;> simp only [plus] <;> omega

private theorem state_equal {a b : World} (pose : a.toPose=b.toPose)
    (paint : a.black=b.black) : a=b := by
  cases a; cases b
  simp only [World.toPose,Pose.mk.injEq] at pose
  simp only [World.mk.injEq];exact ⟨pose.1,pose.2,paint⟩

private theorem next_frame (s : World) (v : Square) : step (moved v s) = moved v (step s) := by
  apply state_equal
  · simp [moved,step,World.toPose,aligns]
  · funext p
    have test : plus (opp v) p = s.pos ↔ p = plus v s.pos :=
      ⟨fun h=>by rw [← h,cancelB],fun h=>by rw [h,cancelA]⟩
    simp [moved,step,test] <;> first | rfl | split <;> rfl

theorem shifted_run (v : Square) (s : World) (i : Nat) :
    run i (moved v s) = moved v (run i s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [run,next_frame,ih];rfl

theorem shifted_step (v : Square) (s : World) :
    nextEdge (moved v s) = arrow v (nextEdge s) := by
  unfold nextEdge
  rw [next_frame]
  rfl

theorem pushed (c : Region) (v : Square) (s : World) (m : Nat) :
    word (farCut c v) m (moved v s) = (word c m s).map (arrow v) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    have ok : crosses (farCut c v) (arrow v (nextEdge s)) = crosses c (nextEdge s) := by
      simp only [crosses,arrow,far_pos]
    simp only [word,path,shifted_step,next_frame,List.filter_cons,ok]
    unfold word at ih
    rw [ih]
    split <;> rfl

theorem pulled (c : Region) (v : Square) (s : World) (m : Nat) :
    word c m (moved (opp v) s) = (word (farCut c v) m s).map (arrow (opp v)) := by
  have inv : farCut (farCut c v) (opp v)=c := by
    funext p; simp [farCut]
  simpa only [inv] using pushed (farCut c v) (opp v) s m

/-- Relative order of all other parallel contacts is preserved on
each exterior. The observable clock need not be the same. -/
@[expose] def Fixed (c : Region) (v : Square) (s : World) (m : Nat) :=
   word (farCut c v) m s = (word c m s).map (arrow v)

@[expose] def Expand (c : Region) (v : Square) (a : World) : Nat → World
  | 0 => a
  | n+1 => paste (farCut c v) a (moved v (Expand c v a n))

@[expose] def Stack (v : Square) : Nat → Square
  | 0 => (0,0)
  | n+1 => plus v (Stack v n)

@[expose] def Parallel (a b : World) (m n : Nat) (v : Square) : Prop :=
    ∀ i,(run (n+i) b).pos = plus v (run (m+i) a).pos ∧ reads b (n+i)=reads a (m+i)

/-- The suffix of the empty grid is known in a specified phase. -/
@[expose] def Repeats := ∀ i, reads (start []) (9977+104+i) = reads (start []) (9977+i)

theorem Parallel.push {a b : World} {m n : Nat} {v : Square}
    (tracks : Parallel a b m n v) (periodic : Repeats) (good : Highway a) : Highway b := by
   obtain ⟨p,road⟩:=good
   have looped (l i : Nat) :
       reads (start []) (9977+(104*l+i)) = reads (start []) (9977+i) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Nat.mul_succ, Nat.add_comm (104*l),Nat.add_assoc 104,←Nat.add_assoc 9977 104,
           periodic,ih]
   let h := p + 104*m - m
   have balance (i : Nat) : m+(h+i)=p+(104*m+i) := by unfold h;omega
   refine ⟨n+h,?_⟩
   intro i
   rw [Nat.add_assoc,(tracks (h+i)).2,balance,road,looped]

private theorem plus_zero (p : Square) : plus (0,0) p=p := by simp [plus]

theorem stretch {c : Region} {v : Square} {s : World} {m : Nat}
    (before : c s.pos=true)
    (nest : ∀ p,c p=true → farCut c v p=true)
    (same : Fixed c v s m)
    (_leave : Park c s m true ∨ Park (farCut c v) s m false) (j : Nat) :
    c (Expand c v s j).pos=true ∧ ∃ t,
    word c t (Expand c v s j) = word c m s ∧
    word (farCut c v) t (Expand c v s j) = word (farCut c v) m s ∧
    (Park c s m true → Parallel s (Expand c v s j) m t (0,0)) ∧
    (Park (farCut c v) s m false → Parallel s (Expand c v s j) m t (Stack v j)) := by
  induction j with
  | zero =>
    exact ⟨before,m,rfl,rfl,fun _ i=> ⟨(plus_zero _).symm,rfl⟩,fun _ i=> ⟨(plus_zero _).symm,rfl⟩⟩
  | succ j ih =>
    obtain ⟨left,t,first,_,_,back⟩:=ih
    have side : farCut c v s.pos=farCut c v (moved v (Expand c v s j)).pos := by
      change farCut c v s.pos=farCut c v (plus v (Expand c v s j).pos)
      rw [far_pos,nest _ before,left]
    have agree : word (farCut c v) m s =
        word (farCut c v) t (moved v (Expand c v s j)) := by rw [pushed,first,same]
    obtain ⟨u,T⟩:=stitch side agree
    have opened : ∀ p,farCut c v p=false → c p=false := by
      intro p hp
      cases h : c p
      · rfl
      · rw [nest p h] at hp;contradiction
    have oldTall (park : Park (farCut c v) s m false) (p : Square)
        (hp : farCut c v p=false) (j : Nat) : c (plus (Stack v j) p)=false := by
      have outside : c p=false := opened p hp
      have bound (z : Square) (h : c z=false) : c (plus v z)=false :=
        opened _ ((far_pos c v z).trans h)
      induction j with
      | zero => rw [Stack,plus_zero];exact outside
      | succ j ih =>
        rw [Stack,show plus (plus v (Stack v j)) p = plus v (plus (Stack v j) p)
          by apply Prod.ext <;> simp only [plus] <;> omega]
        exact bound _ ih
    rw [Expand]
    refine ⟨?_,u,T.lower opened,same_edge T,?_,?_⟩
    · simp [paste,nest _ before,before]
    · intro kept i
      have low : Park (farCut c v) s m true := fun i=>nest _ (kept i)
      rw [show (run (u+i) _).pos = (run (m+i) s).pos from (T.atA low i).1]
      exact ⟨(plus_zero _).symm,(T.atA low i).2⟩
    · intro kept i
      have high : Park (farCut c v) (moved v (Expand c v s j)) t false := by
        intro z
        have beyond : c (run (m+z) s).pos=false := opened _ (kept z)
        rw [shifted_run]
        change farCut c v (plus v _)=false
        rw [far_pos,(back kept z).1]
        exact oldTall kept _ (kept z) j
      have place : (run (u+i) (paste (farCut c v) s (moved v (Expand c v s j)))).pos = (run (t+i) (moved v (Expand c v s j))).pos :=
        (T.atB high i).1
      refine ⟨?_,?_⟩
      · rw [place,shifted_run]
        change plus v (run (t+i) (Expand c v s j)).pos = _
        rw [(back kept i).1,Stack]
        apply Prod.ext <;> simp only [plus] <;> omega
      · rw [(T.atB high i).2]
        have old := (back kept i).2
        unfold reads at old ⊢
        rw [shifted_run]
        simpa [moved] using old


@[expose] def Pull (c : Region) (v : Square) (s : World) :=
  paste c s (moved (opp v) s)

theorem Parallel.reverse {a b : World} {m n : Nat} {v : Square}
    (h : Parallel a b m n v) : Parallel b a n m (opp v) := by
   intro i
   exact ⟨by rw [(h i).1,cancelA],(h i).2.symm⟩

theorem Parallel.both {a b : World} {m n : Nat} {v : Square}
    (h : Parallel a b m n v) (periodic : Repeats) : Highway a ↔ Highway b :=
  ⟨h.push periodic,h.reverse.push periodic⟩

/-- The ant outside the excised strip. The result holds also when both
sides of the strip have been crossed many times in alternating order. -/
theorem remove_strip {c : Region} {v : Square} {s : World} {m n : Nat}
    (before : c s.pos=true)
    (nest : ∀ p,c p=true → farCut c v p=true)
    (events : word (farCut c v) n s=(word c m s).map (arrow v)) :
    ∃ t,Report c s (moved (opp v) s) m n t ∧
       (Park c s m true → Parallel s (Pull c v s) m t (0,0)) ∧
       (Park (farCut c v) s n false → Parallel s (Pull c v s) n t (opp v)) := by
  have side : c s.pos=c (moved (opp v) s).pos :=
     before.trans (nest _ before).symm
  have same : word c m s=word c n (moved (opp v) s) := by
     rw [pulled,events,List.map_map]
     have inv (e : Edge) : (arrow (opp v) ∘ arrow v) e=e := by
        cases e
        simp [arrow]
     rw [show arrow (opp v) ∘ arrow v=id from funext inv,List.map_id]
  obtain ⟨t,pack⟩ := stitch side same
  refine ⟨t,pack,?_,?_⟩
  · intro leave i
    have q:=pack.atA leave i
    simpa [Pull,plus] using q
  · intro leave i
    have away : Park c (moved (opp v) s) n false := by
       intro j
       rw [shifted_run]
       exact leave j
    have q:=pack.atB away i
    rw [show Pull c v s = paste c s (moved (opp v) s) from rfl]
    rw [q.1,q.2]
    unfold reads;rw [shifted_run];simp [moved]

end AntSurgery.CutProof
