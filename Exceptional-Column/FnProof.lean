import FnRun
/- Correctness of the finite escape checker on the infinite plane.
   The board outside the simulated box is white throughout the simulated
   portion. The highway certificate then quantifies over all future time. -/
namespace ColumnScan
open Density.Highway
set_option maxHeartbeats 3000000

theorem ix_lt {p : Pt} (hp : inside p) : index p < cells := by
  simp only [inside,decide_eq_true_eq,rad] at hp
  simp only [index,cells,width,rad]
  omega

theorem ix_inj {p q : Pt} (hp : inside p) (hq : inside q) (h : index p = index q) : p = q := by
  simp only [inside,decide_eq_true_eq,rad] at hp hq
  simp only [index,width,rad] at h
  apply Prod.ext <;> omega

theorem inside_pos {x y : Nat} (h : (decide (x < width) && decide (y < width)) = true) :
    inside (pos x y) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,width] at h
  simp only [inside,pos,rad,decide_eq_true_eq]
  omega

theorem index_pos (x y : Nat) : index (pos x y) = x + width*y := by
  simp [index,pos]

theorem set_size (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v h).size = b.size := by
  cases b
  simp [ByteArray.size,ByteArray.set]

theorem read_set (b : ByteArray) (p : Pt) (hp : inside p) (v : UInt8)
    (h : index p < b.size) (z : Pt) :
    read (b.set (index p) v h) z = if z=p then v == 1 else read b z := by
  by_cases e : z = p
  · subst z
    simp only [read,hp,ite_true,set_size,h,dif_pos]
    cases b
    simp [ByteArray.get, ByteArray.set]
  · rw [if_neg e]
    by_cases hz : inside z
    · have ne : index p ≠ index z := fun ex => e (ix_inj hp hz ex).symm
      by_cases hu : index z < b.size
      · have hu' : index z < (b.set (index p) v h).size := by rwa [set_size]
        unfold read
        rw [if_pos hz,if_pos hz,dif_pos hu',dif_pos hu]
        cases b
        simp [ByteArray.get,ByteArray.set,Array.getElem_set,ne]
      · simp [read,hz,set_size,hu]
    · simp [read,hz]

theorem load_size (l : List Pt) : (load l).size = cells := by
  induction l with
  | nil => simp [load,zero,ByteArray.size]
  | cons z l ih =>
    unfold load paint
    split <;> simp [set_size,ih]

theorem read_load (l : List Pt) (h : l.all inside) (z : Pt) :
    read (load l) z = decide (z ∈ l) := by
  induction l with
  | nil =>
    by_cases hz : inside z
    · have hz' : index z < (load []).size := by rw [load_size];exact ix_lt hz
      unfold read
      rw [if_pos hz,dif_pos hz']
      simp [load,zero,ByteArray.get]
    · simp [read,hz]
  | cons p l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hx : index p < (load l).size := by rw [load_size];exact ix_lt h.1
    rw [load,paint,dif_pos hx,read_set _ _ h.1,ih h.2]
    by_cases e : z=p <;> simp [e]

theorem make_start (l : List Pt) (h : l.all inside) :
    state rad rad .north (load l) = fromList l := by
  have f : read (load l) = (fun z => decide (z ∈ l)) := funext (read_load l h)
  simp [state,pos,fromList,start,f]

theorem read_ix (b : ByteArray) (p : Pt) (hp : inside p) (i : Nat) (hi : index p = i)
    (h : i < b.size) : read b p = (b.get i h == 1) := by
  subst i
  simp [read,hp,h]

theorem flip_ix (b : ByteArray) (p : Pt) (hp : inside p) (i : Nat) (hi : index p = i)
    (h : i < b.size) :
    read (b.set i (if b.get i h == 1 then 0 else 1) h) =
      (fun z => if z = p then !(read b p) else read b z) := by
  subst i
  funext z
  rw [read_set _ _ hp,read_ix _ _ hp _ rfl h]
  cases (b.get (index p) h == 1) <;> simp

theorem loop_ok (t x y : Nat) (h : Heading) (b : ByteArray) (w : Frame)
    (he : loop t x y h b = some w) :
    w.view = run (state x y h b) t := by
  induction t generalizing x y h b with
  | zero =>
    simp only [loop,Option.some.injEq] at he
    subst w
    rfl
  | succ t ih =>
    rw [loop] at he
    split at he
    next hg =>
      have hp := inside_pos hg
      dsimp only at he
      split at he
      next hx =>
        let bit := b.get (x+width*y) hx == 1
        let buf := b.set (x+width*y) (if bit then 0 else 1) hx
        have e : step (state x y h b) =
            ⟨shift (pos x y) (unitVec (turn h bit)), turn h bit, read buf⟩ := by
          have raw := read_ix b _ hp _ (index_pos x y) hx
          have flip := flip_ix b _ hp _ (index_pos x y) hx
          change read b (pos x y) = bit at raw
          change read buf = _ at flip
          simp only [state,step,State.read,flip,raw]
        rw [Nat.add_comm,run_add]
        change w.view = run (step (state x y h b)) t
        rw [e]
        generalize hd : turn h bit = d
        change (match turn h bit with
          | .north => loop t x (y+1) (turn h bit) buf
          | .east => loop t (x+1) y (turn h bit) buf
          | .south => if y=0 then none else loop t x (y-1) (turn h bit) buf
          | .west => if x=0 then none else loop t (x-1) y (turn h bit) buf) = some w at he
        rw [hd] at he
        cases d with
        | north =>
          rw [ih x (y+1) .north buf he]
          have move : shift (pos x y) (unitVec .north) = pos x (y+1) := by
            simp only [shift,pos,unitVec,Prod.mk.injEq]
            constructor <;> omega
          rw [move]; rfl
        | east =>
          rw [ih (x+1) y .east buf he]
          have move : shift (pos x y) (unitVec .east) = pos (x+1) y := by
            simp only [shift,pos,unitVec,Prod.mk.injEq]
            constructor <;> omega
          rw [move]; rfl
        | south =>
          by_cases ny : y=0
          · simp [ny] at he
          simp only [if_neg ny] at he
          rw [ih x (y-1) .south buf he]
          have move : shift (pos x y) (unitVec .south) = pos x (y-1) := by
            simp only [shift,pos,unitVec,Prod.mk.injEq]
            constructor <;> omega
          rw [move]; rfl
        | west =>
          by_cases nx : x=0
          · simp [nx] at he
          simp only [if_neg nx] at he
          rw [ih (x-1) y .west buf he]
          have move : shift (pos x y) (unitVec .west) = pos (x-1) y := by
            simp only [shift,pos,unitVec,Prod.mk.injEq]
            constructor <;> omega
          rw [move]; rfl
      next => contradiction
    next => contradiction

theorem bounded (q : Frame) (hp : inside q.view.pos) :
    Bounded q.view rad := by
  constructor
  · simp only [inside,decide_eq_true_eq] at hp
    unfold InStrip
    omega
  · intro z hz
    change read q.b z = true at hz
    by_cases e : inside z
    · simp only [inside,decide_eq_true_eq] at e
      unfold InStrip
      omega
    · simp [read,e] at hz

theorem ok {l : List Pt} {T : Nat} {d : Pt} (h : accept l T d) :
    HighwayFrom (fromList l) T := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hd⟩,h⟩ := h
  split at h
  next => contradiction
  next q hq =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp,h⟩ := h
    split at h
    next => contradiction
    next w hw =>
      have a := loop_ok _ _ _ _ _ _ hq
      rw [make_start l hi] at a
      have b : w.view = run q.view 104 := loop_ok _ _ _ _ _ _ hw
      rw [b] at h
      apply highway_of_certificate hd
      rw [← a]
      apply check_sound (bounded q hp) hd
      simpa only [check,rayTest,show decide (0 < 104) = true from rfl,Bool.true_and] using h
end ColumnScan
