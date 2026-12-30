module

public import AntSurgery.Ending
public import AntSurgery.Sides
public import AntSurgery.CleanZone
public import AntSurgery.Period

/-!
This file is by the Codex agent.

# Where a finite calculation can stop

A witness includes the time, the phase and the heading of the reference trail.
It gives both the conclusion of the ending lemma and the displacement at every
later time. To close two crossing lists, it suffices to look at the sides of
the lines in one more period and the signs of the two displacements.
-/

public section
namespace AntSurgery

open Walk Trail

set_option autoImplicit false
set_option maxHeartbeats 0

/-- All indices are relative to the original start, even for a child of a node. -/
structure Finish where
  time : Nat
  phase : Nat
  heading : Fin 4

namespace Finish
variable (F : Finish) (S : List Square)

@[expose] def atStep (n : Nat) := (run (F.time + n) (start S)).pos

/-- The finite hypotheses of the highway criterion, with twice the axial value. -/
@[expose] def Valid : Prop :=
  (trail F.heading F.phase).2 = (run F.time (start S)).dir ∧
  (∀ i, i < 312 → reads (start S) (F.time + i) = colour (F.phase + i)) ∧
  (∀ z ∈ S, level F.heading z + 18 < level F.heading (F.atStep S 312)) ∧
  ∀ n, n < F.time →
    level F.heading (run n (start S)).pos + 18 < level F.heading (F.atStep S 312)

theorem forever (ok : F.Valid S) (i : Nat) :
    reads (start S) (F.time + i) = colour (F.phase + i) :=
  stays S F.time F.phase 312 F.heading (Nat.le_refl _) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 i

theorem highway (ok : F.Valid S) : Highway (start S) := by
  refine ⟨F.time + (104 - F.phase % 104), fun i => ?_⟩
  rw [Nat.add_assoc, F.forever S ok, empty_colours]
  unfold colour
  congr 1
  omega

theorem lap (ok : F.Valid S) (i : Nat) :
    F.atStep S (i + 104) = plus (F.atStep S i) (drift F.heading) := by
  have move := fun j => follow (start S) F.time F.phase j F.heading ok.1
    (fun u _ => F.forever S ok u) j (Nat.le_refl _)
  have p := move i
  have q := move (i + 104)
  rw [← Nat.add_assoc F.phase, trail_add] at q
  unfold atStep plus at *
  simp only at q
  refine Prod.ext ?_ ?_
  · simp only; omega
  · simp only; omega

/-- The square on the ray of phase `i` after `m` periods. -/
theorem ray (ok : F.Valid S) (i m : Nat) :
    F.atStep S (i + m * 104) =
      plus (F.atStep S i) ((drift F.heading).1 * m, (drift F.heading).2 * m) := by
  induction m with
  | zero => simp [plus]
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, F.lap S ok, ih]
    ext <;> simp [plus,Int.mul_add,Int.add_assoc]

/-- At step `time+r` or later the walk cannot cross the line.
The case of zero displacement along this axis is included. -/
@[expose] def Clear (r : Nat) (s t w : Int) : Prop :=
  let d := along s t (drift F.heading)
  (d ≤ 0 ∧ ∀ i, i < 104 → along s t (F.atStep S (r + i)) < w) ∨
  (0 ≤ d ∧ ∀ i, i < 104 → w ≤ along s t (F.atStep S (r + i)))

theorem side (ok : F.Valid S) {r : Nat} {s t w : Int} (far : F.Clear S r s t w)
    (n : Nat) (hn : F.time + r ≤ n) :
    along s t (run n (start S)).pos < w ↔ along s t (F.atStep S r) < w := by
  obtain ⟨j,rfl⟩ : ∃ j, n = F.time + r + j := ⟨n-(F.time + r),by omega⟩
  let i := j % 104
  let m := j / 104
  have hi : i < 104 := Nat.mod_lt j (by decide)
  have time : F.time + r + j = F.time + (r + i + m * 104) := by unfold i m; omega
  have line : along s t (run (F.time + r + j) (start S)).pos =
      along s t (F.atStep S (r + i)) + along s t (drift F.heading) * (m:Int) := by
    rw [time]
    change along s t (F.atStep S _) = _
    rw [F.ray S ok]
    unfold along plus
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc]
    omega
  rcases far with ⟨sign,all⟩ | ⟨sign,all⟩
  · have h := all i hi
    have g := all 0 (by decide)
    rw [Nat.add_zero] at g
    have z := Int.mul_nonpos_of_nonpos_of_nonneg sign (Int.natCast_nonneg m)
    omega
  · have h := all i hi
    have g := all 0 (by decide)
    rw [Nat.add_zero] at g
    have z := Int.mul_nonneg sign (Int.natCast_nonneg m)
    omega

theorem complete (ok : F.Valid S) {r : Nat} {s t w : Int} (far : F.Clear S r s t w)
    (n : Nat) (hn : F.time+r ≤ n) :
    crossingsAlong (start S) s t w n = crossingsAlong (start S) s t w (F.time+r) := by
  induction n with
  | zero => have z : F.time+r=0 := by omega
            rw [z]
  | succ n ih =>
    by_cases beginning : n+1=F.time+r
    · rw [beginning]
    have le : F.time+r ≤ n := by omega
    specialize ih le
    have none : ¬ CrossesAlong (start S) s t w n :=
      fun h => h ((F.side S ok far n le).trans (F.side S ok far (n+1) (by omega)).symm)
    unfold crossingsAlong at *
    rw [List.range_succ,List.filter_append]
    simp [none,ih]

end Finish

/-- A strip and the time until which we read its two boundaries. -/
structure Cut where
  s : Int
  t : Int
  line : Int
  width : Nat
  wait : Nat

namespace Cut

variable (C : Cut) (S : List Square) (F : Finish)

@[expose] def top := C.line + 4 * (C.width : Int)

@[expose] def Clear : Prop :=
  F.Clear S C.wait C.s C.t C.line ∧ F.Clear S C.wait C.s C.t C.top

@[expose] def Equal : Prop :=
  crossingsAlong (start S) C.s C.t C.line (F.time+C.wait) =
  crossingsAlong (start S) C.s C.t C.top (F.time+C.wait)

theorem full (ok : F.Valid S) (far : C.Clear S F) (same : C.Equal S F) :
    SameListAlong (start S) C.s C.t C.line C.top :=
  ⟨F.time+C.wait, fun n hn =>
    ⟨F.complete S ok far.1 n hn,F.complete S ok far.2 n hn,same⟩⟩


/-- It is enough to check the passage of length 209 centred on the visit. -/
@[expose] def Centred : Prop :=
  C.s = 1 ∧ C.t = 1 ∧
  ((along 1 1 (drift F.heading) ≤ 0 ∧
    ∀ i, i < 104 → val (F.atStep S (C.wait+i)) < C.line - 1) ∨
   (0 ≤ along 1 1 (drift F.heading) ∧
    ∀ i, i < 104 → C.top < val (F.atStep S (C.wait+i)))) ∧
  ∀ n, n < F.time+C.wait →
    C.line - 1 ≤ val (run n (start S)).pos → val (run n (start S)).pos ≤ C.top →
      104 ≤ n ∧ ∃ s : Int, (s = 1 ∨ s = -1) ∧
        Passage (start S) s (n-104) (n+105)

theorem constant (ok : F.Valid S) (good : C.Centred S F) :
    SameListAlong (start S) C.s C.t C.line C.top := by
  obtain ⟨es,et,ray,before⟩:=good
  rw [es,et,sameList_val]
  have protect (c : Int) (lo : C.line-1 ≤ c) (hi : c ≤ C.top+1) :
      F.Clear S C.wait 1 1 c := by
    rcases ray with ⟨sg,g⟩|⟨sg,g⟩
    · exact Or.inl ⟨sg,fun i hi=>by rw [along_val]; have:=g i hi; omega⟩
    · exact Or.inr ⟨sg,fun i hi=>by rw [along_val]; have:=g i hi; omega⟩
  have cleanValues : ∀ c, C.line-1 ≤ c → c ≤ C.top → Clean (start S) c := by
    intro c lo hi n eq
    by_cases hn : n < F.time+C.wait
    · obtain ⟨late,s,sg,h⟩:=before n hn (by omega) (by omega)
      exact ⟨s,sg,n-104,n+105,by omega,by omega,h⟩
    have away (w : Int) (l : C.line-1 ≤ w) (r : w ≤ C.top+1) :=
      F.side S ok (protect w l r) n (by omega)
    have room : C.line-1 ≤ C.top := by unfold top; omega
    have low := away (C.line-1) (by omega) (by omega)
    have high := away (C.top+1) (by omega) (by omega)
    rw [along_val,along_val] at low high
    rcases ray with ⟨_,g⟩|⟨_,g⟩ <;> have h:=g 0 (by decide) <;>
      rw [Nat.add_zero] at h <;> omega
  have room : C.line ≤ C.top := by unfold top; omega
  let T:=F.time+C.wait
  have done (w : Int) (l : C.line-1 ≤ w) (r : w ≤ C.top+1) (n : Nat) (hn : T ≤ n) :
      crossings (start S) w n = crossings (start S) w T := by
    rw [← crossings_val,← crossings_val]
    exact F.complete S ok (protect w l r) n hn
  have lower:=done C.line (by omega) (by omega)
  have upper:=done C.top (by omega) (by omega)
  let a:=crossings (start S) C.line T
  let b:=crossings (start S) C.top T
  obtain ⟨N,h⟩:=clean S C.line C.width cleanValues (a.length+b.length)
  have eq:=h (T+N) (by omega)
  change _ = (crossings (start S) C.top (T+N)).take _ at eq
  rw [lower _ (by omega),upper _ (by omega)] at eq
  change a.take _ = b.take _ at eq
  rw [List.take_of_length_le (by omega : a.length ≤ a.length+b.length),
      List.take_of_length_le (by omega : b.length ≤ a.length+b.length)] at eq
  exact ⟨T,fun n h=>⟨lower n h,upper n h,eq⟩⟩

end Cut
end AntSurgery
