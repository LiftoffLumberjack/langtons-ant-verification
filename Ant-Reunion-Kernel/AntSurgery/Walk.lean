module

public import AntSurgery.Defs

/-!
# First facts about a walk

Small facts that the other files use: walks one after the other, the colour of a square between two
visits, and two walks that do not see where their grids differ.
-/

public section

namespace AntSurgery.Walk

/-- A case distinction whose condition holds. -/
theorem case_yes.{u} {c : Prop} {_ : Decidable c} (h : c) {α : Sort u} {x y : α} : (if c then x else y) = x := by
  simp [h]

/-- A case distinction whose condition does not hold. -/
theorem case_no.{u} {c : Prop} {_ : Decidable c} (h : ¬c) {α : Sort u} {x y : α} : (if c then x else y) = y := by
  simp [h]

theorem run_add (m n : Nat) (a : World) : run (m + n) a = run n (run m a) := by
  induction m generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (step a)

theorem run_succ (n : Nat) (a : World) : run (n + 1) a = step (run n a) := run_add n 1 a

theorem reads_add (m n : Nat) (a : World) : reads a (m + n) = reads (run m a) n := by
  unfold reads
  rw [run_add]

/-- The heading after a step, from the colour that was read. -/
@[expose] def turn (black : Bool) (d : Fin 4) : Fin 4 := if black then d + 3 else d + 1

theorem dir_succ (a : World) (n : Nat) : (run (n + 1) a).dir = turn (reads a n) (run n a).dir := by
  rw [run_succ]
  rfl

theorem pos_succ (a : World) (n : Nat) :
    (run (n + 1) a).pos = plus (run n a).pos (unit (run (n + 1) a).dir) := by
  rw [run_succ]
  rfl

theorem black_succ (a : World) (n : Nat) (z : Square) :
    (run (n + 1) a).black z = if z = (run n a).pos then !(run n a).black z else (run n a).black z := by
  rw [run_succ]
  rfl

/-- A square keeps its colour until the ant stands on it. -/
theorem black_stays (a : World) (z : Square) (n : Nat) (away : ∀ m, m < n → (run m a).pos ≠ z) :
    (run n a).black z = a.black z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [black_succ, case_no fun h => away n (Nat.lt_succ_self n) h.symm]
    exact ih fun m hm => away m (Nat.lt_succ_of_lt hm)

/-- On a square that was not visited before, the ant reads the colour of the start. -/
theorem read_new (a : World) (n : Nat) (away : ∀ m, m < n → (run m a).pos ≠ (run n a).pos) :
    reads a n = a.black (run n a).pos := black_stays a _ n away

/-- On a square that was visited before, the ant reads the other colour than at the last visit. -/
theorem read_again (a : World) (i n : Nat) (before : i < n) (same : (run i a).pos = (run n a).pos)
    (away : ∀ m, i < m → m < n → (run m a).pos ≠ (run n a).pos) :
    reads a n = !reads a i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = (i + 1) + k := ⟨n - (i + 1), by omega⟩
  have stays := black_stays (run (i + 1) a) (run (i + 1 + k) a).pos k (by
    intro m hm
    rw [← run_add]
    exact away (i + 1 + m) (by omega) (by omega))
  unfold reads
  rw [← run_add] at stays
  rw [stays, black_succ, case_yes same.symm, same]

/-- Two walks agree as long as the ant does not stand on a square where the grids differ. -/
theorem agree (a b : World) (Q : Square → Prop) (pos : a.pos = b.pos) (dir : a.dir = b.dir)
    (black : ∀ z, ¬Q z → a.black z = b.black z) (n : Nat) (away : ∀ m, m < n → ¬Q (run m a).pos) :
    (run n a).pos = (run n b).pos ∧ (run n a).dir = (run n b).dir ∧
      ∀ z, ¬Q z → (run n a).black z = (run n b).black z := by
  induction n with
  | zero => exact ⟨pos, dir, black⟩
  | succ n ih =>
    obtain ⟨p, d, c⟩ := ih fun m hm => away m (Nat.lt_succ_of_lt hm)
    have read : reads a n = reads b n := by
      unfold reads
      rw [c _ (away n (Nat.lt_succ_self n)), p]
    have dirs : (run (n + 1) a).dir = (run (n + 1) b).dir := by
      rw [dir_succ, dir_succ, read, d]
    refine ⟨by rw [pos_succ, pos_succ, dirs, p], dirs, ?_⟩
    intro z hz
    rw [black_succ, black_succ, p, c z hz]

end AntSurgery.Walk
