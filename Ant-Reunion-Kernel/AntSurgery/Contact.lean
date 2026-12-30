module

public import AntSurgery.Sides
public import AntSurgery.Tree
import AntSurgery.Walk
import AntSurgery.Records
import AntSurgery.Period

/-!
# No contact

Lemma `contact` of the section "Three ways to use the lemma". A strip is taken out of a start, or repeated,
and the walk makes on one side of it the same steps as before. Then this remains true with one more black
square on that side, if the ant stays there from the first visit of this square on. Nothing is asked
about the steps on the other side, and nothing about the lists of the two lines.

The last part shows that equal finite lists give this property for both sides and all numbers of copies, and for each
side together with the copy of the strip next to it.
It uses the order of the steps on each side from the file `CutProof` by the Codex agent.
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-- The steps of the walk that begin in a part of the grid, among the first `n` steps: the square that is
left and the square that is reached. -/
@[expose] def stepsIn (part : Square → Bool) (a : World) (n : Nat) : List (Square × Square) :=
  ((List.range n).filter fun i => part (run i a).pos).map fun i => ((run i a).pos, (run (i + 1) a).pos)

/-- The steps of the walk of `a` in one part and those of the walk of `b` in another part are the same
sequence, moved by `v`: every beginning of one sequence is a beginning of the other. -/
@[expose] def SameSteps (a : World) (part : Square → Bool) (b : World) (part' : Square → Bool)
    (v : Square) : Prop :=
  (∀ n, ∃ m, stepsIn part' b m = (stepsIn part a n).map fun e => (plus v e.1, plus v e.2)) ∧
    ∀ m, ∃ n, stepsIn part' b m = (stepsIn part a n).map fun e => (plus v e.1, plus v e.2)

/-- `m` copies of the strip instead of one are *good above* for the start `P`: the new walk makes above the
strip the same steps in the same order, moved like the squares there. -/
@[expose] def GoodAbove (P : List Square) (s t w : Int) (k m : Nat) : Prop :=
  SameSteps (start P) (fun z => decide (w + 4 * k ≤ along s t z))
    (start (copiesAlong P s t w k m)) (fun z => decide (w + 4 * ((m : Int) * k) ≤ along s t z))
    (2 * s * (((m : Int) - 1) * k), 2 * t * (((m : Int) - 1) * k))

/-- The same for the side below the strip, which does not move. -/
@[expose] def GoodBelow (P : List Square) (s t w : Int) (k m : Nat) : Prop :=
  SameSteps (start P) (fun z => decide (along s t z < w))
    (start (copiesAlong P s t w k m)) (fun z => decide (along s t z < w)) (0, 0)

end

/-! ## The steps in a part of the grid -/

/-- A step, moved by `v`. -/
abbrev movedStep (v : Square) (e : Square × Square) : Square × Square := (plus v e.1, plus v e.2)

theorem plus_cancel {v y z : Square} : plus v y = plus v z ↔ y = z := by
  unfold plus
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only
  omega

theorem plus_assoc (u v z : Square) : plus (plus u v) z = plus u (plus v z) := by
  unfold plus
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem steps_succ (part : Square → Bool) (a : World) (n : Nat) :
    stepsIn part a (n + 1) = stepsIn part a n ++
      if part (run n a).pos then [((run n a).pos, (run (n + 1) a).pos)] else [] := by
  unfold stepsIn
  rw [List.range_succ, List.filter_append, List.map_append]
  cases h : part (run n a).pos <;> simp [h]

theorem steps_add (part : Square → Bool) (a : World) (m n : Nat) :
    stepsIn part a (m + n) = stepsIn part a m ++ stepsIn part (run m a) n := by
  induction n with
  | zero => simp [stepsIn]
  | succ n ih => rw [← Nat.add_assoc, steps_succ, ih, steps_succ, List.append_assoc, run_add, Nat.add_assoc, run_add]

theorem steps_mem {part : Square → Bool} {a : World} {n i : Nat} (hi : i < n) (h : part (run i a).pos = true) :
    ((run i a).pos, (run (i + 1) a).pos) ∈ stepsIn part a n :=
  List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, h⟩, rfl⟩

theorem mem_steps {part : Square → Bool} {a : World} {n : Nat} {e : Square × Square}
    (h : e ∈ stepsIn part a n) : ∃ i, i < n ∧ (run i a).pos = e.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp (List.mem_filter.mp hi).1, rfl⟩

/-- Every beginning of the sequence is the sequence at an earlier time. -/
theorem steps_cut (part : Square → Bool) (a : World) (n : Nat) (L R : List (Square × Square))
    (h : stepsIn part a n = L ++ R) : ∃ m, m ≤ n ∧ stepsIn part a m = L := by
  induction n generalizing R with
  | zero =>
    have : L ++ R = [] := h.symm
    exact ⟨0, Nat.le_refl 0, (List.append_eq_nil_iff.mp this).1.symm⟩
  | succ n ih =>
    rcases List.eq_nil_or_concat R with e | ⟨R', x, e⟩
    · subst e
      exact ⟨n + 1, Nat.le_refl _, by rw [h, List.append_nil]⟩
    · subst e
      rw [steps_succ] at h
      cases here : part (run n a).pos with
      | false =>
        rw [here, case_no Bool.false_ne_true, List.append_nil] at h
        obtain ⟨m, hm, e⟩ := ih _ h
        exact ⟨m, Nat.le_succ_of_le hm, e⟩
      | true =>
        rw [here, case_yes rfl, List.concat_eq_append, ← List.append_assoc] at h
        obtain ⟨m, hm, e⟩ := ih R' (List.append_inj_left' h rfl)
        exact ⟨m, Nat.le_succ_of_le hm, e⟩

/-- The time of the last step in the list. -/
theorem steps_last (part : Square → Bool) (a : World) (n : Nat) (L : List (Square × Square))
    (e : Square × Square) (h : stepsIn part a n = L ++ [e]) :
    ∃ m, m < n ∧ stepsIn part a m = L ∧ (run m a).pos = e.1 ∧ (run (m + 1) a).pos = e.2 := by
  induction n with
  | zero => exact absurd h.symm (by simp [stepsIn])
  | succ n ih =>
    rw [steps_succ] at h
    cases here : part (run n a).pos with
    | false =>
      rw [here, case_no Bool.false_ne_true, List.append_nil] at h
      obtain ⟨m, hm, rest⟩ := ih h
      exact ⟨m, Nat.lt_succ_of_lt hm, rest⟩
    | true =>
      rw [here, case_yes rfl] at h
      have same := List.append_inj' h rfl
      have e2 := (List.cons.inj same.2).1
      exact ⟨n, Nat.lt_succ_self n, same.1, congrArg Prod.fst e2, congrArg Prod.snd e2⟩

theorem steps_none {part : Square → Bool} {a : World} (h : ∀ i, part (run i a).pos = false) (n : Nat) :
    stepsIn part a n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps_succ, ih, h n]; rfl

/-- Two walks whose squares differ by `v` have the same steps in parts that differ by `v`. -/
theorem steps_moved {part part' : Square → Bool} {a b : World} {v : Square}
    (parts : ∀ z, part' (plus v z) = part z) (walk : ∀ i, (run i b).pos = plus v (run i a).pos) (n : Nat) :
    stepsIn part' b n = (stepsIn part a n).map (movedStep v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ, steps_succ, ih, List.map_append, walk n, walk (n + 1), parts]
    cases part (run n a).pos <;> rfl

/-- It is enough to compare the steps up to two times, and the steps after them. -/
theorem same_steps {part part' : Square → Bool} {a b : World} {v : Square} (n m : Nat)
    (now : stepsIn part' b m = (stepsIn part a n).map (movedStep v))
    (later : ∀ i, stepsIn part' (run m b) i = (stepsIn part (run n a) i).map (movedStep v)) :
    SameSteps a part b part' v := by
  have after : ∀ i, stepsIn part' b (m + i) = (stepsIn part a (n + i)).map (movedStep v) := by
    intro i
    rw [steps_add, steps_add, List.map_append, now, later]
  constructor
  · intro i
    by_cases h : n ≤ i
    · exact ⟨m + (i - n), by rw [after, show n + (i - n) = i by omega]⟩
    · have : stepsIn part a n = stepsIn part a i ++ stepsIn part (run i a) (n - i) := by
        rw [← steps_add, show i + (n - i) = n by omega]
      rw [this, List.map_append] at now
      obtain ⟨j, _, e⟩ := steps_cut _ _ _ _ _ now
      exact ⟨j, e⟩
  · intro i
    by_cases h : m ≤ i
    · exact ⟨n + (i - m), by rw [← after, show m + (i - m) = i by omega]⟩
    · have : stepsIn part' b m = stepsIn part' b i ++ stepsIn part' (run i b) (m - i) := by
        rw [← steps_add, show i + (m - i) = m by omega]
      rw [this] at now
      obtain ⟨L, R, e, hl, _⟩ := List.map_eq_append_iff.mp now.symm
      obtain ⟨j, _, f⟩ := steps_cut _ _ _ _ _ e
      exact ⟨j, by rw [f]; exact hl.symm⟩

/-! ## One more square -/

/-- The colour of a square of the part, from the steps in this part alone. -/
theorem colour_steps {part : Square → Bool} (a : World) {z : Square} (hz : part z = true) (n : Nat) :
    (run n a).black z = (stepsIn part a n).foldl (fun c e => if e.1 = z then !c else c) (a.black z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ, List.foldl_append, ← ih, black_succ]
    by_cases h : z = (run n a).pos
    · rw [case_yes h, ← h, hz, case_yes rfl]
      simp only [List.foldl_cons, List.foldl_nil, ite_true]
    · rw [case_no h]
      cases part (run n a).pos with
      | false => rfl
      | true =>
        rw [case_yes rfl]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [case_no fun e : (run n a).pos = z => h e.symm]

/-- Two ants with the same heading, whose squares and colours in a part differ by `v`. -/
structure Alike (part : Square → Bool) (v : Square) (a b : World) : Prop where
  pos : b.pos = plus v a.pos
  dir : b.dir = a.dir
  black : ∀ z, part z = true → b.black (plus v z) = a.black z

theorem Alike.step {part : Square → Bool} {v : Square} {a b : World} (h : Alike part v a b)
    (here : part a.pos = true) : Alike part v (step a) (step b) := by
  have read : b.black b.pos = a.black a.pos := by rw [h.pos]; exact h.black _ here
  have dir : (AntSurgery.step b).dir = (AntSurgery.step a).dir := by
    show (if b.black b.pos then b.dir + 3 else b.dir + 1) = if a.black a.pos then a.dir + 3 else a.dir + 1
    rw [read, h.dir]
  refine ⟨?_, dir, fun z hz => ?_⟩
  · show plus b.pos (unit (AntSurgery.step b).dir) = plus v (plus a.pos (unit (AntSurgery.step a).dir))
    rw [dir, h.pos, plus_assoc]
  · show (if plus v z = b.pos then !b.black (plus v z) else b.black (plus v z)) =
      if z = a.pos then !a.black z else a.black z
    rw [h.black z hz, h.pos]
    by_cases e : z = a.pos
    · rw [case_yes e, case_yes (by rw [e])]
    · rw [case_no e, case_no fun g => e (plus_cancel.mp g)]

theorem Alike.run {part : Square → Bool} {v : Square} {a b : World} (h : Alike part v a b)
    (inside : ∀ i, part (run i a).pos = true) (i : Nat) : Alike part v (run i a) (run i b) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [run_succ, run_succ]; exact ih.step (inside i)

theorem unit_inj : ∀ d e : Fin 4, unit d = unit e → d = e := by decide

/-- The walks with and without the new square `q`, up to its first visit. -/
theorem until_first (P : List Square) (q : Square) (T : Nat) (first : First (start P) q T) (n : Nat)
    (hn : n ≤ T) : (run n (start (P ++ [q]))).pos = (run n (start P)).pos ∧
      (run n (start (P ++ [q]))).dir = (run n (start P)).dir ∧
        ∀ z, z ≠ q → (run n (start (P ++ [q]))).black z = (run n (start P)).black z := by
  have h := agree (start P) (start (P ++ [q])) (fun z => z = q) rfl rfl
    (fun z hz => decide_eq_decide.mpr (by simp [hz])) n (fun m hm => first.2 m (by omega))
  exact ⟨h.1.symm, h.2.1.symm, fun z hz => (h.2.2 z hz).symm⟩

theorem steps_until (part : Square → Bool) (P : List Square) (q : Square) (T : Nat)
    (first : First (start P) q T) : stepsIn part (start (P ++ [q])) T = stepsIn part (start P) T := by
  unfold stepsIn
  have same : ∀ i, i ≤ T → (run i (start (P ++ [q]))).pos = (run i (start P)).pos :=
    fun i hi => (until_first P q T first i hi).1
  rw [List.filter_congr fun i hi => by rw [same i (Nat.le_of_lt (List.mem_range.mp hi))]]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [same i (by omega), same (i + 1) (by omega)]

/-- At its first visit the new square is black in the walk with it. -/
theorem black_first (P : List Square) (q : Square) (T : Nat) (first : First (start P) q T) :
    (run T (start (P ++ [q]))).black q = true := by
  rw [black_stays _ _ _ fun m hm => by rw [(until_first P q T first m (by omega)).1]; exact first.2 m hm]
  show decide (q ∈ P ++ [q]) = true
  simp

/-- The heading at the first visit of a white square, from the step that leaves it. -/
theorem heading_first (P : List Square) (q : Square) (T : Nat) (new : q ∉ P) (first : First (start P) q T) :
    (run (T + 1) (start P)).pos = plus q (unit ((run T (start P)).dir + 1)) := by
  have white : reads (start P) T = false := by
    rw [read_new _ _ fun m hm => by rw [first.1]; exact first.2 m hm, first.1]
    exact decide_eq_false new
  rw [pos_succ, dir_succ, white, first.1]
  rfl

/-- The lemma for any part of the grid that the change moves by `v`. -/
theorem contact_part {part part' : Square → Bool} {P Q : List Square} {v : Square}
    (parts : ∀ z, part' (plus v z) = part z) (black : ∀ z, part z = true → (plus v z ∈ Q ↔ z ∈ P))
    (good : SameSteps (start P) part (start Q) part' v) (q : Square) (T : Nat) (new : q ∉ P)
    (first : First (start P) q T) (stays : ∀ i, part (run (T + i) (start (P ++ [q]))).pos = true) :
    SameSteps (start (P ++ [q])) part (start (Q ++ [plus v q])) part' v ∧
      ∃ T', First (start Q) (plus v q) T' ∧ ∀ i,
        Alike part v (run (T + i) (start (P ++ [q]))) (run (T' + i) (start (Q ++ [plus v q]))) := by
  have inside : part q = true := by
    have := stays 0
    rwa [Nat.add_zero, (until_first P q T first T (Nat.le_refl T)).1, first.1] at this
  have new' : plus v q ∉ Q := fun h => new ((black q inside).mp h)
  -- The step that leaves `q` for the first time, in both walks.
  have one : stepsIn part (start P) (T + 1) = stepsIn part (start P) T ++ [(q, (run (T + 1) (start P)).pos)] := by
    rw [steps_succ, first.1, inside, case_yes rfl]
  obtain ⟨M, hM⟩ := good.1 (T + 1)
  rw [one, List.map_append] at hM
  obtain ⟨T', _, before, at', next⟩ := steps_last _ _ _ _ _ hM
  have at' : (run T' (start Q)).pos = plus v q := at'
  have first' : First (start Q) (plus v q) T' := by
    refine ⟨at', fun m hm e => ?_⟩
    have mem := steps_mem (part := part') (a := start Q) hm (by rw [e, parts]; exact inside)
    rw [before] at mem
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp mem
    obtain ⟨i, hi, ei⟩ := mem_steps hx
    have : plus v x.1 = plus v q := (congrArg Prod.fst ex).trans e
    exact first.2 i hi (ei.trans (plus_cancel.mp this))
  have head : (run T' (start Q)).dir = (run T (start P)).dir := by
    have next : (run (T' + 1) (start Q)).pos = plus v (run (T + 1) (start P)).pos := next
    rw [heading_first Q _ T' new' first', heading_first P q T new first, plus_assoc] at next
    have := unit_inj _ _ (plus_cancel.mp (plus_cancel.mp next))
    omega
  -- With the new square the two ants are alike at this moment.
  have a := until_first P q T first T (Nat.le_refl T)
  have b := until_first Q (plus v q) T' first' T' (Nat.le_refl T')
  have alike : Alike part v (run T (start (P ++ [q]))) (run T' (start (Q ++ [plus v q]))) := by
    refine ⟨by rw [a.1, b.1, at', first.1], by rw [a.2.1, b.2.1, head], fun z hz => ?_⟩
    by_cases e : z = q
    · rw [e, black_first P q T first, black_first Q _ T' first']
    · rw [a.2.2 z e, b.2.2 _ fun g => e (plus_cancel.mp g), colour_steps _ hz,
        colour_steps (part := part') _ (by rw [parts]; exact hz), before, List.foldl_map]
      have : (start Q).black (plus v z) = (start P).black z := decide_eq_decide.mpr (black z hz)
      rw [this]
      congr 1
      funext c x
      simp only [plus_cancel]
  have on : ∀ i, Alike part v (run (T + i) (start (P ++ [q]))) (run (T' + i) (start (Q ++ [plus v q]))) := by
    intro i
    rw [run_add, run_add]
    exact alike.run (fun j => by rw [← run_add]; exact stays j) i
  refine ⟨same_steps T T' ?_ fun i => ?_, T', first', on⟩
  · rw [steps_until _ _ _ _ first', steps_until _ _ _ _ first, before]
  · refine steps_moved parts (fun j => ?_) i
    rw [← run_add, ← run_add]
    exact (on j).pos

/-! ## The two sides of a strip -/

theorem jump_eq (s t j : Int) : jump s t j = (2 * s * j, 2 * t * j) := rfl

theorem copies_add (P : List Square) (q : Square) (s t w : Int) (k m : Nat) :
    copiesAlong (P ++ [q]) s t w k m =
      copiesAlong P s t w k m ++ [shiftAlong s t w (((m : Int) - 1) * k) q] := by
  unfold copiesAlong
  rw [List.map_append]
  rfl

/-- The upper side after the change. -/
theorem above_part {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k m : Nat) (z : Square) :
    decide (w + 4 * ((m : Int) * k) ≤ along s t (plus (jump s t (((m : Int) - 1) * k)) z)) =
      decide (w + 4 * k ≤ along s t z) := by
  rw [along_moved hs ht, Int.sub_mul, Int.one_mul]
  exact decide_eq_decide.mpr (by omega)

/-- The black squares above the strip after the change. -/
theorem above_black {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (P : List Square) (w : Int)
    (k m : Nat) (z : Square) (hz : w + 4 * k ≤ along s t z) :
    plus (jump s t (((m : Int) - 1) * k)) z ∈ copiesAlong P s t w k m ↔ z ∈ P := by
  have mem : _ ∈ copiesAlong P s t w k m ↔ _ :=
    mem_shifted P s t w (((m : Int) - 1) * k) (plus (jump s t (((m : Int) - 1) * k)) z)
  have back : ∀ j : Int, plus (jump s t (-j)) (plus (jump s t j) z) = z := by
    intro j
    rw [jump_jump, show -j + j = 0 by omega]
    unfold jump plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have high := along_moved hs ht (((m : Int) - 1) * k) z
  rw [Int.sub_mul, Int.one_mul] at high mem
  rw [Int.sub_mul, Int.one_mul]
  have more : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
  rw [mem, back]
  constructor
  · rintro (h | h)
    · omega
    · exact h.1
  · exact fun h => Or.inr ⟨h, by omega⟩

/-- The black squares below the strip after the change. -/
theorem below_black {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (P : List Square) (w : Int)
    (k m : Nat) (free : EmptyAlong P s t w k) (z : Square) (hz : along s t z < w) :
    plus (0, 0) z ∈ copiesAlong P s t w k m ↔ z ∈ P := by
  have zero : plus (0, 0) z = z := by
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have mem : z ∈ copiesAlong P s t w k m ↔ _ := mem_shifted P s t w (((m : Int) - 1) * k) z
  have low := along_moved hs ht (-(((m : Int) - 1) * k)) z
  rw [Int.sub_mul, Int.one_mul] at low mem
  have more : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
  rw [zero, mem]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd ⟨h.2, by omega⟩ (free _ h.1)
  · exact fun h => Or.inl ⟨h, hz⟩

public section

/-- **No contact, above the strip.** Let the change to `m` copies be good above for the start `P`, let `q` be a
square that is not in `P`, first visited in step `T`, and let the walk from `P` and `q` stay above the
strip from step `T` on. Then the change is good above for `P` and `q` too. And the new walk visits the
moved square for the first time in some step `T'`, and from there on it is the old walk from step `T` on, moved like
the squares above the strip: the same colours, the same headings, for ever. -/
theorem contact_above (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k m : Nat) (good : GoodAbove P s t w k m) (q : Square) (T : Nat) (new : q ∉ P)
    (first : First (start P) q T)
    (stays : ∀ i, w + 4 * k ≤ along s t (run (T + i) (start (P ++ [q]))).pos) :
    GoodAbove (P ++ [q]) s t w k m ∧
      ∃ T', First (start (copiesAlong P s t w k m)) (shiftAlong s t w (((m : Int) - 1) * k) q) T' ∧ ∀ i,
        (run (T' + i) (start (copiesAlong (P ++ [q]) s t w k m))).pos =
            plus (run (T + i) (start (P ++ [q]))).pos
              (2 * s * (((m : Int) - 1) * k), 2 * t * (((m : Int) - 1) * k)) ∧
          (run (T' + i) (start (copiesAlong (P ++ [q]) s t w k m))).dir = (run (T + i) (start (P ++ [q]))).dir ∧
          reads (start (copiesAlong (P ++ [q]) s t w k m)) (T' + i) = reads (start (P ++ [q])) (T + i) := by
  have high : w + 4 * k ≤ along s t q := by
    have := stays 0
    rwa [Nat.add_zero, (until_first P q T first T (Nat.le_refl T)).1, first.1] at this
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have moved : shiftAlong s t w (((m : Int) - 1) * k) q = plus (jump s t (((m : Int) - 1) * k)) q := by
    unfold shiftAlong
    rw [case_yes (by omega), turn, jump_eq]
  obtain ⟨g, T', f, on⟩ := contact_part (above_part hs ht w k m)
    (fun z hz => above_black hs ht P w k m z (of_decide_eq_true hz)) good q T new first
    (fun i => decide_eq_true (stays i))
  unfold GoodAbove
  rw [copies_add, moved]
  refine ⟨g, T', f, fun i => ⟨by rw [(on i).pos, turn, jump_eq], (on i).dir, ?_⟩⟩
  unfold reads
  rw [(on i).pos]
  exact (on i).black _ (decide_eq_true (stays i))

/-- **No contact, below the strip.** The same for a new square on the side of the ant's first square. This
side does not move, so the new walk visits `q` itself and then goes on as the old one. Here the strip
must be free of black squares. -/
theorem contact_below (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k m : Nat) (free : EmptyAlong P s t w k) (good : GoodBelow P s t w k m) (q : Square) (T : Nat)
    (new : q ∉ P) (first : First (start P) q T)
    (stays : ∀ i, along s t (run (T + i) (start (P ++ [q]))).pos < w) :
    GoodBelow (P ++ [q]) s t w k m ∧
      ∃ T', First (start (copiesAlong P s t w k m)) q T' ∧ ∀ i,
        (run (T' + i) (start (copiesAlong (P ++ [q]) s t w k m))).pos =
            (run (T + i) (start (P ++ [q]))).pos ∧
          (run (T' + i) (start (copiesAlong (P ++ [q]) s t w k m))).dir = (run (T + i) (start (P ++ [q]))).dir ∧
          reads (start (copiesAlong (P ++ [q]) s t w k m)) (T' + i) = reads (start (P ++ [q])) (T + i) := by
  have low : along s t q < w := by
    have := stays 0
    rwa [Nat.add_zero, (until_first P q T first T (Nat.le_refl T)).1, first.1] at this
  have zero : ∀ z : Square, plus (0, 0) z = z := by
    intro z
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have rest : shiftAlong s t w (((m : Int) - 1) * k) q = plus (0, 0) q := by
    unfold shiftAlong
    rw [case_no (by omega), zero]
  obtain ⟨g, T', f, on⟩ := contact_part (fun z => by rw [zero])
    (fun z hz => below_black hs ht P w k m free z (of_decide_eq_true hz)) good q T new first
    (fun i => decide_eq_true (stays i))
  unfold GoodBelow
  rw [copies_add, rest]
  refine ⟨g, T', by rw [zero] at f; exact f, fun i => ⟨by rw [(on i).pos, zero], (on i).dir, ?_⟩⟩
  unfold reads
  rw [(on i).pos]
  exact (on i).black _ (decide_eq_true (stays i))

/-- **No contact, the end of the walk.** Under the conditions of `contact_above` or of `contact_below` the
start with the new square ends on the highway if and only if it does so after the change. -/
theorem contact_highway (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k m : Nat) (free : EmptyAlong P s t w k) (q : Square) (T : Nat) (new : q ∉ P)
    (first : First (start P) q T)
    (side : (GoodAbove P s t w k m ∧ ∀ i, w + 4 * k ≤ along s t (run (T + i) (start (P ++ [q]))).pos) ∨
      (GoodBelow P s t w k m ∧ ∀ i, along s t (run (T + i) (start (P ++ [q]))).pos < w)) :
    Highway (start (copiesAlong (P ++ [q]) s t w k m)) ↔ Highway (start (P ++ [q])) := by
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  rcases side with ⟨good, stays⟩ | ⟨good, stays⟩
  · obtain ⟨_, T', _, on⟩ := contact_above P s t hs ht w k m good q T new first stays
    have h : Parallel (start (P ++ [q])) (start (copiesAlong (P ++ [q]) s t w k m)) T T'
        (2 * s * (((m : Int) - 1) * k), 2 * t * (((m : Int) - 1) * k)) :=
      fun i => ⟨by rw [(on i).1, turn], (on i).2.2⟩
    exact (h.both reference_period).symm
  · obtain ⟨_, T', _, on⟩ := contact_below P s t hs ht w k m free good q T new first stays
    have h : Parallel (start (P ++ [q])) (start (copiesAlong (P ++ [q]) s t w k m)) T T' (0, 0) := by
      refine fun i => ⟨?_, (on i).2.2⟩
      rw [(on i).1]
      unfold plus
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    exact (h.both reference_period).symm

end

/-! ## Equal lists are good on both sides -/

theorem steps_path (part : Square → Bool) (a : World) (n : Nat) :
    stepsIn part a n = ((path n a).filter fun e => part e.src).map fun e => (e.src, e.dst.pos) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ, next_path, List.filter_append, List.map_append, ih, run_succ]
    cases h : part (run n a).pos <;> simp [nextEdge, World.toPose, h]

/-- In a walk that is put together from two walks, the steps in the lower part are those of the first. -/
theorem lower_steps {c : Region} {a b : World} {m n t : Nat} (h : Report c a b m n t) :
    stepsIn c (paste c a b) t = stepsIn c a m := by
  rw [steps_path, steps_path, h.edges.front (fun e => c e.src) fun e out => out.1]

/-- The steps in an upper part are those of the second. -/
theorem upper_steps {c : Region} {a b : World} {m n t : Nat} (h : Report c a b m n t)
    (part : Square → Bool) (off : ∀ z, c z = true → part z = false) :
    stepsIn part (paste c a b) t = stepsIn part b n := by
  rw [steps_path, steps_path, h.edges.rear (fun e => part e.src) fun e ins => off _ ins.1]

theorem zero_plus (z : Square) : plus (0, 0) z = z := by
  unfold plus
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem stepsIn_congr {part part' : Square → Bool} (h : ∀ z, part z = part' z) (a : World) (n : Nat) :
    stepsIn part a n = stepsIn part' a n := by rw [show part = part' from funext h]

/-- Both sides at once, from the steps up to two times and the last side. The upper side moves by `J`
periods, and the strip has `M` periods instead of `k`. -/
theorem good_at {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a b : World} {w J M : Int} {k : Nat}
    (width : M = J + k) (some : 0 ≤ M) {n m : Nat}
    (last : (∀ i, along s t (run (n + i) a).pos < w) ∨ ∀ i, w + 4 * k ≤ along s t (run (n + i) a).pos)
    (up : stepsIn (fun z => decide (w + 4 * M ≤ along s t z)) b m =
      (stepsIn (fun z => decide (w + 4 * k ≤ along s t z)) a n).map (movedStep (jump s t J)))
    (down : stepsIn (side s t w) b m = stepsIn (side s t w) a n)
    (low : (∀ i, along s t (run (n + i) a).pos < w) → ∀ i, (run (m + i) b).pos = (run (n + i) a).pos)
    (high : (∀ i, w + 4 * k ≤ along s t (run (n + i) a).pos) →
      ∀ i, (run (m + i) b).pos = plus (jump s t J) (run (n + i) a).pos) :
    SameSteps a (fun z => decide (w + 4 * k ≤ along s t z)) b (fun z => decide (w + 4 * M ≤ along s t z))
        (jump s t J) ∧ SameSteps a (side s t w) b (side s t w) (0, 0) := by
  have down' : stepsIn (side s t w) b m = (stepsIn (side s t w) a n).map (movedStep (0, 0)) := by
    have : movedStep (0, 0) = id := by
      funext e
      unfold movedStep
      rw [zero_plus, zero_plus]
      rfl
    rw [this, List.map_id, down]
  rcases last with h | h
  · have same := low h
    refine ⟨same_steps n m up fun i => ?_, same_steps n m down' fun i => ?_⟩
    · rw [steps_none fun j => ?_, steps_none fun j => ?_]
      · rfl
      · have := h j
        rw [← run_add]
        exact decide_eq_false (by omega)
      · have := h j
        rw [← run_add, same j]
        exact decide_eq_false (by omega)
    · refine steps_moved (fun z => by rw [zero_plus]) (fun j => ?_) i
      rw [← run_add, ← run_add, same j, zero_plus]
  · have same := high h
    refine ⟨same_steps n m up fun i => ?_, same_steps n m down' fun i => ?_⟩
    · refine steps_moved (fun z => ?_) (fun j => ?_) i
      · rw [along_moved hs ht]
        exact decide_eq_decide.mpr (by omega)
      · rw [← run_add, ← run_add, same j]
    · rw [steps_none fun j => ?_, steps_none fun j => ?_]
      · rfl
      · have := h j
        rw [← run_add]
        exact decide_eq_false (by omega)
      · have := h j
        have := along_moved hs ht J (run (n + j) a).pos
        rw [← run_add, same j]
        exact decide_eq_false (by omega)

/-- The walk with `j + 1` copies, with the steps on both sides. -/
theorem stack {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a : World} {w : Int} {k n : Nat}
    (before : side s t w a.pos = true) (fixed : Fixed (side s t w) (jump s t k) a n) (j : Nat) :
    side s t w (Expand (side s t w) (jump s t k) a j).pos = true ∧ ∃ m,
      word (side s t w) m (Expand (side s t w) (jump s t k) a j) = word (side s t w) n a ∧
      stepsIn (fun z => decide (w + 4 * ((j : Int) * k + k) ≤ along s t z))
          (Expand (side s t w) (jump s t k) a j) m =
        (stepsIn (fun z => decide (w + 4 * k ≤ along s t z)) a n).map (movedStep (jump s t ((j : Int) * k))) ∧
      stepsIn (side s t w) (Expand (side s t w) (jump s t k) a j) m = stepsIn (side s t w) a n ∧
      stepsIn (fun z => decide (w + 4 * ((j : Int) * k) ≤ along s t z)) (Expand (side s t w) (jump s t k) a j) m =
        (stepsIn (fun z => decide (w ≤ along s t z)) a n).map (movedStep (jump s t ((j : Int) * k))) ∧
      stepsIn (side s t (w + 4 * k)) (Expand (side s t w) (jump s t k) a j) m = stepsIn (side s t (w + 4 * k)) a n ∧
      ((∀ i, along s t (run (n + i) a).pos < w) →
        ∀ i, (run (m + i) (Expand (side s t w) (jump s t k) a j)).pos = (run (n + i) a).pos) ∧
      ((∀ i, w + 4 * k ≤ along s t (run (n + i) a).pos) →
        ∀ i, (run (m + i) (Expand (side s t w) (jump s t k) a j)).pos =
          plus (jump s t ((j : Int) * k)) (run (n + i) a).pos) := by
  have still : ∀ z, plus (jump s t 0) z = z := by
    intro z
    unfold jump plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  induction j with
  | zero =>
    have none : ((0 : Nat) : Int) * k = 0 := by omega
    rw [none]
    have same : movedStep (jump s t 0) = id := by
      funext e
      unfold movedStep
      rw [still, still]
      rfl
    refine ⟨before, n, rfl, ?_, rfl, ?_, rfl, fun _ _ => rfl, fun _ i => (still _).symm⟩ <;> rw [same, List.map_id] <;>
      exact stepsIn_congr (fun z => decide_eq_decide.mpr (by omega)) a n
  | succ j ih =>
    obtain ⟨left, m, first, up, down, up', _, low, high⟩ := ih
    have more : 0 ≤ (j : Int) * k := Int.mul_nonneg (by omega) (by omega)
    have next : ((j + 1 : Nat) : Int) * k = (j : Int) * k + k := by
      rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    rw [next]
    generalize (j : Int) * k = b at *
    have nest := side_nest hs ht w k
    have together : farCut (side s t w) (jump s t k) a.pos = farCut (side s t w) (jump s t k)
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)).pos := by
      show _ = farCut _ _ (plus (jump s t k) (Expand (side s t w) (jump s t k) a j).pos)
      rw [far_pos, nest _ before, left]
    have words : word (farCut (side s t w) (jump s t k)) n a = word (farCut (side s t w) (jump s t k)) m
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) := by rw [pushed, first, fixed]
    obtain ⟨u, record⟩ := stitch together words
    have wide := far_side hs ht w k
    have shifted : ∀ i, (run i (moved (jump s t k) (Expand (side s t w) (jump s t k) a j))).pos =
        plus (jump s t k) (run i (Expand (side s t w) (jump s t k) a j)).pos := fun i => by
      rw [shifted_run]
      rfl
    rw [Expand]
    refine ⟨?_, u, record.lower ?_, ?_, ?_, ?_, ?_, fun h i => ?_, fun h i => ?_⟩
    · unfold paste joinState
      rw [nest _ before]
      exact before
    · intro z hz
      cases e : side s t w z with
      | false => rfl
      | true => rw [nest z e] at hz; exact absurd hz.symm Bool.false_ne_true
    · rw [upper_steps record _ fun z hz => ?_]
      · rw [steps_moved (v := jump s t k) (part := fun z => decide (w + 4 * (b + k) ≤ along s t z))
          (fun z => ?_) shifted, up, List.map_map]
        · refine List.map_congr_left fun e _ => ?_
          show (plus (jump s t k) (plus (jump s t b) e.1), plus (jump s t k) (plus (jump s t b) e.2)) = _
          rw [jump_jump, jump_jump, show (k : Int) + b = b + k by omega]
        · rw [along_moved hs ht]
          exact decide_eq_decide.mpr (by omega)
      · rw [wide] at hz
        have := of_decide_eq_true hz
        exact decide_eq_false (by omega)
    · have part : ∀ z, side s t w z = true → farCut (side s t w) (jump s t k) z = true := nest
      rw [steps_path, steps_path, record.edges.front (fun e => side s t w e.src) fun e out => ?_]
      cases g : side s t w e.src with
      | false => rfl
      | true => exact absurd (out.1.symm.trans (part _ g)) Bool.false_ne_true
    · rw [upper_steps record _ fun z hz => ?_]
      · rw [steps_moved (v := jump s t k) (part := fun z => decide (w + 4 * b ≤ along s t z))
          (fun z => ?_) shifted, up', List.map_map]
        · refine List.map_congr_left fun e _ => ?_
          show (plus (jump s t k) (plus (jump s t b) e.1), plus (jump s t k) (plus (jump s t b) e.2)) = _
          rw [jump_jump, jump_jump, show (k : Int) + b = b + k by omega]
        · rw [along_moved hs ht]
          exact decide_eq_decide.mpr (by omega)
      · rw [wide] at hz
        have := of_decide_eq_true hz
        exact decide_eq_false (by omega)
    · rw [← wide]
      exact lower_steps record
    · refine (record.atA (fun i => ?_) i).1
      exact nest _ (decide_eq_true (h i))
    · have park : Park (farCut (side s t w) (jump s t k))
          (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) m false := by
        intro i
        rw [shifted, far_pos, high h i]
        have := h i
        have := along_moved hs ht b (run (n + i) a).pos
        exact decide_eq_false (by omega)
      rw [(record.atB park i).1, shifted, high h i, jump_jump, show (k : Int) + b = b + k by omega]

public section

/-- **Equal lists are good.** If the two lines of an empty strip above the ant have the same finite crossing
list, then every number of copies of the strip is good for both sides: on each side the new walk makes the
same steps in the same order as the old one. This is the first part of Lemma 3.1 in the article. -/
theorem good_of_lists (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong P s t w k)
    (same : SameListAlong (start P) s t w (w + 4 * k)) (m : Nat) :
    GoodAbove P s t w k m ∧ GoodBelow P s t w k m := by
  obtain ⟨n, fixed, last⟩ := list_facts hs ht below same
  have before := start_below (s := s) (t := t) below P
  have last : (∀ i, along s t (run (n + i) (start P)).pos < w) ∨
      ∀ i, w + 4 * k ≤ along s t (run (n + i) (start P)).pos := by
    rw [far_side hs ht] at last
    rcases last with h | h
    · exact Or.inl fun i => of_decide_eq_true (h i)
    · exact Or.inr fun i => by have := of_decide_eq_false (h i); omega
  unfold GoodAbove GoodBelow
  cases m with
  | zero =>
    rw [← pull_copies hs ht P w k below free]
    obtain ⟨m, record, lower, upper⟩ := remove_strip (m := n) (n := n) before (side_nest hs ht w k) fixed
    have width : ((0 : Nat) : Int) * k = (((0 : Nat) : Int) - 1) * k + k := by omega
    have back : opp (jump s t k) = jump s t ((((0 : Nat) : Int) - 1) * k) := by
      rw [opp_jump]
      congr 1
      omega
    refine good_at hs ht width (by omega) last ?_ (lower_steps record) (fun h i => ?_) fun h i => ?_
    · show stepsIn _ (paste _ _ _) m = _
      rw [upper_steps record _ fun z hz => ?_]
      · refine steps_moved (fun z => ?_) (fun i => by rw [shifted_run, ← back]; rfl) n
        rw [along_moved hs ht]
        exact decide_eq_decide.mpr (by omega)
      · have := of_decide_eq_true hz
        exact decide_eq_false (by omega)
    · rw [(lower (fun i => decide_eq_true (h i)) i).1, zero_plus]
    · rw [← back]
      refine (upper (fun i => ?_) i).1
      rw [far_side hs ht]
      have := h i
      exact decide_eq_false (by omega)
  | succ j =>
    rw [← expand_copies hs ht P w k below free j]
    obtain ⟨_, m, _, up, down, _, _, low, high⟩ := stack hs ht before fixed j
    have less : (((j + 1 : Nat) : Int) - 1) * k = (j : Int) * k := by
      rw [show ((j + 1 : Nat) : Int) - 1 = j by omega]
    have width : ((j + 1 : Nat) : Int) * k = (j : Int) * k + k := by
      rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    rw [less, width]
    have more : 0 ≤ (j : Int) * k := Int.mul_nonneg (by omega) (by omega)
    exact good_at hs ht rfl (by omega) last up down low high

/-- **Equal lists are good with the strip.** If the strip is not taken out, the new walk makes on the highest copy of the
strip and above it together the same steps in the same order as the old walk on the strip and above it, and so it does
below the strip together with the lowest copy. This is the second part of Lemma `strip` in the article. -/
theorem good_with_strip (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong P s t w k)
    (same : SameListAlong (start P) s t w (w + 4 * k)) (j : Nat) :
    SameSteps (start P) (fun z => decide (w ≤ along s t z)) (start (copiesAlong P s t w k (j + 1)))
        (fun z => decide (w + 4 * ((j : Int) * k) ≤ along s t z)) (2 * s * ((j : Int) * k), 2 * t * ((j : Int) * k)) ∧
      SameSteps (start P) (fun z => decide (along s t z < w + 4 * k)) (start (copiesAlong P s t w k (j + 1)))
        (fun z => decide (along s t z < w + 4 * k)) (0, 0) := by
  obtain ⟨n, fixed, last⟩ := list_facts hs ht below same
  have before := start_below (s := s) (t := t) below P
  have last : (∀ i, along s t (run (n + i) (start P)).pos < w) ∨
      ∀ i, w + 4 * k ≤ along s t (run (n + i) (start P)).pos := by
    rw [far_side hs ht] at last
    rcases last with h | h
    · exact Or.inl fun i => of_decide_eq_true (h i)
    · exact Or.inr fun i => by have := of_decide_eq_false (h i); omega
  rw [← expand_copies hs ht P w k below free j]
  obtain ⟨_, m, _, _, _, up, down, low, high⟩ := stack hs ht before fixed j
  have more : 0 ≤ (j : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have zero : movedStep (0, 0) = id := by
    funext e
    unfold movedStep
    rw [zero_plus, zero_plus]
    rfl
  have down : stepsIn (fun z => decide (along s t z < w + 4 * k)) (Expand (side s t w) (jump s t k) (start P) j) m =
      (stepsIn (fun z => decide (along s t z < w + 4 * k)) (start P) n).map (movedStep (0, 0)) := by
    rw [zero, List.map_id]
    exact down
  rcases last with h | h
  · have on := low h
    refine ⟨same_steps n m up fun i => ?_, same_steps n m down fun i => ?_⟩
    · rw [steps_none fun l => ?_, steps_none fun l => ?_]
      · rfl
      · have := h l
        rw [← run_add]
        exact decide_eq_false (by omega)
      · have := h l
        rw [← run_add, on l]
        exact decide_eq_false (by omega)
    · refine steps_moved (fun z => by rw [zero_plus]) (fun l => ?_) i
      rw [← run_add, ← run_add, on l, zero_plus]
  · have on := high h
    refine ⟨same_steps n m up fun i => ?_, same_steps n m down fun i => ?_⟩
    · refine steps_moved (fun z => ?_) (fun l => ?_) i
      · have := along_moved hs ht ((j : Int) * k) z
        rw [jump_eq] at this
        rw [this]
        exact decide_eq_decide.mpr (by omega)
      · rw [← run_add, ← run_add, on l]
        rfl
    · rw [steps_none fun l => ?_, steps_none fun l => ?_]
      · rfl
      · have := h l
        rw [← run_add]
        exact decide_eq_false (by omega)
      · have := h l
        have := along_moved hs ht ((j : Int) * k) (run (n + l) (start P)).pos
        rw [← run_add, on l]
        exact decide_eq_false (by omega)

end

end AntSurgery
