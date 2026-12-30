module

public import AntSurgery.Sides
public import AntSurgery.Tree
import all AntSurgery.Tree
import all AntSurgery.Contact
import AntSurgery.Walk
import AntSurgery.Records

/-!
# New squares behind copies of a strip

A strip between two lines with equal finite lists is taken out or repeated. Which squares are then new
for the changed start? Outside of the strip they are the new squares of the old start, moved with their
side. A new square inside of the strip gives one new square in every copy.

For this the two lines must have been crossed equally often at the moment when the last square of the start
is visited for the first time. Equal numbers at some later moment are not enough: a square that is visited early
in the old walk can then be visited late in the new one.

If the new square lies in a copy of the strip, the start with this square has two rows of copies, one on each
side of the square.

The two halves of the walk are put together with `stitch` and `remove_strip` of the file `CutProof` by the Codex
agent.
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-! ## The words of the statement -/

/-- The square `z` lies in the strip. -/
@[expose] def InStrip (s t w : Int) (k : Nat) (z : Square) : Prop :=
  w ≤ along s t z ∧ along s t z < w + 4 * k

/-- With `m` copies of the strip instead of one, `z'` is a copy of `z`. A square outside of the strip has one
copy, moved with its side. A square in the strip has `m` copies, and none if the strip is taken out. -/
@[expose] def CopyOf (s t w : Int) (k m : Nat) (z z' : Square) : Prop :=
  (¬InStrip s t w k z ∧ z' = shiftAlong s t w (((m : Int) - 1) * k) z) ∨
    (InStrip s t w k z ∧ ∃ j : Nat, j < m ∧ z' = plus z (2 * s * ((j : Int) * k), 2 * t * ((j : Int) * k)))

/-- After `N` steps, and not before, the ant has stood on every square of the start `S`. So `N` is the first visit
of the square that is visited last, and 0 for the empty grid. -/
@[expose] def Complete (S : List Square) (N : Nat) : Prop :=
  (∀ z ∈ S, ∃ n, n ≤ N ∧ (run n (start S)).pos = z) ∧
    ∀ n, n < N → ∃ z ∈ S, ∀ i, i ≤ n → (run i (start S)).pos ≠ z

/-- The start `S` with a square `z` of the strip and two rows of copies: `i` more copies of the strip before `z`
and `l` more behind it. For `i = l = 0` this is `S` with `z`. -/
@[expose] def twoRows (S : List Square) (z : Square) (s t w : Int) (k i l : Nat) : List Square :=
  S.map (shiftAlong s t w (((i : Int) + l) * k)) ++ [plus z (2 * s * ((i : Int) * k), 2 * t * ((i : Int) * k))]

end

/-! ## Squares and their copies -/

/-- The move from `z` to a copy, in periods. -/
def Move (s t w : Int) (k m : Nat) (z : Square) (J : Int) : Prop :=
  (along s t z < w ∧ J = 0) ∨ (InStrip s t w k z ∧ ∃ j : Nat, j < m ∧ J = (j : Int) * k) ∨
    (w + 4 * k ≤ along s t z ∧ J = ((m : Int) - 1) * k)

theorem still (s t : Int) (z : Square) : plus (jump s t 0) z = z := by
  unfold jump plus
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem plus_turn (x y : Square) : plus x y = plus y x := by
  unfold plus
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem copy_move {s t w : Int} {k m : Nat} {z z' : Square} :
    CopyOf s t w k m z z' ↔ ∃ J, Move s t w k m z J ∧ z' = plus (jump s t J) z := by
  unfold CopyOf Move
  constructor
  · rintro (⟨out, rfl⟩ | ⟨ins, j, hj, rfl⟩)
    · unfold shiftAlong
      by_cases h : w ≤ along s t z
      · refine ⟨_, Or.inr (Or.inr ⟨?_, rfl⟩), by rw [case_yes h, plus_turn]; rfl⟩
        unfold InStrip at out
        omega
      · exact ⟨0, Or.inl ⟨by omega, rfl⟩, by rw [case_no h, still]⟩
    · exact ⟨_, Or.inr (Or.inl ⟨ins, j, hj, rfl⟩), by rw [plus_turn]; rfl⟩
  · rintro ⟨J, ⟨low, rfl⟩ | ⟨ins, j, hj, rfl⟩ | ⟨high, rfl⟩, rfl⟩
    · refine Or.inl ⟨fun h => by unfold InStrip at h; omega, ?_⟩
      unfold shiftAlong
      rw [case_no (by omega), still]
    · exact Or.inr ⟨ins, j, hj, by rw [plus_turn]; rfl⟩
    · refine Or.inl ⟨fun h => by unfold InStrip at h; omega, ?_⟩
      unfold shiftAlong
      rw [case_yes (by omega), plus_turn]
      rfl

/-- A square is a copy of one square only. -/
theorem CopyOf.unique {s t w : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {k m : Nat} {x y z' : Square}
    (hx : CopyOf s t w k m x z') (hy : CopyOf s t w k m y z') : x = y := by
  obtain ⟨I, mx, ex⟩ := copy_move.mp hx
  obtain ⟨J, my, ey⟩ := copy_move.mp hy
  have vx := along_moved hs ht I x
  have vy := along_moved hs ht J y
  rw [← ex] at vx
  rw [← ey] at vy
  have less : ∀ i j : Nat, i < j → (i : Int) * k + k ≤ (j : Int) * k := by
    intro i j h
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact_mod_cast this
  have pos : ∀ i : Nat, 0 ≤ (i : Int) * k := fun i => Int.mul_nonneg (by omega) (by omega)
  have top : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
  have zero := pos m
  have same : I = J := by
    unfold Move InStrip at mx my
    rw [top] at mx my
    rcases mx with ⟨a, rfl⟩ | ⟨a, i, hi, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases my with ⟨b, rfl⟩ | ⟨b, j, hj, rfl⟩ | ⟨b, rfl⟩
    · rfl
    · have := pos j; omega
    · omega
    · have := pos i; omega
    · rcases Nat.lt_trichotomy i j with h | h | h
      · have := less i j h; omega
      · rw [h]
      · have := less j i h; omega
    · have := less i m hi; omega
    · omega
    · have := less j m hj; omega
    · rfl
  rw [ex, same] at ey
  exact plus_cancel.mp ey

/-- A square outside of the strip has one copy only. -/
theorem CopyOf.one {s t w : Int} {k m : Nat} {z x y : Square} (out : ¬InStrip s t w k z)
    (hx : CopyOf s t w k m z x) (hy : CopyOf s t w k m z y) : x = y := by
  rcases hx with ⟨_, rfl⟩ | ⟨h, _⟩
  · rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩
    · rfl
    · exact absurd h out
  · exact absurd h out

theorem mem_copies {S : List Square} {s t w : Int} {k : Nat} (free : EmptyAlong S s t w k) (m : Nat)
    (z' : Square) : z' ∈ copiesAlong S s t w k m ↔ ∃ z ∈ S, CopyOf s t w k m z z' := by
  unfold copiesAlong
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, Or.inl ⟨free z hz, rfl⟩⟩
  · rintro ⟨z, hz, ⟨_, rfl⟩ | ⟨h, _⟩⟩
    · exact ⟨z, hz, rfl⟩
    · exact absurd h (free z hz)

/-! ## Visited squares -/

/-- The ant stands on `z` at one of the times `0, …, n - 1`. -/
def Seen (a : World) (n : Nat) (z : Square) : Prop := ∃ i, i < n ∧ (run i a).pos = z

theorem seen_steps (a : World) (n : Nat) (z : Square) :
    Seen a n z ↔ stepsIn (fun y => decide (y = z)) a n ≠ [] := by
  constructor
  · rintro ⟨i, hi, e⟩ h
    have := steps_mem (part := fun y => decide (y = z)) hi (decide_eq_true e)
    rw [h] at this
    exact absurd this List.not_mem_nil
  · intro h
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_filter.mp hi
    exact ⟨i, List.mem_range.mp this.1, of_decide_eq_true this.2⟩

/-- In a walk put together from two walks, each side has the visits of its own walk. -/
theorem seen_paste {c : Region} {a b : World} {m n u : Nat} (h : Report c a b m n u) (z : Square) :
    Seen (paste c a b) u z ↔ (c z = true ∧ Seen a m z) ∨ (c z = false ∧ Seen b n z) := by
  rw [seen_steps, seen_steps, seen_steps]
  cases e : c z with
  | true =>
    have : stepsIn (fun y => decide (y = z)) (paste c a b) u = stepsIn (fun y => decide (y = z)) a m := by
      rw [steps_path, steps_path, h.edges.front (fun f => decide (f.src = z)) fun f out => ?_]
      refine decide_eq_false fun g => ?_
      rw [← g, out.1] at e
      exact Bool.false_ne_true e
    rw [this]
    simp
  | false =>
    rw [upper_steps h _ fun y hy => decide_eq_false fun g => by rw [g, e] at hy; exact Bool.false_ne_true hy]
    simp

theorem seen_moved (v : Square) (a : World) (n : Nat) (z : Square) :
    Seen (moved v a) n (plus v z) ↔ Seen a n z := by
  unfold Seen
  simp only [shifted_run]
  exact exists_congr fun i => and_congr_right fun _ => plus_cancel

theorem paste_pos {c : Region} {a b : World} {m n u : Nat} (h : Report c a b m n u) :
    (run u (paste c a b)).pos = if c (run m a).pos = true then (run m a).pos else (run n b).pos := by
  rw [h.finish]
  unfold paste joinState
  cases c (run m a).pos <;> rfl

/-! ## The walk with copies of the strip, at a time when both lines have the same list -/

/-- The crossing list from the crossings themselves. -/
theorem list_word (a : World) (s t w : Int) (n : Nat) : crossingsAlong a s t w n =
    (word (side s t w) n a).map fun e => (e.dst.dir, along s (-t) e.src) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have here : crosses (side s t w) (nextEdge (run n a)) = decide (CrossesAlong a s t w n) := by
      have next : (nextEdge (run n a)).dst.pos = (run (n + 1) a).pos := by rw [run_succ]; rfl
      unfold crosses side CrossesAlong
      rw [next]
      show (decide (along s t (run n a).pos < w) != decide (along s t (run (n + 1) a).pos < w)) = _
      by_cases p : along s t (run n a).pos < w <;>
        by_cases q : along s t (run (n + 1) a).pos < w <;> simp [p, q]
    have old : word (side s t w) (n + 1) a = word (side s t w) n a ++
        [nextEdge (run n a)].filter (crosses (side s t w)) := by
      unfold word
      rw [next_path, List.filter_append]
    rw [old, list_succ, List.map_append, ih]
    by_cases h : CrossesAlong a s t w n
    · simp only [List.filter, here, h, decide_true, ite_true, List.map]
      rw [run_succ]
      rfl
    · simp [here, h]

/-- The sum of a weight over the first `n` steps. The weight depends on the square left and the square reached. -/
def tally (f : Square → Square → Nat) (a : World) : Nat → Nat
  | 0 => 0
  | n + 1 => tally f a n + f (run n a).pos (run (n + 1) a).pos

theorem tally_path (f : Square → Square → Nat) (a : World) (n : Nat) :
    tally f a n = ((path n a).map fun e => f e.src e.dst.pos).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next_path, List.map_append, List.sum_append, ← ih, tally, run_succ]
    simp [nextEdge, World.toPose]

theorem tally_congr {f g : Square → Square → Nat} {a : World} {n : Nat}
    (h : ∀ i, i < n → f (run i a).pos (run (i + 1) a).pos = g (run i a).pos (run (i + 1) a).pos) :
    tally f a n = tally g a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally, tally, ih fun i hi => h i (by omega), h n (Nat.lt_succ_self n)]

theorem tally_plus (f g : Square → Square → Nat) (a : World) (n : Nat) :
    tally (fun p q => f p q + g p q) a n = tally f a n + tally g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, tally, ih]
    omega

theorem tally_moved (f : Square → Square → Nat) (v : Square) (a : World) (n : Nat) :
    tally f (moved v a) n = tally (fun p q => f (plus v p) (plus v q)) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, ih, shifted_run, shifted_run]
    rfl

theorem merged {c : Region} {x y z : List Edge} (j : Interleave c x y z) (f : Square → Square → Nat) :
    (z.map fun e => f e.src e.dst.pos).sum = (x.map fun e => if c e.src = true then f e.src e.dst.pos else 0).sum +
      (y.map fun e => if c e.src = true then 0 else f e.src e.dst.pos).sum := by
  induction j with
  | done => rfl
  | @lower e a b z stay _ ih => cases h : c e.src <;> simp [h, ih] <;> omega
  | @upper e a b z stay _ ih => cases h : c e.src <;> simp [h, ih] <;> omega
  | @both e a b z cross _ ih => cases h : c e.src <;> simp [h, ih] <;> omega

theorem tally_paste {c : Region} {a b : World} {m n u : Nat} (h : Report c a b m n u)
    (f : Square → Square → Nat) : tally f (paste c a b) u =
      tally (fun p q => if c p = true then f p q else 0) a m +
        tally (fun p q => if c p = true then 0 else f p q) b n := by
  rw [tally_path, tally_path, tally_path]
  exact merged h.edges f

/-- The weight of a step in all its copies. -/
def spread (s t w : Int) (k m : Nat) (f : Square → Square → Nat) (p q : Square) : Nat :=
  if along s t p < w then f p q
  else if along s t p < w + 4 * k then
    ((List.range m).map fun j : Nat => f (plus (jump s t ((j : Int) * k)) p) (plus (jump s t ((j : Int) * k)) q)).sum
  else f (plus (jump s t (((m : Int) - 1) * k)) p) (plus (jump s t (((m : Int) - 1) * k)) q)

theorem path_moved (v : Square) (a : World) (n : Nat) : path n (moved v a) = (path n a).map (arrow v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next_path, next_path, List.map_append, ih, shifted_run, shifted_step]; rfl

theorem arrow_jump (s t i j : Int) (e : Edge) : arrow (jump s t i) (arrow (jump s t j) e) = arrow (jump s t (i + j)) e := by
  unfold arrow
  simp only [jump_jump]

theorem moved_filter (v : Square) (a : World) (n : Nat) (read : Edge → Bool) :
    (path n (moved v a)).filter read = ((path n a).filter fun e => read (arrow v e)).map (arrow v) := by
  rw [path_moved, List.filter_map]
  rfl

/-- What is known of the new walk `b` at the time `u` that belongs to the time `n` of the old walk. -/
structure Match (s t w : Int) (k m : Nat) (a b : World) (n u : Nat) : Prop where
  seen : ∀ z', Seen b u z' ↔ ∃ z, CopyOf s t w k m z z' ∧ Seen a n z
  here : ¬InStrip s t w k (run n a).pos → CopyOf s t w k m (run n a).pos (run u b).pos
  rest : (∀ i, along s t (run (n + i) a).pos < w) ∨ (∀ i, w + 4 * k ≤ along s t (run (n + i) a).pos) →
    ∀ i, CopyOf s t w k m (run (n + i) a).pos (run (u + i) b).pos
  lines : ∀ v, v ≤ w → crossingsAlong b s t v u = crossingsAlong a s t v n
  count : ∀ f, tally f b u = tally (spread s t w k m f) a n
  low : ∀ read : Edge → Bool, (∀ e, w ≤ along s t e.src → read e = false) →
    (path u b).filter read = (path n a).filter read
  high : ∀ read : Edge → Bool, (∀ e, along s t e.src < w + 4 * k + 4 * (((m : Int) - 1) * k) → read e = false) →
    (path u b).filter read = ((path n a).filter fun e => read (arrow (jump s t (((m : Int) - 1) * k)) e)).map
      (arrow (jump s t (((m : Int) - 1) * k)))

theorem match_none {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a : World} {w : Int} {k n : Nat}
    (before : side s t w a.pos = true) (fixed : Fixed (side s t w) (jump s t k) a n) :
    ∃ u, Match s t w k 0 a (Pull (side s t w) (jump s t k) a) n u := by
  obtain ⟨u, record, lower, upper⟩ := remove_strip (m := n) (n := n) before (side_nest hs ht w k) fixed
  have back : opp (jump s t k) = jump s t (-k) := opp_jump s t k
  have down : ∀ z, along s t z < w → CopyOf s t w k 0 z z := fun z h =>
    copy_move.mpr ⟨0, Or.inl ⟨h, rfl⟩, (still s t z).symm⟩
  have up : ∀ z, w + 4 * k ≤ along s t z → CopyOf s t w k 0 z (plus (jump s t (-k)) z) := fun z h =>
    copy_move.mpr ⟨-k, Or.inr (Or.inr ⟨h, by omega⟩), rfl⟩
  have low : ∀ z, side s t w z = true ↔ along s t z < w := fun z => decide_eq_true_iff
  refine ⟨u, fun z' => ?_, fun out => ?_, fun last i => ?_, fun v hv => ?_, fun f => ?_, fun read quiet => ?_,
    fun read quiet => ?_⟩
  · have whole : ∃ y, z' = plus (jump s t (-k)) y :=
      ⟨plus (jump s t k) z', by rw [jump_jump, show -(k : Int) + k = 0 by omega, still]⟩
    show Seen (paste _ _ _) u z' ↔ _
    rw [seen_paste record]
    constructor
    · rintro (⟨h, seen⟩ | ⟨h, seen⟩)
      · exact ⟨z', down z' ((low z').mp h), seen⟩
      · obtain ⟨y, rfl⟩ := whole
        rw [back, seen_moved] at seen
        have : ¬along s t (plus (jump s t (-k)) y) < w := of_decide_eq_false h
        rw [along_moved hs ht] at this
        exact ⟨y, up y (by omega), seen⟩
    · rintro ⟨z, copy, seen⟩
      obtain ⟨J, ⟨h, rfl⟩ | ⟨_, j, hj, _⟩ | ⟨h, rfl⟩, rfl⟩ := copy_move.mp copy
      · rw [still]
        exact Or.inl ⟨(low z).mpr h, seen⟩
      · omega
      · refine Or.inr ⟨decide_eq_false ?_, ?_⟩
        · rw [along_moved hs ht]
          omega
        · rw [show (((0 : Nat) : Int) - 1) * k = -k by omega, back, seen_moved]
          exact seen
  · show CopyOf s t w k 0 _ (run u (paste _ _ _)).pos
    rw [paste_pos record]
    by_cases h : along s t (run n a).pos < w
    · rw [case_yes ((low _).mpr h)]
      exact down _ h
    · rw [case_no fun g => h ((low _).mp g), shifted_run, back]
      unfold InStrip at out
      exact up _ (by omega)
  · rcases last with h | h
    · rw [(lower (fun i => decide_eq_true (h i)) i).1, show ((0, 0) : Square) = jump s t 0 by simp [jump], still]
      exact down _ (h i)
    · rw [(upper (fun i => by rw [far_side hs ht]; exact decide_eq_false (by have := h i; omega)) i).1, back]
      exact up _ (h i)
  · rw [list_word, list_word]
    refine congrArg _ (record.lower fun p hp => decide_eq_false ?_)
    have : ¬along s t p < w := of_decide_eq_false hp
    omega
  · show tally f (paste _ _ _) u = _
    rw [tally_paste record, back, tally_moved, ← tally_plus]
    refine tally_congr fun i _ => ?_
    generalize (run i a).pos = p, (run (i + 1) a).pos = q
    have value := along_moved hs ht (-(k : Int)) p
    unfold spread
    rw [show (((0 : Nat) : Int) - 1) * k = -k by omega]
    by_cases h : along s t p < w
    · rw [case_yes ((low p).mpr h), case_yes ((low _).mpr (by omega)), case_yes h, Nat.add_zero]
    · rw [case_no fun g => h ((low p).mp g), case_no h, Nat.zero_add]
      by_cases g : along s t p < w + 4 * k
      · rw [case_yes ((low _).mpr (by omega)), case_yes g]
        rfl
      · rw [case_no fun e => g (by have := (low _).mp e; omega), case_no g]
  · exact record.edges.front read fun e out => quiet e (Int.not_lt.mp (of_decide_eq_false out.1))
  · have e : (((0 : Nat) : Int) - 1) * k = -k := by omega
    rw [e] at quiet ⊢
    rw [← back, ← moved_filter]
    exact record.edges.rear read fun e ins => quiet e (by have : along s t e.src < w := of_decide_eq_true ins.1; omega)

theorem match_more {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a : World} {w : Int} {k n : Nat}
    (before : side s t w a.pos = true) (fixed : Fixed (side s t w) (jump s t k) a n) (j : Nat) :
    side s t w (Expand (side s t w) (jump s t k) a j).pos = true ∧ ∃ u,
      word (side s t w) u (Expand (side s t w) (jump s t k) a j) = word (side s t w) n a ∧
        Match s t w k (j + 1) a (Expand (side s t w) (jump s t k) a j) n u := by
  induction j with
  | zero =>
    have self : ∀ z, CopyOf s t w k (0 + 1) z z := by
      intro z
      refine copy_move.mpr ⟨0, ?_, (still s t z).symm⟩
      unfold Move InStrip
      by_cases h : along s t z < w
      · exact Or.inl ⟨h, rfl⟩
      · by_cases g : along s t z < w + 4 * k
        · exact Or.inr (Or.inl ⟨⟨by omega, g⟩, 0, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    refine ⟨before, n, rfl, fun z' => ⟨fun h => ⟨z', self z', h⟩, ?_⟩, fun _ => self _, fun _ i => self _,
      fun _ _ => rfl, fun f => tally_congr fun i _ => ?_, fun _ _ => rfl, fun read _ => ?_⟩
    · rintro ⟨z, copy, seen⟩
      rw [CopyOf.unique hs ht (self z') copy]
      exact seen
    · unfold spread
      rw [show (((0 + 1 : Nat) : Int) - 1) * k = 0 by omega, still, still]
      simp [still]
    · have same : arrow (jump s t ((((0 + 1 : Nat) : Int) - 1) * k)) = id := by
        funext e
        rw [show (((0 + 1 : Nat) : Int) - 1) * k = 0 by omega]
        unfold arrow
        rw [still, still]
        rfl
      rw [same, List.map_id]
      rfl
  | succ j ih =>
    obtain ⟨left, m, first, known⟩ := ih
    have nest := side_nest hs ht w k
    have wide := far_side hs ht w k
    have together : farCut (side s t w) (jump s t k) a.pos = farCut (side s t w) (jump s t k)
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)).pos := by
      show _ = farCut _ _ (plus (jump s t k) (Expand (side s t w) (jump s t k) a j).pos)
      rw [far_pos, nest _ before, left]
    have words : word (farCut (side s t w) (jump s t k)) n a = word (farCut (side s t w) (jump s t k)) m
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) := by rw [pushed, first, fixed]
    obtain ⟨u, record⟩ := stitch together words
    have low : ∀ z, farCut (side s t w) (jump s t k) z = true ↔ along s t z < w + 4 * k := by
      intro z
      rw [wide]
      exact decide_eq_true_iff
    have next : ((j + 1 : Nat) : Int) * k = (j : Int) * k + k := by
      rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    have top : ((j + 1 + 1 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) := by omega
    have top' : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
    have pos : ∀ i : Nat, 0 ≤ (i : Int) * k := fun i => Int.mul_nonneg (by omega) (by omega)
    -- Below the second line every square is its own copy.
    have down : ∀ z, along s t z < w + 4 * k → CopyOf s t w k (j + 1 + 1) z z := by
      intro z h
      refine copy_move.mpr ⟨0, ?_, (still s t z).symm⟩
      unfold Move InStrip
      by_cases g : along s t z < w
      · exact Or.inl ⟨g, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨by omega, h⟩, 0, by omega, by omega⟩)
    -- Above it the copies are those of the walk with one copy less, moved by one strip.
    have up : ∀ z y, w ≤ along s t y → (CopyOf s t w k (j + 1) z y ↔
        CopyOf s t w k (j + 1 + 1) z (plus (jump s t k) y)) := by
      intro z y hy
      rw [copy_move, copy_move]
      constructor
      · rintro ⟨J, move, rfl⟩
        rw [along_moved hs ht] at hy
        refine ⟨k + J, ?_, by rw [jump_jump]⟩
        unfold Move at move ⊢
        rw [top]
        rw [top'] at move
        rcases move with ⟨h, rfl⟩ | ⟨h, i, hi, rfl⟩ | ⟨h, rfl⟩
        · omega
        · refine Or.inr (Or.inl ⟨h, i + 1, by omega, ?_⟩)
          rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega, Int.add_mul, Int.one_mul]
          omega
        · exact Or.inr (Or.inr ⟨h, by omega⟩)
      · rintro ⟨J, move, e⟩
        have ey : y = plus (jump s t (J - k)) z := by
          refine (plus_cancel (v := jump s t k)).mp ?_
          rw [e, jump_jump, show (k : Int) + (J - k) = J by omega]
        refine ⟨J - k, ?_, ey⟩
        have value := along_moved hs ht (J - k) z
        rw [← ey] at value
        unfold Move InStrip at move ⊢
        rw [top] at move
        rw [top']
        rcases move with ⟨h, rfl⟩ | ⟨h, i, hi, rfl⟩ | ⟨h, rfl⟩
        · omega
        · cases i with
          | zero => omega
          | succ i =>
            refine Or.inr (Or.inl ⟨h, i, by omega, ?_⟩)
            rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega, Int.add_mul, Int.one_mul]
            omega
        · exact Or.inr (Or.inr ⟨h, by omega⟩)
    have high : ∀ z y, w + 4 * k ≤ along s t z → CopyOf s t w k (j + 1) z y → w ≤ along s t y := by
      intro z y hz copy
      obtain ⟨J, move, rfl⟩ := copy_move.mp copy
      rw [along_moved hs ht]
      unfold Move InStrip at move
      rw [top'] at move
      have := pos j
      rcases move with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> omega
    have shape : Expand (side s t w) (jump s t k) a (j + 1) = paste (farCut (side s t w) (jump s t k)) a
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) := rfl
    rw [shape]
    refine ⟨?_, u, record.lower ?_, fun z' => ?_, fun out => ?_, fun last i => ?_, fun v hv => ?_, fun f => ?_,
      fun read quiet => ?_, fun read quiet => ?_⟩
    · unfold paste joinState
      rw [nest _ before]
      exact before
    · intro z hz
      cases e : side s t w z with
      | false => rfl
      | true => rw [nest z e] at hz; exact absurd hz.symm Bool.false_ne_true
    · rw [seen_paste record]
      have whole : ∃ y, z' = plus (jump s t k) y :=
        ⟨plus (jump s t (-k)) z', by rw [jump_jump, show (k : Int) + -k = 0 by omega, still]⟩
      by_cases h : along s t z' < w + 4 * k
      · constructor
        · rintro (⟨_, seen⟩ | ⟨g, _⟩)
          · exact ⟨z', down z' h, seen⟩
          · rw [(low z').mpr h] at g
            exact absurd g.symm Bool.false_ne_true
        · rintro ⟨z, copy, seen⟩
          rw [← CopyOf.unique hs ht (down z' h) copy] at seen
          exact Or.inl ⟨(low z').mpr h, seen⟩
      · obtain ⟨y, rfl⟩ := whole
        have hy : w ≤ along s t y := by
          rw [along_moved hs ht] at h
          omega
        have side : farCut (side s t w) (jump s t k) (plus (jump s t k) y) = false := by
          rw [wide]
          exact decide_eq_false h
        rw [side, seen_moved, known.seen]
        constructor
        · rintro (⟨g, _⟩ | ⟨_, z, copy, seen⟩)
          · exact absurd g Bool.false_ne_true
          · exact ⟨z, (up z y hy).mp copy, seen⟩
        · rintro ⟨z, copy, seen⟩
          exact Or.inr ⟨rfl, z, (up z y hy).mpr copy, seen⟩
    · rw [paste_pos record]
      by_cases h : along s t (run n a).pos < w + 4 * k
      · rw [case_yes ((low _).mpr h)]
        exact down _ h
      · rw [case_no fun g => h ((low _).mp g), shifted_run]
        have copy := known.here out
        exact (up _ _ (high _ _ (by omega) copy)).mp copy
    · rcases last with h | h
      · rw [(record.atA (fun i => nest _ (decide_eq_true (h i))) i).1]
        exact down _ (by have := h i; omega)
      · have copies := known.rest (Or.inr h)
        have park : Park (farCut (side s t w) (jump s t k))
            (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) m false := by
          intro i
          rw [shifted_run]
          show farCut _ _ (plus (jump s t k) _) = false
          rw [far_pos]
          exact decide_eq_false (by have := high _ _ (h i) (copies i); omega)
        rw [(record.atB park i).1, shifted_run]
        exact (up _ _ (high _ _ (h i) (copies i))).mp (copies i)
    · rw [list_word, list_word]
      refine congrArg _ (record.lower fun p hp => decide_eq_false ?_)
      rw [wide] at hp
      have : ¬along s t p < w + 4 * k := of_decide_eq_false hp
      omega
    · rw [tally_paste record, tally_moved, known.count, ← tally_plus]
      refine tally_congr fun i _ => ?_
      generalize (run i a).pos = p, (run (i + 1) a).pos = q
      have value := fun J : Int => along_moved hs ht J p
      unfold spread
      rw [top, top']
      dsimp only
      by_cases h : along s t p < w
      · rw [case_yes ((low p).mpr (by omega)), case_yes h, case_yes h,
          case_yes ((low _).mpr (by rw [value]; omega)), Nat.add_zero]
      · by_cases g : along s t p < w + 4 * k
        · rw [case_yes ((low p).mpr g), case_no h, case_no h, case_yes g, case_yes g,
            List.range_succ_eq_map (n := j + 1),
            List.map_cons, List.sum_cons, List.map_map]
          have none : ((0 : Nat) : Int) * k = 0 := by omega
          rw [none, still, still]
          congr 2
          refine List.map_congr_left fun l _ => ?_
          have := pos l
          rw [case_no fun e => ?_]
          · show f (plus _ (plus _ p)) (plus _ (plus _ q)) = f (plus (jump s t (((l + 1 : Nat) : Int) * k)) p) _
            rw [jump_jump, jump_jump, show ((l + 1 : Nat) : Int) = (l : Int) + 1 by omega, Int.add_mul, Int.one_mul,
              show (k : Int) + (l : Int) * k = (l : Int) * k + k by omega]
          · have := (low _).mp e
            rw [jump_jump, value] at this
            omega
        · have := pos j
          rw [case_no fun e => g ((low p).mp e), case_no h, case_no h, case_no g, case_no g, Nat.zero_add,
            case_no fun e => ?_, jump_jump, jump_jump, next, show (k : Int) + (j : Int) * k = (j : Int) * k + k by omega]
          have := (low _).mp e
          rw [jump_jump, value] at this
          omega
    · refine record.edges.front read fun e out => quiet e ?_
      have : ¬along s t e.src < w + 4 * k := fun h => absurd (out.1.symm.trans ((low _).mpr h)) Bool.false_ne_true
      omega
    · rw [top] at quiet ⊢
      have := pos (j + 1)
      rw [record.edges.rear read fun e ins => quiet e (by have := (low _).mp ins.1; omega), moved_filter,
        known.high _ fun e h => quiet _ ?_, List.map_map, top']
      · have both : ∀ e, arrow (jump s t k) (arrow (jump s t ((j : Int) * k)) e) =
            arrow (jump s t (((j + 1 : Nat) : Int) * k)) e := fun e => by
          rw [arrow_jump, next, show (k : Int) + (j : Int) * k = (j : Int) * k + k by omega]
        simp only [both]
        exact List.map_congr_left fun e _ => both e
      · rw [top'] at h
        show along s t (plus (jump s t k) e.src) < _
        rw [along_moved hs ht]
        omega

/-- Every time at which the two lines have the same list has a time in the new walk. -/
theorem match_copies {S : List Square} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {w : Int} {k : Nat}
    (below : 0 < w) (free : EmptyAlong S s t w k) {n : Nat} (fixed : Fixed (side s t w) (jump s t k) (start S) n)
    (m : Nat) : ∃ u, Match s t w k m (start S) (start (copiesAlong S s t w k m)) n u := by
  have before := start_below (s := s) (t := t) below S
  cases m with
  | zero =>
    rw [← pull_copies hs ht S w k below free]
    exact match_none hs ht before fixed
  | succ j =>
    rw [← expand_copies hs ht S w k below free j]
    obtain ⟨_, u, _, known⟩ := match_more hs ht before fixed j
    exact ⟨u, known⟩

/-- The new walk visits the copies of the visited squares and no other squares. -/
theorem visited_copies {S : List Square} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {w : Int}
    {k : Nat} (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
    (m : Nat) (z' : Square) : (∃ n, (run n (start (copiesAlong S s t w k m))).pos = z') ↔
      ∃ z, CopyOf s t w k m z z' ∧ ∃ n, (run n (start S)).pos = z := by
  obtain ⟨n, fixed, last⟩ := list_facts hs ht below same
  have last : (∀ i, along s t (run (n + i) (start S)).pos < w) ∨
      ∀ i, w + 4 * k ≤ along s t (run (n + i) (start S)).pos := by
    rw [far_side hs ht] at last
    rcases last with h | h
    · exact Or.inl fun i => of_decide_eq_true (h i)
    · exact Or.inr fun i => by have := of_decide_eq_false (h i); omega
  obtain ⟨u, known⟩ := match_copies hs ht below free fixed m
  constructor
  · rintro ⟨i, e⟩
    by_cases h : i < u
    · obtain ⟨z, copy, j, _, g⟩ := (known.seen z').mp ⟨i, h, e⟩
      exact ⟨z, copy, j, g⟩
    · have := known.rest last (i - u)
      rw [show u + (i - u) = i by omega, e] at this
      exact ⟨_, this, _, rfl⟩
  · rintro ⟨z, copy, i, e⟩
    by_cases h : i < n
    · obtain ⟨j, _, g⟩ := (known.seen z').mpr ⟨z, copy, i, h, e⟩
      exact ⟨j, g⟩
    · have there := known.rest last (i - n)
      have out : ¬InStrip s t w k (run (n + (i - n)) (start S)).pos := by
        unfold InStrip
        rcases last with g | g <;> have := g (i - n) <;> omega
      rw [show n + (i - n) = i by omega, e] at there out
      exact ⟨u + (i - n), CopyOf.one out there copy⟩

/-! ## The moment when the start is complete -/

theorem new_iff {S : List Square} {N : Nat} (all : Complete S N) (z : Square) :
    New S z ↔ z ∉ S ∧ ¬Seen (start S) N z ∧ ∃ n, (run n (start S)).pos = z := by
  constructor
  · rintro ⟨out, n, first, old⟩
    refine ⟨out, ?_, n, first.1⟩
    rintro ⟨i, hi, e⟩
    obtain ⟨y, hy, never⟩ := all.2 i hi
    obtain ⟨m, hm, g⟩ := old y hy
    have : ¬i < n := fun h => first.2 i h e
    exact never m (by omega) g.1
  · rintro ⟨out, late, n, e⟩
    obtain ⟨i, first⟩ := first_exists e
    refine ⟨out, i, first, fun y hy => ?_⟩
    obtain ⟨j, hj, g⟩ := all.1 y hy
    obtain ⟨m, hm⟩ := first_exists g
    have less : m ≤ j := Nat.le_of_not_lt fun h => hm.2 j h g
    have after : N ≤ i := Nat.le_of_not_lt fun h => late ⟨i, h, first.1⟩
    have : m ≠ i := by
      rintro rfl
      exact out (by rw [← first.1, hm.1]; exact hy)
    exact ⟨m, by omega, hm⟩

/-- At this moment the ant is not in an empty strip. -/
theorem complete_out {S : List Square} {N : Nat} (all : Complete S N) {s t w : Int} {k : Nat} (below : 0 < w)
    (free : EmptyAlong S s t w k) : ¬InStrip s t w k (run N (start S)).pos := by
  cases N with
  | zero =>
    show ¬(w ≤ s * 0 + t * 0 ∧ _)
    omega
  | succ N =>
    obtain ⟨y, hy, never⟩ := all.2 N (Nat.lt_succ_self N)
    obtain ⟨i, hi, e⟩ := all.1 y hy
    have : i = N + 1 := by
      have : ¬i ≤ N := fun h => never i h e
      omega
    rw [← this, e]
    exact free y hy

theorem complete_copies {S : List Square} {N : Nat} (all : Complete S N) {s t : Int} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) {w : Int} {k : Nat} (below : 0 < w) (free : EmptyAlong S s t w k) {m u : Nat}
    (known : Match s t w k m (start S) (start (copiesAlong S s t w k m)) N u) :
    Complete (copiesAlong S s t w k m) u := by
  constructor
  · intro y' hy'
    obtain ⟨y, hy, copy⟩ := (mem_copies free m y').mp hy'
    obtain ⟨n, hn, e⟩ := all.1 y hy
    by_cases h : n < N
    · obtain ⟨i, hi, g⟩ := (known.seen y').mpr ⟨y, copy, n, h, e⟩
      exact ⟨i, by omega, g⟩
    · have : n = N := by omega
      subst this
      have there := known.here (complete_out all below free)
      rw [e] at there
      exact ⟨u, Nat.le_refl u, CopyOf.one (free y hy) there copy⟩
  · intro i hi
    cases N with
    | zero =>
      obtain ⟨_, _, j, hj, _⟩ := (known.seen _).mp ⟨i, hi, rfl⟩
      omega
    | succ N =>
      obtain ⟨y, hy, never⟩ := all.2 N (Nat.lt_succ_self N)
      refine ⟨_, (mem_copies free m _).mpr ⟨y, hy, Or.inl ⟨free y hy, rfl⟩⟩, fun j hj e => ?_⟩
      obtain ⟨x, copy, l, hl, g⟩ := (known.seen _).mp ⟨j, by omega, e⟩
      have : x = y := CopyOf.unique hs ht copy (Or.inl ⟨free y hy, rfl⟩)
      exact never l (by omega) (g.trans this)

/-- If two lines have equal finite lists and have been crossed equally often, their lists are equal so far. -/
theorem lists_now {a : World} {s t w w' : Int} (same : SameListAlong a s t w w') {N : Nat}
    (even : (crossingsAlong a s t w N).length = (crossingsAlong a s t w' N).length) :
    crossingsAlong a s t w N = crossingsAlong a s t w' N := by
  obtain ⟨n, h⟩ := same
  have front : ∀ v d, ∃ R, crossingsAlong a s t v (N + d) = crossingsAlong a s t v N ++ R := by
    intro v d
    induction d with
    | zero => exact ⟨[], (List.append_nil _).symm⟩
    | succ d ih =>
      obtain ⟨R, e⟩ := ih
      exact ⟨_, by rw [← Nat.add_assoc, list_succ, e, List.append_assoc]⟩
  obtain ⟨A, hA⟩ := front w n
  obtain ⟨B, hB⟩ := front w' n
  have := h (N + n) (by omega)
  rw [hA, hB] at this
  exact (List.append_inj (this.1.trans (this.2.2.trans this.2.1.symm)) even).1

theorem shift_low {s t w j : Int} {y : Square} (h : along s t y < w) : shiftAlong s t w j y = y := by
  unfold shiftAlong
  rw [case_no (by omega)]

theorem shift_high {s t w j : Int} {y : Square} (h : w ≤ along s t y) :
    shiftAlong s t w j y = plus (jump s t j) y := by
  unfold shiftAlong
  rw [case_yes h, plus_turn]
  rfl

/-- The copy of `z` in a start with two rows. -/
theorem in_rows (s t : Int) (z : Square) (j : Int) : plus z (2 * s * j, 2 * t * j) = plus (jump s t j) z :=
  plus_turn _ _

public section

/-- **New squares of a changed start.** Take a strip as in `strip_along`. Let the ant have visited all squares of the
start for the first time after `N` steps, and let the two lines have been crossed equally often by then. Then
for every number `m` of copies, 0 included, the ant visits all squares of the changed start, and the new
squares of the changed start are exactly the copies of the new squares of the old one. -/
theorem fresh (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (N : Nat)
    (all : Complete S N) (even : (crossingsAlong (start S) s t w N).length =
      (crossingsAlong (start S) s t (w + 4 * k) N).length) (m : Nat) :
    (∃ M, Complete (copiesAlong S s t w k m) M) ∧
      ∀ z', New (copiesAlong S s t w k m) z' ↔ ∃ z, New S z ∧ CopyOf s t w k m z z' := by
  have fixed := fixed_of_list hs ht (lists_now same even)
  obtain ⟨u, known⟩ := match_copies hs ht below free fixed m
  have all' := complete_copies all hs ht below free known
  refine ⟨⟨u, all'⟩, fun z' => ?_⟩
  rw [new_iff all', visited_copies hs ht below free same, mem_copies free, known.seen]
  constructor
  · rintro ⟨out, late, z, copy, visited⟩
    exact ⟨z, (new_iff all z).mpr ⟨fun h => out ⟨z, h, copy⟩, fun h => late ⟨z, copy, h⟩, visited⟩, copy⟩
  · rintro ⟨z, new, copy⟩
    obtain ⟨out, late, visited⟩ := (new_iff all z).mp new
    refine ⟨?_, ?_, z, copy, visited⟩
    · rintro ⟨y, hy, copy'⟩
      rw [CopyOf.unique hs ht copy' copy] at hy
      exact out hy
    · rintro ⟨y, copy', seen⟩
      rw [CopyOf.unique hs ht copy' copy] at seen
      exact late seen

/-- Without the condition on the moment `N` less is true, but this is enough to go through all cases: every new
square of the changed start is a copy of a square that the old walk visits and that is not in the start. -/
theorem fresh_covers (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m : Nat)
    (z' : Square) (new : New (copiesAlong S s t w k m) z') :
    ∃ z, z ∉ S ∧ (∃ n, (run n (start S)).pos = z) ∧ CopyOf s t w k m z z' := by
  obtain ⟨out, n, first, _⟩ := new
  obtain ⟨z, copy, visited⟩ := (visited_copies hs ht below free same m z').mp ⟨n, first.1⟩
  exact ⟨z, fun h => out ((mem_copies free m z').mpr ⟨z, h, copy⟩), visited, copy⟩

/-! ## The new starts -/

/-- A new square outside of the strip: the new start is the old one with this square, and the same copies. -/
theorem copy_outside (S : List Square) (s t w : Int) (k m : Nat) (z z' : Square) (out : ¬InStrip s t w k z)
    (copy : CopyOf s t w k m z z') :
    copiesAlong S s t w k m ++ [z'] = copiesAlong (S ++ [z]) s t w k m := by
  rcases copy with ⟨_, rfl⟩ | ⟨h, _⟩
  · rw [copies_add]
  · exact absurd h out

/-- A new square inside of the strip: the new start has two rows, `i` copies before the square and `l` behind it,
one less than `m` together. -/
theorem copy_inside (S : List Square) (s t w : Int) (k m : Nat) (z z' : Square) (ins : InStrip s t w k z)
    (copy : CopyOf s t w k m z z') :
    ∃ i l : Nat, i + l + 1 = m ∧ copiesAlong S s t w k m ++ [z'] = twoRows S z s t w k i l := by
  rcases copy with ⟨h, _⟩ | ⟨_, j, hj, rfl⟩
  · exact absurd ins h
  · refine ⟨j, m - 1 - j, by omega, ?_⟩
    unfold copiesAlong twoRows
    rw [show (m : Int) - 1 = (j : Int) + ((m - 1 - j : Nat) : Int) by omega]

/-- **The rule for a family with further squares.** Let a property of starts hold, for all numbers of copies, for
the starts with one new square outside of the strip, and, for all lengths of the two rows, for the starts with one
new square inside of the strip. Then it holds for every changed start with a new square. -/
theorem fresh_rule (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (N : Nat)
    (all : Complete S N) (even : (crossingsAlong (start S) s t w N).length =
      (crossingsAlong (start S) s t (w + 4 * k) N).length) (Good : List Square → Prop)
    (outside : ∀ z, New S z → ¬InStrip s t w k z → ∀ m, Good (copiesAlong (S ++ [z]) s t w k m))
    (inside : ∀ z, New S z → InStrip s t w k z → ∀ i l, Good (twoRows S z s t w k i l)) (m : Nat)
    (z' : Square) (new : New (copiesAlong S s t w k m) z') : Good (copiesAlong S s t w k m ++ [z']) := by
  obtain ⟨z, old, copy⟩ := ((fresh S s t hs ht w k below free same N all even m).2 z').mp new
  by_cases ins : InStrip s t w k z
  · obtain ⟨i, l, _, e⟩ := copy_inside S s t w k m z z' ins copy
    rw [e]
    exact inside z old ins i l
  · rw [copy_outside S s t w k m z z' ins copy]
    exact outside z old ins m

/-! ## Each row is a strip of its own -/

theorem twoRows_none (S : List Square) (z : Square) (s t w : Int) (k : Nat) :
    twoRows S z s t w k 0 0 = S ++ [z] := by
  unfold twoRows
  have same : shiftAlong s t w ((((0 : Nat) : Int) + ((0 : Nat) : Int)) * k) = id := by
    funext y
    unfold shiftAlong plus
    simp
  rw [same, List.map_id]
  unfold plus
  simp

/-- The row before the square is the empty strip `w, …, w + 4k - 1` of the start with one copy in this row, and the
other lengths of the row are copies of it. -/
theorem row_before (S : List Square) (z : Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k l : Nat) (free : EmptyAlong S s t w k) (ins : InStrip s t w k z) :
    EmptyAlong (twoRows S z s t w k 1 l) s t w k ∧
      ∀ i, twoRows S z s t w k i l = copiesAlong (twoRows S z s t w k 1 l) s t w k i := by
  have pos : 0 ≤ (l : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have one : (((1 : Nat) : Int) + l) * k = k + (l : Int) * k := by rw [Int.add_mul]; omega
  constructor
  · intro y' hy'
    unfold twoRows at hy'
    rw [one] at hy'
    rcases List.mem_append.mp hy' with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      have := free y hy
      by_cases low : along s t y < w
      · rw [shift_low low]
        omega
      · rw [shift_high (by omega), along_moved hs ht]
        omega
    · rw [List.mem_singleton.mp h, in_rows, along_moved hs ht]
      have := ins.1
      omega
  · intro i
    have two : ((i : Int) + l) * k = (i : Int) * k + (l : Int) * k := Int.add_mul _ _ _
    have less : ((i : Int) - 1) * k = (i : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
    unfold twoRows
    rw [copies_add, one, two, less]
    unfold copiesAlong
    rw [List.map_map, less]
    refine congr (congrArg _ (List.map_congr_left fun y hy => ?_)) (congrArg (fun q => [q]) ?_)
    · show _ = shiftAlong s t w _ (shiftAlong s t w _ y)
      by_cases low : along s t y < w
      · rw [shift_low low, shift_low low, shift_low low]
      · rw [shift_high (y := y) (by omega), shift_high (y := y) (by omega),
          shift_high (by rw [along_moved hs ht]; omega), jump_jump]
        congr 2
        omega
    · rw [in_rows, in_rows, shift_high (by rw [along_moved hs ht]; have := ins.1; omega), jump_jump]
      congr 2
      omega

/-- The row behind the square is the empty strip that begins at `w + 4k(i + 1)`. -/
theorem row_behind (S : List Square) (z : Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k i : Nat) (free : EmptyAlong S s t w k) (ins : InStrip s t w k z) :
    EmptyAlong (twoRows S z s t w k i 1) s t (w + 4 * (((i : Int) + 1) * k)) k ∧
      ∀ l, twoRows S z s t w k i l =
        copiesAlong (twoRows S z s t w k i 1) s t (w + 4 * (((i : Int) + 1) * k)) k l := by
  have pos : 0 ≤ (i : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have one : ((i : Int) + ((1 : Nat) : Int)) * k = (i : Int) * k + k := by rw [Int.add_mul]; omega
  have line : ((i : Int) + 1) * k = (i : Int) * k + k := by rw [Int.add_mul, Int.one_mul]
  rw [line]
  have low' : along s t (plus (jump s t ((i : Int) * k)) z) < w + 4 * ((i : Int) * k + k) := by
    rw [along_moved hs ht]
    have := ins.2
    omega
  constructor
  · intro y' hy'
    unfold twoRows at hy'
    rw [one] at hy'
    rcases List.mem_append.mp hy' with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      have := free y hy
      by_cases low : along s t y < w
      · rw [shift_low low]
        omega
      · rw [shift_high (by omega), along_moved hs ht]
        omega
    · rw [List.mem_singleton.mp h, in_rows]
      omega
  · intro l
    have two : ((i : Int) + l) * k = (i : Int) * k + (l : Int) * k := Int.add_mul _ _ _
    have less : ((l : Int) - 1) * k = (l : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
    unfold twoRows
    rw [copies_add, one, two]
    unfold copiesAlong
    rw [List.map_map, less]
    refine congr (congrArg _ (List.map_congr_left fun y hy => ?_)) (congrArg (fun q => [q]) ?_)
    · show _ = shiftAlong s t _ _ (shiftAlong s t w _ y)
      have := free y hy
      by_cases low : along s t y < w
      · rw [shift_low low, shift_low low, shift_low (by omega)]
      · rw [shift_high (y := y) (by omega), shift_high (y := y) (by omega),
          shift_high (by rw [along_moved hs ht]; omega), jump_jump]
        congr 2
        omega
    · rw [in_rows, shift_low low']

end

/-! ## Two strips of the same axis -/

theorem list_const {b : World} {s t v : Int} {u : Nat}
    (stay : ∀ i, side s t v (run (u + i) b).pos = side s t v (run u b).pos) (i : Nat) :
    crossingsAlong b s t v (u + i) = crossingsAlong b s t v u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have none : ¬CrossesAlong b s t v (u + i) := by
      have h : side s t v (run (u + i) b).pos = side s t v (run (u + i + 1) b).pos :=
        (stay i).trans (stay (i + 1)).symm
      exact fun c => c (decide_eq_decide.mp h)
    rw [← Nat.add_assoc, list_succ, case_no none, List.append_nil, ih]

public section

/-- **The lines below keep their lists.** When a strip is taken out or repeated, two lines on the side of the ant
that had equal finite lists have equal finite lists again. If all lines had been crossed equally often, in pairs,
when the last square of the start was visited for the first time, this is so again as well. -/
theorem lists_below (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m : Nat)
    (v v' : Int) (hv : v ≤ w) (hv' : v' ≤ w) (equal : SameListAlong (start S) s t v v') :
    SameListAlong (start (copiesAlong S s t w k m)) s t v v' ∧
      ∀ N, Complete S N → (crossingsAlong (start S) s t w N).length =
          (crossingsAlong (start S) s t (w + 4 * k) N).length →
        (crossingsAlong (start S) s t v N).length = (crossingsAlong (start S) s t v' N).length →
          ∃ M, Complete (copiesAlong S s t w k m) M ∧
            (crossingsAlong (start (copiesAlong S s t w k m)) s t v M).length =
              (crossingsAlong (start (copiesAlong S s t w k m)) s t v' M).length := by
  constructor
  · obtain ⟨n₁, h⟩ := same
    obtain ⟨n₂, g⟩ := equal
    -- A time after which nothing is crossed any more.
    have h' : ∀ m, n₁ + n₂ ≤ m → crossingsAlong (start S) s t w m = crossingsAlong (start S) s t w (n₁ + n₂) ∧
        crossingsAlong (start S) s t (w + 4 * k) m = crossingsAlong (start S) s t (w + 4 * k) (n₁ + n₂) :=
      fun m hm => ⟨(h m (by omega)).1.trans (h _ (by omega)).1.symm,
        (h m (by omega)).2.1.trans (h _ (by omega)).2.1.symm⟩
    have now : crossingsAlong (start S) s t w (n₁ + n₂) = crossingsAlong (start S) s t (w + 4 * k) (n₁ + n₂) := by
      have := h (n₁ + n₂) (by omega)
      rw [this.1, this.2.1, this.2.2]
    have fixed := fixed_of_list hs ht now
    have last := last_side (start_below below S) (side_nest hs ht w k) fixed
      (side_stays fun m hm => (h' m hm).1) (by rw [far_side hs ht]; exact side_stays fun m hm => (h' m hm).2)
    have last : (∀ i, along s t (run (n₁ + n₂ + i) (start S)).pos < w) ∨
        ∀ i, w + 4 * k ≤ along s t (run (n₁ + n₂ + i) (start S)).pos := by
      rw [far_side hs ht] at last
      rcases last with h | h
      · exact Or.inl fun i => of_decide_eq_true (h i)
      · exact Or.inr fun i => by have := of_decide_eq_false (h i); omega
    obtain ⟨u, known⟩ := match_copies hs ht below free fixed m
    -- So the new walk does not cross the lower lines either.
    have done : ∀ x, x ≤ w → (∀ m, n₁ + n₂ ≤ m →
        crossingsAlong (start S) s t x m = crossingsAlong (start S) s t x (n₁ + n₂)) → ∀ n, u ≤ n →
          crossingsAlong (start (copiesAlong S s t w k m)) s t x n =
            crossingsAlong (start (copiesAlong S s t w k m)) s t x u := by
      intro x hx quiet n hn
      have stay := side_stays quiet
      have place : ∀ i, side s t x (run (u + i) (start (copiesAlong S s t w k m))).pos =
          side s t x (run (n₁ + n₂ + i) (start S)).pos := by
        intro i
        obtain ⟨J, move, e⟩ := copy_move.mp (known.rest last i)
        rw [e]
        unfold Move InStrip at move
        rcases last with h | h
        · have := h i
          rcases move with ⟨_, rfl⟩ | ⟨g, _⟩ | ⟨g, _⟩
          · rw [still]
          · omega
          · omega
        · have := h i
          rcases move with ⟨g, _⟩ | ⟨g, _⟩ | ⟨g, rfl⟩
          · omega
          · omega
          · have pos : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
            unfold side
            rw [along_moved hs ht, Int.sub_mul, Int.one_mul]
            exact decide_eq_decide.mpr (by omega)
      have := list_const (fun i => (place i).trans ((stay i).trans (place 0).symm)) (n - u)
      rwa [show u + (n - u) = n by omega] at this
    have quiet : ∀ m, n₁ + n₂ ≤ m →
        crossingsAlong (start S) s t v m = crossingsAlong (start S) s t v (n₁ + n₂) ∧
        crossingsAlong (start S) s t v' m = crossingsAlong (start S) s t v' (n₁ + n₂) :=
      fun m hm => ⟨(g m (by omega)).1.trans (g _ (by omega)).1.symm,
        (g m (by omega)).2.1.trans (g _ (by omega)).2.1.symm⟩
    refine ⟨u, fun n hn => ⟨done v hv (fun m hm => (quiet m hm).1) n hn, done v' hv' (fun m hm => (quiet m hm).2) n hn,
      ?_⟩⟩
    have := g (n₁ + n₂) (by omega)
    rw [known.lines v hv, known.lines v' hv', this.1, this.2.1, this.2.2]
  · intro N all even even'
    obtain ⟨u, known⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same even)) m
    exact ⟨u, complete_copies all hs ht below free known, by rw [known.lines v hv, known.lines v' hv', even']⟩

/-- An empty strip stays empty when a strip above it is taken out or repeated. -/
theorem empty_below (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (v w : Int)
    (j k m : Nat) (order : v + 4 * j ≤ w) (free' : EmptyAlong S s t v j) (free : EmptyAlong S s t w k) :
    EmptyAlong (copiesAlong S s t w k m) s t v j := by
  intro y' hy'
  obtain ⟨y, hy, copy⟩ := (mem_copies free m y').mp hy'
  obtain ⟨J, move, rfl⟩ := copy_move.mp copy
  have := free' y hy
  have pos : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have out := free y hy
  unfold Move InStrip at move
  rw [along_moved hs ht]
  rcases move with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
  · omega
  · exact absurd h out
  · rw [Int.sub_mul, Int.one_mul]
    omega

/-- **Two strips.** Let a start have two strips of the same axis on the same side of the ant, `v` in front of `w`, and
let each satisfy the conditions of `fresh`. Only the walk from this one start is asked. Then for all numbers `i`
and `l` of copies the changed start has the same end as the old one, and its new squares are the copies of the
copies of the new squares of the old one. -/
theorem two_strips (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (v w : Int) (j k : Nat)
    (below : 0 < v) (order : v + 4 * j ≤ w) (free' : EmptyAlong S s t v j) (free : EmptyAlong S s t w k)
    (same' : SameListAlong (start S) s t v (v + 4 * j)) (same : SameListAlong (start S) s t w (w + 4 * k)) (N : Nat)
    (all : Complete S N)
    (even' : (crossingsAlong (start S) s t v N).length = (crossingsAlong (start S) s t (v + 4 * j) N).length)
    (even : (crossingsAlong (start S) s t w N).length = (crossingsAlong (start S) s t (w + 4 * k) N).length)
    (i l : Nat) :
    (Highway (start (copiesAlong (copiesAlong S s t w k l) s t v j i)) ↔ Highway (start S)) ∧
      ∀ z', New (copiesAlong (copiesAlong S s t w k l) s t v j i) z' ↔
        ∃ z y, New S z ∧ CopyOf s t w k l z y ∧ CopyOf s t v j i y z' := by
  have below' : 0 < w := by omega
  obtain ⟨list, time⟩ := lists_below S s t hs ht w k below' free same l v (v + 4 * j) (by omega) order same'
  obtain ⟨M, all', even''⟩ := time N all even even'
  have empty := empty_below S s t hs ht v w j k l order free' free
  have first := fresh S s t hs ht w k below' free same N all even l
  have second := fresh _ s t hs ht v j below empty list M all' even'' i
  refine ⟨(strip_along _ s t hs ht v j below empty list i).trans (strip_along S s t hs ht w k below' free same l),
    fun z' => ?_⟩
  rw [second.2]
  constructor
  · rintro ⟨y, new, copy⟩
    obtain ⟨z, new, copy'⟩ := (first.2 y).mp new
    exact ⟨z, y, new, copy', copy⟩
  · rintro ⟨z, y, new, copy', copy⟩
    exact ⟨y, (first.2 y).mpr ⟨z, new, copy'⟩, copy⟩

/-- The same line, counted from the other side. -/
theorem list_flip (a : World) (s t v : Int) (n : Nat) : crossingsAlong a (-s) (-t) v n =
    (crossingsAlong a s t (1 - v) n).map fun e => (e.1, -e.2) := by
  have value : ∀ z, along (-s) (-t) z = -along s t z := by
    intro z
    unfold along
    rw [Int.neg_mul, Int.neg_mul]
    omega
  have other : ∀ z, along (-s) (- -t) z = -along s (-t) z := by
    intro z
    unfold along
    rw [Int.neg_neg, Int.neg_mul, Int.neg_mul]
    omega
  have cross : ∀ i, CrossesAlong a (-s) (-t) v i ↔ CrossesAlong a s t (1 - v) i := by
    intro i
    unfold CrossesAlong
    rw [value, value]
    omega
  unfold crossingsAlong
  rw [List.map_map, List.filter_congr fun i _ => decide_eq_decide.mpr (cross i)]
  exact List.map_congr_left fun i _ => Prod.ext rfl (other _)

theorem flip_same (a : World) (s t v v' : Int) :
    SameListAlong a (-s) (-t) v v' ↔ SameListAlong a s t (1 - v) (1 - v') := by
  have inj : Function.Injective fun e : Fin 4 × Int => (e.1, -e.2) := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (by simp only at h2; omega)
  have cancel : ∀ {L R : List (Fin 4 × Int)},
      (L.map fun e => (e.1, -e.2)) = R.map (fun e => (e.1, -e.2)) ↔ L = R :=
    fun {_ _} => ⟨fun h => List.map_inj_right (fun _ _ g => inj g) |>.mp h, fun h => by rw [h]⟩
  unfold SameListAlong
  simp only [list_flip, cancel]

/-- **Two strips on the two sides of the ant.** The same as `two_strips` for a strip `w` above the ant and a strip `v`
below it, both of the same axis. The second one is counted with the other signs. -/
theorem two_strips_apart (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (v w : Int)
    (j k : Nat) (below' : 0 < v) (below : 0 < w) (free' : EmptyAlong S (-s) (-t) v j) (free : EmptyAlong S s t w k)
    (same' : SameListAlong (start S) (-s) (-t) v (v + 4 * j)) (same : SameListAlong (start S) s t w (w + 4 * k))
    (N : Nat) (all : Complete S N) (even' : (crossingsAlong (start S) (-s) (-t) v N).length =
      (crossingsAlong (start S) (-s) (-t) (v + 4 * j) N).length)
    (even : (crossingsAlong (start S) s t w N).length = (crossingsAlong (start S) s t (w + 4 * k) N).length)
    (i l : Nat) :
    (Highway (start (copiesAlong (copiesAlong S s t w k l) (-s) (-t) v j i)) ↔ Highway (start S)) ∧
      ∀ z', New (copiesAlong (copiesAlong S s t w k l) (-s) (-t) v j i) z' ↔
        ∃ z y, New S z ∧ CopyOf s t w k l z y ∧ CopyOf (-s) (-t) v j i y z' := by
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have ht' : -t = 1 ∨ -t = -1 := by omega
  obtain ⟨list, time⟩ := lists_below S s t hs ht w k below free same l (1 - v) (1 - (v + 4 * j)) (by omega) (by omega)
    ((flip_same _ s t v _).mp same')
  have size : ∀ (a : World) (x : Int) (n : Nat),
      (crossingsAlong a (-s) (-t) x n).length = (crossingsAlong a s t (1 - x) n).length := by
    intro a x n
    rw [list_flip, List.length_map]
  rw [size, size] at even'
  obtain ⟨M, all', even''⟩ := time N all even even'
  rw [← size, ← size] at even''
  have list := (flip_same _ s t v _).mpr list
  have empty : EmptyAlong (copiesAlong S s t w k l) (-s) (-t) v j := by
    intro y' hy'
    obtain ⟨y, hy, copy⟩ := (mem_copies free l y').mp hy'
    obtain ⟨J, move, rfl⟩ := copy_move.mp copy
    have out' := free' y hy
    have out := free y hy
    have value : ∀ z, along (-s) (-t) z = -along s t z := by
      intro z
      unfold along
      rw [Int.neg_mul, Int.neg_mul]
      omega
    have pos : 0 ≤ (l : Int) * k := Int.mul_nonneg (by omega) (by omega)
    rw [value] at out' ⊢
    unfold Move InStrip at move
    rw [along_moved hs ht]
    rcases move with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
    · omega
    · exact absurd h out
    · rw [Int.sub_mul, Int.one_mul]
      omega
  have first := fresh S s t hs ht w k below free same N all even l
  have second := fresh _ (-s) (-t) hs' ht' v j below' empty list M all' even'' i
  refine ⟨(strip_along _ (-s) (-t) hs' ht' v j below' empty list i).trans
    (strip_along S s t hs ht w k below free same l), fun z' => ?_⟩
  rw [second.2]
  constructor
  · rintro ⟨y, new, copy⟩
    obtain ⟨z, new, copy'⟩ := (first.2 y).mp new
    exact ⟨z, y, new, copy', copy⟩
  · rintro ⟨z, y, new, copy', copy⟩
    exact ⟨y, (first.2 y).mpr ⟨z, new, copy'⟩, copy⟩

/-- **The family with two rows.** All starts `twoRows S z s t w k i l` come from the one with a single copy in each
row, by changing its two empty strips `w, …, w + 4k - 1` and `w + 8k, …, w + 12k - 1`. So `two_strips` for this
start decides them all. -/
theorem rows_from_one (S : List Square) (z : Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (w : Int) (k : Nat) (free : EmptyAlong S s t w k) (ins : InStrip s t w k z) :
    EmptyAlong (twoRows S z s t w k 1 1) s t w k ∧ EmptyAlong (twoRows S z s t w k 1 1) s t (w + 8 * k) k ∧
      ∀ i l, twoRows S z s t w k i l =
        copiesAlong (copiesAlong (twoRows S z s t w k 1 1) s t (w + 8 * k) k l) s t w k i := by
  have line : w + 4 * ((((1 : Nat) : Int) + 1) * k) = w + 8 * k := by omega
  obtain ⟨empty, rows⟩ := row_behind S z s t hs ht w k 1 free ins
  rw [line] at empty rows
  refine ⟨(row_before S z s t hs ht w k 1 free ins).1, empty, fun i l => ?_⟩
  rw [(row_before S z s t hs ht w k l free ins).2 i, rows l]

end

end AntSurgery
