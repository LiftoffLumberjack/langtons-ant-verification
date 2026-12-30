module

public import AntSurgery.CutProof
import AntSurgery.Walk
import AntSurgery.Records
import AntSurgery.Period

/-!
# The strip lemma on all sides

Lemma `strip` of the section "Lines and crossing lists" for both axes, and with the ant on either side of
the strip. Two signs `s, t` name the axis and its direction: `s x + t y` is `x + y`, `x - y` or one of
them with the other sign. In this direction the ant always starts below the strip, and the other side
moves. For the signs `-1, -1` this is a strip of the axis `x + y` with the ant above it.

The proof puts the two halves of the walk together with `stitch`, `stretch` and `remove_strip` of the file
`CutProof` by the Codex agent; its shape follows the files `Records` and `Strip` by the same agent.
-/

namespace AntSurgery

open Walk CutProof

public section

/-! ## The statement -/

/-- The value of a square along an axis with a direction. The signs `s, t` are 1 or -1:
`1, 1` is `x + y`, `1, -1` is `x - y`, and `-1, -1` and `-1, 1` count the same axes backwards. -/
@[expose] def along (s t : Int) (z : Square) : Int := s * z.1 + t * z.2

/-- Step `n` crosses the line `w`: it goes from a value `≤ w - 1` to a value `≥ w` or back. -/
@[expose] def CrossesAlong (a : World) (s t w : Int) (n : Nat) : Prop :=
  ¬(along s t (run n a).pos < w ↔ along s t (run (n + 1) a).pos < w)

instance (a : World) (s t w : Int) (n : Nat) : Decidable (CrossesAlong a s t w n) :=
  inferInstanceAs (Decidable (¬ _))

/-- The crossing list of the line `w` in the first `n` steps. An entry records the heading of the crossing
and the value of the square left along the other axis. -/
@[expose] def crossingsAlong (a : World) (s t w : Int) (n : Nat) : List (Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (CrossesAlong a s t w i)).map fun i =>
    ((run (i + 1) a).dir, along s (-t) (run i a).pos)

/-- The lists of the lines `w` and `w'` are finite and equal. -/
@[expose] def SameListAlong (a : World) (s t w w' : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → crossingsAlong a s t w n = crossingsAlong a s t w N ∧
    crossingsAlong a s t w' n = crossingsAlong a s t w' N ∧
      crossingsAlong a s t w N = crossingsAlong a s t w' N

/-- The strip of the values `w, …, w + 4k - 1` contains no black square of the start. -/
@[expose] def EmptyAlong (S : List Square) (s t w : Int) (k : Nat) : Prop :=
  ∀ z ∈ S, ¬(w ≤ along s t z ∧ along s t z < w + 4 * k)

/-- Every square with a value `≥ w` moves by `j (2s, 2t)`, which adds `4j` to its value. -/
@[expose] def shiftAlong (s t w j : Int) (z : Square) : Square :=
  if w ≤ along s t z then plus z (2 * s * j, 2 * t * j) else z

/-- The start with `m` copies of the strip instead of one. For `m = 0` the strip is taken out. -/
@[expose] def copiesAlong (S : List Square) (s t w : Int) (k m : Nat) : List Square :=
  S.map (shiftAlong s t w (((m : Int) - 1) * k))

end

@[expose] public section

namespace Sides

/-! ## Values and moves -/

/-- The move by `j` periods. -/
def jump (s t j : Int) : Square := (2 * s * j, 2 * t * j)

/-- The part of the grid below the line `w`. -/
def side (s t w : Int) : Region := fun p => decide (along s t p < w)

theorem along_plus (s t : Int) (p q : Square) : along s t (plus p q) = along s t p + along s t q := by
  unfold along plus
  simp only [Int.mul_add]
  omega

theorem along_jump {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (j : Int) :
    along s t (jump s t j) = 4 * j := by
  unfold along jump
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp only <;> omega

theorem opp_jump (s t j : Int) : opp (jump s t j) = jump s t (-j) := by
  unfold opp jump
  simp only [Int.mul_neg]

theorem jump_jump (s t i j : Int) (p : Square) :
    plus (jump s t i) (plus (jump s t j) p) = plus (jump s t (i + j)) p := by
  unfold jump plus
  simp only [Int.mul_add]
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem along_moved {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (j : Int) (p : Square) :
    along s t (plus (jump s t j) p) = along s t p + 4 * j := by
  rw [along_plus, along_jump hs ht]
  omega

theorem far_side {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat) :
    farCut (side s t w) (jump s t k) = side s t (w + 4 * k) := by
  funext p
  unfold farCut side
  rw [opp_jump, along_moved hs ht]
  exact decide_eq_decide.mpr (by omega)

/-! ## From the lists to the crossings themselves -/

/-- The crossing that belongs to an entry of the list of the line `w`. -/
def decodeAlong (s t w : Int) (z : Fin 4 × Int) : Edge :=
  let c := if along s t (unit z.1) = 1 then w - 1 else w
  let p : Square := (s * ((c + z.2) / 2), t * ((c - z.2) / 2))
  ⟨p, ⟨plus p (unit z.1), z.1⟩⟩

theorem decode_crossing {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a : World} {w : Int}
    {n : Nat} (h : CrossesAlong a s t w n) :
    decodeAlong s t w ((run (n + 1) a).dir, along s (-t) (run n a).pos) = nextEdge (run n a) := by
  have move := pos_succ a n
  have edge : nextEdge (run n a) = ⟨(run n a).pos, ⟨plus (run n a).pos (unit (run (n + 1) a).dir),
      (run (n + 1) a).dir⟩⟩ := by
    rw [← move, run_succ]
    rfl
  unfold CrossesAlong at h
  rw [edge]
  rw [move] at h
  generalize (run (n + 1) a).dir = d at h ⊢
  generalize (run n a).pos = p at h ⊢
  have back : (decodeAlong s t w (d, along s (-t) p)).src = p := by
    unfold decodeAlong along at *
    unfold plus at h
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      match d with
      | 0 | 1 | 2 | 3 =>
        simp only [unit] at h ⊢
        refine Prod.ext ?_ ?_ <;> simp <;> omega
  have form : decodeAlong s t w (d, along s (-t) p) =
      ⟨(decodeAlong s t w (d, along s (-t) p)).src,
        ⟨plus (decodeAlong s t w (d, along s (-t) p)).src (unit d), d⟩⟩ := rfl
  rw [form, back]

theorem decode_far {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (z : Fin 4 × Int) :
    decodeAlong s t (w + 4 * k) z = arrow (jump s t k) (decodeAlong s t w z) := by
  have src : (decodeAlong s t (w + 4 * k) z).src = plus (jump s t k) (decodeAlong s t w z).src := by
    unfold decodeAlong jump plus
    simp only
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> split <;>
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
  have form : ∀ v, decodeAlong s t v z =
      ⟨(decodeAlong s t v z).src, ⟨plus (decodeAlong s t v z).src (unit z.1), z.1⟩⟩ := fun _ => rfl
  rw [form (w + 4 * k), form w, src]
  unfold arrow
  have : ∀ a b c : Square, plus (plus a b) c = plus a (plus b c) := by
    intro a b c
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  rw [this]

theorem list_succ (a : World) (s t w : Int) (n : Nat) :
    crossingsAlong a s t w (n + 1) = crossingsAlong a s t w n ++
      if CrossesAlong a s t w n then [((run (n + 1) a).dir, along s (-t) (run n a).pos)] else [] := by
  unfold crossingsAlong
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : CrossesAlong a s t w n <;> simp [h]

/-- The crossings of the line, one by one, are what the list says. -/
theorem word_list {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (a : World) (w : Int) (n : Nat) :
    word (side s t w) n a = (crossingsAlong a s t w n).map (decodeAlong s t w) := by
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
    · simp [here, h, decode_crossing hs ht h]
    · simp [here, h]

theorem fixed_of_list {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {a : World} {w : Int}
    {k n : Nat} (same : crossingsAlong a s t w n = crossingsAlong a s t (w + 4 * k) n) :
    Fixed (side s t w) (jump s t k) a n := by
  unfold Fixed
  rw [far_side hs ht, word_list hs ht, word_list hs ht, same, List.map_map]
  exact List.map_congr_left fun z _ => decode_far hs ht w k z

/-- When the list is complete, the ant stays on its side of the line. -/
theorem side_stays {a : World} {s t w : Int} {n : Nat}
    (done : ∀ m, n ≤ m → crossingsAlong a s t w m = crossingsAlong a s t w n) (i : Nat) :
    side s t w (run (n + i) a).pos = side s t w (run n a).pos := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have none : ¬CrossesAlong a s t w (n + i) := by
      intro h
      have grow := (done (n + i + 1) (by omega)).trans (done (n + i) (by omega)).symm
      rw [list_succ, case_yes h] at grow
      have := congrArg List.length grow
      rw [List.length_append] at this
      simp at this
    exact (decide_eq_decide.mpr (Classical.not_not.mp none)).symm.trans ih

/-! ## Any two parts of the grid -/

/-- When both lists are complete, the ant stays on one of the two outer sides. -/
theorem last_side {c : Region} {v : Square} {a : World} {n : Nat} (before : c a.pos = true)
    (nest : ∀ p, c p = true → farCut c v p = true) (fixed : Fixed c v a n)
    (low : ∀ i, c (run (n + i) a).pos = c (run n a).pos)
    (high : ∀ i, farCut c v (run (n + i) a).pos = farCut c v (run n a).pos) :
    Park c a n true ∨ Park (farCut c v) a n false := by
  cases e : c (run n a).pos with
  | true => exact Or.inl fun i => (low i).trans e
  | false =>
    have together : farCut c v a.pos = farCut c v (moved v a).pos := by
      show _ = farCut c v (plus v a.pos)
      rw [far_pos, before, nest _ before]
    obtain ⟨_, record⟩ := stitch (m := n) (n := n) together (fixed.trans (pushed c v a n).symm)
    have stop := record.side
    rw [shifted_run] at stop
    have stop : farCut c v (run n a).pos = farCut c v (plus v (run n a).pos) := stop
    rw [far_pos, e] at stop
    exact Or.inr fun i => (high i).trans stop

/-- The end of the walk does not change when the strip between two parts is taken out or repeated. -/
theorem same_end {c : Region} {v : Square} {a : World} {n : Nat} (before : c a.pos = true)
    (nest : ∀ p, c p = true → farCut c v p = true) (fixed : Fixed c v a n)
    (last : Park c a n true ∨ Park (farCut c v) a n false) :
    (Highway (Pull c v a) ↔ Highway a) ∧ ∀ m, (Highway (Expand c v a m) ↔ Highway a) := by
  constructor
  · obtain ⟨_, _, lower, upper⟩ := remove_strip (m := n) (n := n) before nest fixed
    rcases last with h | h
    · exact ((lower h).both reference_period).symm
    · exact ((upper h).both reference_period).symm
  · intro m
    obtain ⟨_, _, _, _, lower, upper⟩ := stretch before nest fixed last m
    rcases last with h | h
    · exact ((lower h).both reference_period).symm
    · exact ((upper h).both reference_period).symm

/-! ## The starts -/

theorem same_world {a b : World} (pos : a.pos = b.pos) (dir : a.dir = b.dir)
    (black : ∀ z, a.black z = b.black z) : a = b := by
  cases a
  cases b
  simp only [World.mk.injEq]
  exact ⟨pos, dir, funext black⟩

/-- The black squares after the move of the upper part. -/
theorem mem_shifted (S : List Square) (s t w j : Int) (p : Square) :
    p ∈ S.map (shiftAlong s t w j) ↔ (p ∈ S ∧ along s t p < w) ∨
      (plus (jump s t (-j)) p ∈ S ∧ w ≤ along s t (plus (jump s t (-j)) p)) := by
  have there : ∀ q : Square, plus q (2 * s * j, 2 * t * j) = plus (jump s t j) q := by
    intro q
    unfold jump plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have zero : ∀ q : Square, plus (jump s t 0) q = q := by
    intro q
    unfold jump plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    unfold shiftAlong
    by_cases h : w ≤ along s t q
    · rw [case_yes h, there, jump_jump, show -j + j = 0 by omega, zero]
      exact Or.inr ⟨hq, h⟩
    · rw [case_no h]
      exact Or.inl ⟨hq, by omega⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨p, hp, by unfold shiftAlong; rw [case_no (by omega)]⟩
    · refine ⟨_, hp, ?_⟩
      unfold shiftAlong
      rw [case_yes h, there, jump_jump, show j + -j = 0 by omega, zero]

theorem start_below {s t w : Int} (below : 0 < w) (S : List Square) : side s t w (start S).pos = true := by
  unfold side
  rw [decide_eq_true_eq]
  show s * 0 + t * 0 < w
  omega

theorem pull_copies {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (S : List Square) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong S s t w k) :
    Pull (side s t w) (jump s t k) (start S) = start (copiesAlong S s t w k 0) := by
  have here := start_below (s := s) (t := t) below S
  refine same_world ?_ ?_ fun p => ?_
  · unfold Pull paste joinState
    rw [here]
    rfl
  · unfold Pull paste joinState
    rw [here]
    rfl
  · show (if side s t w p then decide (p ∈ S) else decide (plus (opp (opp (jump s t k))) p ∈ S)) =
      decide (p ∈ copiesAlong S s t w k 0)
    have back : -((((0 : Nat) : Int) - 1) * k) = k := by omega
    have mem : p ∈ copiesAlong S s t w k 0 ↔ _ := mem_shifted S s t w _ p
    rw [back] at mem
    rw [opposite]
    have up := along_moved hs ht (k : Int) p
    by_cases h : along s t p < w
    · rw [show side s t w p = true from decide_eq_true h, case_yes rfl]
      refine decide_eq_decide.mpr (Iff.trans ⟨fun hp => Or.inl ⟨hp, h⟩, ?_⟩ mem.symm)
      rintro (hp | hp)
      · exact hp.1
      · exact absurd ⟨hp.2, by omega⟩ (free _ hp.1)
    · rw [show side s t w p = false from decide_eq_false h, case_no Bool.false_ne_true]
      exact decide_eq_decide.mpr (Iff.trans ⟨fun hp => Or.inr ⟨hp, by omega⟩,
        fun hp => (hp.resolve_left fun g => h g.2).1⟩ mem.symm)

theorem expand_copies {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (S : List Square) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong S s t w k) (m : Nat) :
    Expand (side s t w) (jump s t k) (start S) m = start (copiesAlong S s t w k (m + 1)) := by
  induction m with
  | zero =>
    have same : shiftAlong s t w (((1 : Nat) - 1 : Int) * k) = id := by
      funext z
      unfold shiftAlong plus
      simp
    show start S = start (S.map (shiftAlong s t w _))
    rw [same, List.map_id]
  | succ m ih =>
    have here := start_below (s := s) (t := t) (show 0 < w + 4 * (k : Int) by omega) S
    rw [Expand, ih, far_side hs ht]
    refine same_world ?_ ?_ fun p => ?_
    · unfold paste joinState
      rw [here]
      rfl
    · unfold paste joinState
      rw [here]
      rfl
    · show (if side s t (w + 4 * k) p then decide (p ∈ S) else
          decide (plus (opp (jump s t k)) p ∈ copiesAlong S s t w k (m + 1))) =
        decide (p ∈ copiesAlong S s t w k (m + 1 + 1))
      have one : (((m + 1 : Nat) : Int) - 1) * k = (m : Int) * k := by
        rw [show ((m + 1 : Nat) : Int) - 1 = m by omega]
      have two : (((m + 1 + 1 : Nat) : Int) - 1) * k = (m : Int) * k + k := by
        rw [show ((m + 1 + 1 : Nat) : Int) - 1 = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul]
      have more : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
      have old : plus (jump s t (-k)) p ∈ copiesAlong S s t w k (m + 1) ↔ _ := mem_shifted S s t w _ _
      have new : p ∈ copiesAlong S s t w k (m + 1 + 1) ↔ _ := mem_shifted S s t w _ p
      rw [one, jump_jump, show -((m : Int) * k) + -(k : Int) = -((m : Int) * k + k) by omega] at old
      rw [two] at new
      rw [opp_jump]
      generalize (m : Int) * k = b at more old new
      have v1 := along_moved hs ht (-(k : Int)) p
      have v2 := along_moved hs ht (-(b + k)) p
      by_cases h : along s t p < w + 4 * k
      · rw [show side s t (w + 4 * k) p = true from decide_eq_true h, case_yes rfl]
        refine decide_eq_decide.mpr ⟨fun hp => new.mpr (Or.inl ⟨hp, ?_⟩), fun hp => ?_⟩
        · have := free p hp
          omega
        · rcases new.mp hp with hp | hp
          · exact hp.1
          · omega
      · rw [show side s t (w + 4 * k) p = false from decide_eq_false h, case_no Bool.false_ne_true]
        refine decide_eq_decide.mpr (old.trans (Iff.trans ⟨fun hp => ?_, fun hp => ?_⟩ new.symm))
        · exact Or.inr (hp.resolve_left fun g => by omega)
        · exact Or.inr (hp.resolve_left fun g => by omega)

/-- Everything below the first line is below the second one. -/
theorem side_nest {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat) (p : Square)
    (h : side s t w p = true) : farCut (side s t w) (jump s t k) p = true := by
  rw [far_side hs ht]
  unfold side at *
  rw [decide_eq_true_eq] at *
  omega

/-- What two equal finite lists say: from some time on they are complete, and the ant stays on one side. -/
theorem list_facts {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {S : List Square} {w : Int}
    {k : Nat} (below : 0 < w) (same : SameListAlong (start S) s t w (w + 4 * k)) :
    ∃ n, Fixed (side s t w) (jump s t k) (start S) n ∧ (Park (side s t w) (start S) n true ∨
      Park (farCut (side s t w) (jump s t k)) (start S) n false) := by
  obtain ⟨n, h⟩ := same
  have fixed := fixed_of_list hs ht (h n (Nat.le_refl n)).2.2
  exact ⟨n, fixed, last_side (start_below below S) (side_nest hs ht w k) fixed
    (side_stays fun m hm => (h m hm).1)
    (by rw [far_side hs ht]; exact side_stays fun m hm => (h m hm).2.1)⟩

end Sides

end

open Sides

public section

/-- **Lemma 3.1.** Take a strip along one of the two axes, and count in the direction in which the ant
stands below it. Let its two lines `w` and `w + 4k` have the same finite crossing list, and let no black
square of the start lie in the strip. Then all starts with any number of copies of the strip, none
included, have the same end: the ant ends on the highway from one of them if and only if it does so
from all. -/
theorem strip_along (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong S s t w k)
    (same : SameListAlong (start S) s t w (w + 4 * k)) (m : Nat) :
    Highway (start (copiesAlong S s t w k m)) ↔ Highway (start S) := by
  obtain ⟨n, fixed, last⟩ := list_facts hs ht below same
  have ends := same_end (start_below below S) (side_nest hs ht w k) fixed last
  cases m with
  | zero => rw [← pull_copies hs ht S w k below free]; exact ends.1
  | succ m => rw [← expand_copies hs ht S w k below free m]; exact ends.2 m

/-! ## The case `1, 1`, in the words of the other files -/

theorem along_val (z : Square) : along 1 1 z = val z := by
  unfold along val
  omega

theorem crossings_val (a : World) (w : Int) (n : Nat) : crossingsAlong a 1 1 w n = crossings a w n := by
  unfold crossingsAlong crossings
  have cross : ∀ i, decide (CrossesAlong a 1 1 w i) = decide (Crosses a w i) := by
    intro i
    refine decide_eq_decide.mpr ?_
    unfold CrossesAlong Crosses
    rw [along_val, along_val]
  simp only [cross]
  refine List.map_congr_left fun i _ => ?_
  unfold mark along
  exact Prod.ext rfl (by simp only; omega)

theorem sameList_val (a : World) (w w' : Int) : SameListAlong a 1 1 w w' ↔ SameList a w w' := by
  unfold SameListAlong SameList
  simp only [crossings_val]

end

end AntSurgery
