module

public import AntSurgery.Windows
public import AntSurgery.Contact
public import AntSurgery.Tree
import all AntSurgery.Windows
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import all AntSurgery.Contact
import all AntSurgery.Tree
import AntSurgery.Walk
import AntSurgery.Records
import AntSurgery.Period

/-!
# No contact

A strip lies between two lines with equal lists in the walk of a start `P`. A start `S` has all squares of `P`, a square `q` on
which the walk of `P` comes later, and perhaps further squares. If the walk of `S` stays on the side of `q` from its first step
on `q` on, the lists of the two lines for `S` say nothing about the change: the last walk may never come back to the strip. But the
new walk is known: from its first step on the moved square `q` on it is the last walk of `S`, moved.
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-- The part of the grid from the line `x` on upwards, or below the line `x`. -/
@[expose] def OnSide (up : Bool) (s t x : Int) (z : Square) : Prop :=
  if up then x ≤ along s t z else along s t z < x

instance (up : Bool) (s t x : Int) (z : Square) : Decidable (OnSide up s t x z) := by
  unfold OnSide
  exact inferInstance

/-- The line that bounds the side of `q` in the old grid. If the strip is not taken out, it belongs to this side. -/
@[expose] def oldLine (w : Int) (k m : Nat) (up : Bool) : Int :=
  if m = 0 then if up then w + 4 * k else w else if up then w else w + 4 * k

/-- The line that bounds the side of `q` in the new grid. The highest copy belongs to the side above, the lowest one to the
side below. -/
@[expose] def newLine (w : Int) (k m : Nat) (up : Bool) : Int :=
  if up then w + 4 * (((m - 1 : Nat) : Int) * k) else if m = 0 then w else w + 4 * k

/-- The move of the side of `q`, in periods. -/
@[expose] def move (k m : Nat) (up : Bool) : Int := if up then ((m : Int) - 1) * k else 0

/-- **No contact, from equal lists.** The lines `w` and `w + 4k` have equal finite lists in the walk of `P`, and the strip between them has no square of
`P`. The square `q` does not belong to `P`, and `T` is the first step on it. The start `S = P ∪ {q} ∪ Q` may have further squares, on
which the walk of `P` has not been up to step `T`. All these squares lie on one side of the strip, above it (`up`) or below it, and
from step `T` on the walk of `S` stays on this side. If the strip is not taken out but repeated (`m ≥ 1`), this walk may also use
the strip. Nothing is asked about the numbers of crossings before `T`. -/
structure OneSide (P : List Square) (q : Square) (Q : List Square) (s t w : Int) (k m T : Nat) (up : Bool) : Prop where
  signs : (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1)
  below : 0 < w
  free : EmptyAlong P s t w k
  same : SameListAlong (start P) s t w (w + 4 * k)
  new : q ∉ P
  first : First (start P) q T
  later : ∀ z ∈ Q, ∀ n, n ≤ T → (run n (start P)).pos ≠ z
  near : ∀ z ∈ q :: Q, OnSide up s t (if up then w + 4 * k else w) z
  stays : ∀ i, OnSide up s t (oldLine w k m up) (run (T + i) (start (P ++ q :: Q))).pos

/-- **No contact, with a clean zone.** The strip and at least one value on each side of it lie in a zone `lo, …, hi` of values that are
clean in the walk of `P`. -/
structure NoContact (P : List Square) (q : Square) (Q : List Square) (s t lo hi w : Int) (k m T : Nat) (up : Bool) : Prop
    extends OneSide P q Q s t w k m T up where
  wide : lo + 4 ≤ hi
  zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start P) s t c
  low : lo ≤ w
  high : w + 4 * k ≤ hi + 1

end

/-! ## Further squares that are visited late -/

/-- The walks with and without the squares `L`, up to the first visit of one of them. -/
theorem until_squares (P L : List Square) (T : Nat) (away : ∀ z ∈ L, ∀ n, n < T → (run n (start P)).pos ≠ z) (n : Nat) (hn : n ≤ T) :
    (run n (start (P ++ L))).pos = (run n (start P)).pos ∧ (run n (start (P ++ L))).dir = (run n (start P)).dir ∧
      ∀ z, z ∉ L → (run n (start (P ++ L))).black z = (run n (start P)).black z := by
  have h := agree (start P) (start (P ++ L)) (fun z => z ∈ L) rfl rfl
    (fun z hz => decide_eq_decide.mpr (by simp [hz])) n (fun m hm h => away _ h m (by omega) rfl)
  exact ⟨h.1.symm, h.2.1.symm, fun z hz => (h.2.2 z hz).symm⟩

/-- `contact_part` with further squares, which the walk of `P` has not visited yet. -/
theorem contact_more {part part' : Square → Bool} {P P' : List Square} {v : Square}
    (parts : ∀ z, part' (plus v z) = part z) (black : ∀ z, part z = true → (plus v z ∈ P' ↔ z ∈ P))
    (good : SameSteps (start P) part (start P') part' v) (q : Square) (Q : List Square) (T : Nat) (new : q ∉ P)
    (first : First (start P) q T) (later : ∀ z ∈ Q, ∀ n, n ≤ T → (run n (start P)).pos ≠ z)
    (near : ∀ z ∈ Q, part z = true) (stays : ∀ i, part (run (T + i) (start (P ++ q :: Q))).pos = true) :
    ∃ T', First (start P') (plus v q) T' ∧
      stepsIn part' (start P') T' = (stepsIn part (start P) T).map (movedStep v) ∧
      (run T' (start P')).dir = (run T (start P)).dir ∧
      (∀ z ∈ Q, ∀ n, n ≤ T' → (run n (start P')).pos ≠ plus v z) ∧ ∀ i,
        Alike part v (run (T + i) (start (P ++ q :: Q))) (run (T' + i) (start (P' ++ (q :: Q).map (plus v)))) := by
  have away : ∀ z ∈ q :: Q, ∀ n, n < T → (run n (start P)).pos ≠ z := by
    intro z hz n hn
    rcases List.mem_cons.mp hz with rfl | hz
    · exact first.2 n hn
    · exact later z hz n (by omega)
  have a := until_squares P (q :: Q) T away T (Nat.le_refl T)
  have inside : part q = true := by
    have := stays 0
    rwa [Nat.add_zero, a.1, first.1] at this
  have new' : plus v q ∉ P' := fun h => new ((black q inside).mp h)
  -- The step that leaves `q` for the first time, in both walks.
  have one : stepsIn part (start P) (T + 1) = stepsIn part (start P) T ++ [(q, (run (T + 1) (start P)).pos)] := by
    rw [steps_succ, first.1, inside, case_yes rfl]
  obtain ⟨M, hM⟩ := good.1 (T + 1)
  rw [one, List.map_append] at hM
  obtain ⟨T', _, before, at', next⟩ := steps_last _ _ _ _ _ hM
  have at' : (run T' (start P')).pos = plus v q := at'
  have before : stepsIn part' (start P') T' = (stepsIn part (start P) T).map (movedStep v) := before
  -- Squares of this side that the old walk has not visited before `T` are not visited before `T'`.
  have away' : ∀ z, part z = true → (∀ n, n < T → (run n (start P)).pos ≠ z) → ∀ n, n < T' → (run n (start P')).pos ≠ plus v z := by
    intro z hz off m hm e
    have mem := steps_mem (part := part') (a := start P') hm (by rw [e, parts]; exact hz)
    rw [before] at mem
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp mem
    obtain ⟨i, hi, ei⟩ := mem_steps hx
    have : plus v x.1 = plus v z := (congrArg Prod.fst ex).trans e
    exact off i hi (ei.trans (plus_cancel.mp this))
  have first' : First (start P') (plus v q) T' := ⟨at', away' q inside first.2⟩
  have head : (run T' (start P')).dir = (run T (start P)).dir := by
    have next : (run (T' + 1) (start P')).pos = plus v (run (T + 1) (start P)).pos := next
    rw [heading_first P' _ T' new' first', heading_first P q T new first, plus_assoc] at next
    have := unit_inj _ _ (plus_cancel.mp (plus_cancel.mp next))
    omega
  have later' : ∀ z ∈ Q, ∀ n, n ≤ T' → (run n (start P')).pos ≠ plus v z := by
    intro z hz n hn e
    by_cases h : n = T'
    · subst h
      exact later z hz T (Nat.le_refl T) (by rw [first.1]; exact plus_cancel.mp (at'.symm.trans e))
    · exact away' z (near z hz) (fun i hi => later z hz i (by omega)) n (by omega) e
  have all : ∀ z ∈ q :: Q, part z = true := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact inside
    · exact near z hz
  have away'' : ∀ y ∈ (q :: Q).map (plus v), ∀ n, n < T' → (run n (start P')).pos ≠ y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact away' z (all z hz) (away z hz)
  have b := until_squares P' ((q :: Q).map (plus v)) T' away'' T' (Nat.le_refl T')
  have alike : Alike part v (run T (start (P ++ q :: Q))) (run T' (start (P' ++ (q :: Q).map (plus v)))) := by
    refine ⟨by rw [a.1, b.1, at', first.1], by rw [a.2.1, b.2.1, head], fun z hz => ?_⟩
    by_cases e : z ∈ q :: Q
    · have e' : plus v z ∈ (q :: Q).map (plus v) := List.mem_map.mpr ⟨z, e, rfl⟩
      rw [black_stays _ _ _ fun m hm => by
          rw [(until_squares P' _ T' away'' m (by omega)).1]; exact away'' _ e' m hm,
        black_stays _ _ _ fun m hm => by
          rw [(until_squares P (q :: Q) T away m (by omega)).1]; exact away z e m hm]
      show decide (_ ∈ _) = decide (_ ∈ _)
      rw [decide_eq_true (List.mem_append_right _ e'), decide_eq_true (List.mem_append_right _ e)]
    · rw [a.2.2 z e, b.2.2 _ fun g => e (by
          obtain ⟨y, hy, ey⟩ := List.mem_map.mp g
          exact plus_cancel.mp ey ▸ hy), colour_steps _ hz,
        colour_steps (part := part') _ (by rw [parts]; exact hz), before, List.foldl_map]
      have : (start P').black (plus v z) = (start P).black z := decide_eq_decide.mpr (black z hz)
      rw [this]
      congr 1
      funext c x
      simp only [plus_cancel]
  refine ⟨T', first', before, head, later', fun i => ?_⟩
  rw [run_add, run_add]
  exact alike.run (fun j => by rw [← run_add]; exact stays j) i

/-! ## The side of `q` -/

section side

variable {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)

theorem periods_jump (s t J : Int) : periods s t J = jump s t J := rfl

include hs ht in
theorem side_moves (w : Int) (k m : Nat) (up : Bool) (z : Square) :
    decide (OnSide up s t (newLine w k m up) (plus (periods s t (move k m up)) z)) = decide (OnSide up s t (oldLine w k m up) z) := by
  rw [periods_jump]
  refine decide_eq_decide.mpr ?_
  unfold OnSide newLine oldLine move
  have value := along_moved hs ht
  cases up with
  | true =>
    simp only [ite_true]
    rw [value]
    cases m with
    | zero =>
      rw [case_yes rfl, show ((0 : Nat) : Int) - 1 = -1 from rfl, show ((0 - 1 : Nat) : Int) = 0 from rfl]
      omega
    | succ m =>
      rw [case_no (Nat.succ_ne_zero m), show ((m + 1 : Nat) : Int) - 1 = m by omega, show ((m + 1 - 1 : Nat) : Int) = m from rfl]
      omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [value]
    cases m <;> simp

include hs ht in
/-- The black squares on the side of `q` after the change. -/
theorem side_black {P : List Square} {w : Int} {k : Nat} (free : EmptyAlong P s t w k) (m : Nat) (up : Bool) (z : Square)
    (hz : OnSide up s t (oldLine w k m up) z) :
    plus (periods s t (move k m up)) z ∈ copiesAlong P s t w k m ↔ z ∈ P := by
  have more : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have top : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
  have big : m ≠ 0 → (k : Int) ≤ (m : Int) * k := by
    intro h
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    have : 0 ≤ (j : Int) * k := Int.mul_nonneg (by omega) (by omega)
    omega
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  have shifted : ∀ y, shiftAlong s t w (((m : Int) - 1) * k) y =
      if w ≤ along s t y then plus (jump s t (((m : Int) - 1) * k)) y else y := by
    intro y
    unfold shiftAlong
    by_cases h : w ≤ along s t y
    · rw [case_yes h, case_yes h, turn]
      rfl
    · rw [case_no h, case_no h]
  have value := fun y => along_moved hs ht (((m : Int) - 1) * k) y
  have none : jump s t 0 = (0, 0) := by unfold jump; simp
  unfold OnSide oldLine at hz
  unfold copiesAlong
  rw [List.mem_map, periods_jump]
  constructor
  · rintro ⟨y, hy, e⟩
    have off := free y hy
    rw [shifted] at e
    cases up with
    | true =>
      simp only [move, ite_true] at e hz
      by_cases h : w ≤ along s t y
      · rw [case_yes h] at e
        exact plus_cancel.mp e ▸ hy
      · rw [case_no h] at e
        have := value z
        rw [← e] at this
        by_cases g : m = 0
        · rw [case_yes g] at hz; subst g; omega
        · rw [case_no g] at hz; have := big g; omega
    | false =>
      simp only [move, Bool.false_eq_true, ite_false] at e hz
      rw [none, zero_plus] at e
      by_cases h : w ≤ along s t y
      · rw [case_yes h] at e
        have := value y
        rw [e] at this
        by_cases g : m = 0
        · rw [case_yes g] at hz; subst g; omega
        · rw [case_no g] at hz; have := big g; omega
      · rw [case_no h] at e
        exact e ▸ hy
  · intro hy
    have off := free z hy
    refine ⟨z, hy, ?_⟩
    rw [shifted]
    cases up with
    | true =>
      simp only [move, ite_true] at hz ⊢
      rw [case_yes (by by_cases g : m = 0 <;> simp only [g, ite_true, ite_false] at hz <;> omega)]
    | false =>
      simp only [move, Bool.false_eq_true, ite_false] at hz ⊢
      rw [none, zero_plus, case_no (by by_cases g : m = 0 <;> simp only [g, ite_true, ite_false] at hz <;> omega)]

include hs ht in
/-- The side of `q` makes the same steps, for every number of copies. -/
theorem side_steps {P : List Square} {w : Int} {k : Nat} (below : 0 < w) (free : EmptyAlong P s t w k)
    (same : SameListAlong (start P) s t w (w + 4 * k)) (m : Nat) (up : Bool) :
    SameSteps (start P) (fun z => decide (OnSide up s t (oldLine w k m up) z)) (start (copiesAlong P s t w k m))
      (fun z => decide (OnSide up s t (newLine w k m up) z)) (periods s t (move k m up)) := by
  cases m with
  | zero =>
    have good := good_of_lists P s t hs ht w k below free same 0
    cases up with
    | true => simpa [GoodAbove, OnSide, oldLine, newLine, move, periods] using good.1
    | false => simpa [GoodBelow, OnSide, oldLine, newLine, move, periods] using good.2
  | succ j =>
    have good := good_with_strip P s t hs ht w k below free same j
    have less : ((j + 1 : Nat) : Int) - 1 = j := by omega
    cases up with
    | true => simpa [OnSide, oldLine, newLine, move, periods, less] using good.1
    | false => simpa [OnSide, oldLine, newLine, move, periods] using good.2

omit hs ht in
/-- The new squares lie on their side and move with it. -/
theorem shift_near {w : Int} {k m : Nat} {up : Bool} {z : Square} (hz : OnSide up s t (if up then w + 4 * k else w) z) :
    shiftAlong s t w (((m : Int) - 1) * k) z = plus (periods s t (move k m up)) z := by
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  unfold shiftAlong
  unfold OnSide at hz
  cases up with
  | true =>
    simp only [ite_true] at hz
    rw [case_yes (by omega), turn]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hz
    rw [case_no (by omega)]
    simp [move, periods, zero_plus]

theorem near_old {w : Int} {k : Nat} (m : Nat) {up : Bool} {z : Square} (hz : OnSide up s t (if up then w + 4 * k else w) z) :
    OnSide up s t (oldLine w k m up) z := by
  unfold OnSide oldLine at *
  cases up <;> by_cases h : m = 0 <;> simp [h] at hz ⊢ <;> omega

end side

/-! ## The end of the walk -/

/-- All that part (1) needs: the two walks after the first step on `q`, and what is known before it. -/
theorem OneSide.matched {P Q : List Square} {q : Square} {s t w : Int} {k m T : Nat} {up : Bool}
    (h : OneSide P q Q s t w k m T up) :
    copiesAlong (P ++ q :: Q) s t w k m =
        copiesAlong P s t w k m ++ (q :: Q).map (plus (periods s t (move k m up))) ∧
      ∃ T', First (start (copiesAlong P s t w k m)) (plus (periods s t (move k m up)) q) T' ∧
        stepsIn (fun z => decide (OnSide up s t (newLine w k m up) z)) (start (copiesAlong P s t w k m)) T' =
          (stepsIn (fun z => decide (OnSide up s t (oldLine w k m up) z)) (start P) T).map (movedStep (periods s t (move k m up))) ∧
        (run T' (start (copiesAlong P s t w k m))).dir = (run T (start P)).dir ∧
        (∀ z ∈ Q, ∀ n, n ≤ T' → (run n (start (copiesAlong P s t w k m))).pos ≠ plus (periods s t (move k m up)) z) ∧
        ∀ i, Alike (fun z => decide (OnSide up s t (oldLine w k m up) z)) (periods s t (move k m up))
          (run (T + i) (start (P ++ q :: Q))) (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))) := by
  obtain ⟨hs, ht⟩ := h.signs
  have list : copiesAlong (P ++ q :: Q) s t w k m =
      copiesAlong P s t w k m ++ (q :: Q).map (plus (periods s t (move k m up))) := by
    unfold copiesAlong
    rw [List.map_append]
    exact congrArg _ (List.map_congr_left fun z hz => shift_near (h.near z hz))
  refine ⟨list, ?_⟩
  rw [list]
  exact contact_more (side_moves hs ht w k m up) (fun z hz => side_black hs ht h.free m up z (of_decide_eq_true hz))
    (side_steps hs ht h.below h.free h.same m up) q Q T h.new h.first h.later
    (fun z hz => decide_eq_true (near_old m (h.near z (List.mem_cons_of_mem _ hz)))) fun i => decide_eq_true (h.stays i)

/-- The first visits of squares on the side of `q` from step `T` on. -/
theorem OneSide.visits {P Q : List Square} {q : Square} {s t w : Int} {k m T : Nat} {up : Bool}
    (h : OneSide P q Q s t w k m T up) :
    ∃ T', First (start (copiesAlong P s t w k m)) (plus (periods s t (move k m up)) q) T' ∧
      (∀ n, n ≤ T' → (run n (start (copiesAlong (P ++ q :: Q) s t w k m))).pos = (run n (start (copiesAlong P s t w k m))).pos) ∧
      First (start (copiesAlong (P ++ q :: Q) s t w k m)) (plus q (periods s t (move k m up))) T' ∧
      (∀ z ∈ Q, ∀ n, n ≤ T' → (run n (start (copiesAlong (P ++ q :: Q) s t w k m))).pos ≠ plus z (periods s t (move k m up))) ∧ ∀ i,
      (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).pos =
          plus (run (T + i) (start (P ++ q :: Q))).pos (periods s t (move k m up)) ∧
        (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).dir = (run (T + i) (start (P ++ q :: Q))).dir ∧
          reads (start (copiesAlong (P ++ q :: Q) s t w k m)) (T' + i) = reads (start (P ++ q :: Q)) (T + i) ∧
            ∀ z, First (start (copiesAlong (P ++ q :: Q) s t w k m)) (plus z (periods s t (move k m up))) (T' + i) ↔
              First (start (P ++ q :: Q)) z (T + i) := by
  obtain ⟨hs, ht⟩ := h.signs
  obtain ⟨list, T', first', before, _, later', on⟩ := h.matched
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  generalize hv : periods s t (move k m up) = v at *
  have parts := side_moves hs ht w k m up
  rw [hv] at parts
  have away : ∀ z ∈ q :: Q, ∀ n, n < T → (run n (start P)).pos ≠ z := by
    intro z hz n hn
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.first.2 n hn
    · exact h.later z hz n (by omega)
  have away' : ∀ y ∈ (q :: Q).map (plus v), ∀ n, n < T' → (run n (start (copiesAlong P s t w k m))).pos ≠ y := by
    intro y hy n hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hz with rfl | hz
    · exact first'.2 n hn
    · exact later' z hz n (by omega)
  have old := until_squares P (q :: Q) T away
  have new := until_squares (copiesAlong P s t w k m) _ T' away'
  rw [← list] at new
  -- Before the first step on `q` the two walks visit the same squares on the side of `q`.
  have seen : ∀ z, OnSide up s t (oldLine w k m up) z →
      ((∃ n, n < T' ∧ (run n (start (copiesAlong P s t w k m))).pos = plus v z) ↔ ∃ n, n < T ∧ (run n (start P)).pos = z) := by
    intro z hz
    constructor
    · rintro ⟨n, hn, e⟩
      have mem := steps_mem (part := fun z => decide (OnSide up s t (newLine w k m up) z)) hn
        (by rw [e]; show decide _ = true; rw [parts]; exact decide_eq_true hz)
      rw [before] at mem
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp mem
      obtain ⟨i, hi, ei⟩ := mem_steps hx
      exact ⟨i, hi, ei.trans (plus_cancel.mp ((congrArg Prod.fst ex).trans e))⟩
    · rintro ⟨n, hn, e⟩
      have mem := steps_mem (part := fun z => decide (OnSide up s t (oldLine w k m up) z)) hn
        (by rw [e]; exact decide_eq_true hz)
      have mem := List.mem_map_of_mem (f := movedStep v) mem
      rw [← before] at mem
      obtain ⟨i, hi, ei⟩ := mem_steps mem
      exact ⟨i, hi, ei.trans (by show plus v _ = _; rw [e])⟩
  have walk : ∀ i z, (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).pos = plus v z ↔
      (run (T + i) (start (P ++ q :: Q))).pos = z := fun i z => by rw [(on i).pos]; exact plus_cancel
  refine ⟨T', first', fun n hn => (new n hn).1, ⟨?_, fun n hn => ?_⟩, fun z hz n hn => by rw [(new n hn).1, turn]; exact later' z hz n hn,
    fun i => ⟨by rw [(on i).pos, turn], (on i).dir, ?_, fun z => ?_⟩⟩
  · rw [(new T' (Nat.le_refl T')).1, first'.1, turn]
  · rw [(new n (by omega)).1, turn]
    exact first'.2 n hn
  · unfold reads
    rw [(on i).pos]
    exact (on i).black _ (decide_eq_true (h.stays i))
  · rw [turn]
    constructor
    · rintro ⟨here, none⟩
      have here := (walk i z).mp here
      have side : OnSide up s t (oldLine w k m up) z := here ▸ h.stays i
      refine ⟨here, fun n hn e => ?_⟩
      by_cases early : n < T
      · rw [(old n (by omega)).1] at e
        obtain ⟨n', hn', e'⟩ := (seen z side).mpr ⟨n, early, e⟩
        exact none n' (by omega) (by rw [(new n' (by omega)).1]; exact e')
      · obtain ⟨j, rfl⟩ : ∃ j, n = T + j := ⟨n - T, by omega⟩
        exact none (T' + j) (by omega) ((walk j z).mpr e)
    · rintro ⟨here, none⟩
      have side : OnSide up s t (oldLine w k m up) z := here ▸ h.stays i
      refine ⟨(walk i z).mpr here, fun n hn e => ?_⟩
      by_cases early : n < T'
      · rw [(new n (by omega)).1] at e
        obtain ⟨n', hn', e'⟩ := (seen z side).mp ⟨n, early, e⟩
        exact none n' (by omega) (by rw [(old n' (by omega)).1]; exact e')
      · obtain ⟨j, rfl⟩ : ∃ j, n = T' + j := ⟨n - T', by omega⟩
        exact none (T + j) (by omega) ((walk j z).mp e)

public section

/-- **The end of the walk and the new squares** (`lem:mixed` and `lem:long`, part 1), from equal lists. From its first step on the
moved square `q` on, the new walk is the walk of `S`, moved. The start ends on the highway after the change exactly if it does so
before. If the walk of `P` visits all squares of `P` before `q`, then every new square of the changed start is a new square of `S`,
moved like `q`. -/
theorem no_contact {P Q : List Square} {q : Square} {s t w : Int} {k m T : Nat} {up : Bool}
    (h : OneSide P q Q s t w k m T up) :
    (∃ T', First (start (copiesAlong (P ++ q :: Q) s t w k m)) (plus q (periods s t (move k m up))) T' ∧ ∀ i,
        (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).pos =
            plus (run (T + i) (start (P ++ q :: Q))).pos (periods s t (move k m up)) ∧
          (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).dir = (run (T + i) (start (P ++ q :: Q))).dir ∧
            ∀ z, First (start (copiesAlong (P ++ q :: Q) s t w k m)) (plus z (periods s t (move k m up))) (T' + i) ↔
              First (start (P ++ q :: Q)) z (T + i)) ∧
      (Highway (start (copiesAlong (P ++ q :: Q) s t w k m)) ↔ Highway (start (P ++ q :: Q))) ∧
        ((∀ y ∈ P, ∃ n, n < T ∧ (run n (start P)).pos = y) → ∀ z', New (copiesAlong (P ++ q :: Q) s t w k m) z' →
          ∃ z, New (P ++ q :: Q) z ∧ z' = plus z (periods s t (move k m up))) := by
  obtain ⟨hs, ht⟩ := h.signs
  obtain ⟨T', _, _, first, later', on⟩ := h.visits
  have turn : ∀ x y : Square, plus x y = plus y x := by
    intro x y
    unfold plus
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  refine ⟨⟨T', first, fun i => ⟨(on i).1, (on i).2.1, (on i).2.2.2⟩⟩, ?_, fun known z' ⟨out, n, firstz, all⟩ => ?_⟩
  · have both : Parallel (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) T T' (periods s t (move k m up)) :=
      fun i => ⟨by rw [(on i).1, turn], (on i).2.2.1⟩
    exact (both.both reference_period).symm
  · obtain ⟨list, _⟩ := h.matched
    have away : ∀ z ∈ q :: Q, ∀ n, n < T → (run n (start P)).pos ≠ z := by
      intro z hz n hn
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h.first.2 n hn
      · exact h.later z hz n (by omega)
    have member : ∀ z ∈ q :: Q, plus z (periods s t (move k m up)) ∈ copiesAlong (P ++ q :: Q) s t w k m := by
      intro z hz
      rw [list, turn]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
    obtain ⟨m', hm', first''⟩ := all _ (member q List.mem_cons_self)
    obtain rfl := first''.unique first
    obtain ⟨i, rfl⟩ : ∃ i, n = m' + i := ⟨n - m', by omega⟩
    have here : z' = plus (run (T + i) (start (P ++ q :: Q))).pos (periods s t (move k m up)) := firstz.1.symm.trans (on i).1
    refine ⟨(run (T + i) (start (P ++ q :: Q))).pos, ⟨fun mem => out ?_, T + i, ?_, fun y hy => ?_⟩, here⟩
    · rcases List.mem_append.mp mem with g | g
      · rw [list, here, turn]
        exact List.mem_append_left _ ((side_black hs ht h.free m up _ (h.stays i)).mpr g)
      · rw [here]
        exact member _ g
    · exact ((on i).2.2.2 _).mp (here ▸ firstz)
    · rcases List.mem_append.mp hy with g | g
      · obtain ⟨n, hn, e⟩ := known y g
        have e : (run n (start (P ++ q :: Q))).pos = y := by rw [(until_squares P _ T away n (by omega)).1]; exact e
        obtain ⟨l, hl⟩ := first_exists e
        exact ⟨l, by have := Nat.le_of_not_lt fun g => hl.2 n g e; omega, hl⟩
      · obtain ⟨l, hl, firsty⟩ := all _ (member y g)
        have late : m' ≤ l := by
          refine Nat.le_of_not_lt fun early => ?_
          rcases List.mem_cons.mp g with rfl | g
          · exact absurd (firsty.unique first) (by omega)
          · exact later' y g l (by omega) firsty.1
        obtain ⟨j, rfl⟩ : ∃ j, l = m' + j := ⟨l - m', by omega⟩
        exact ⟨T + j, by omega, ((on j).2.2.2 y).mp firsty⟩

end

/-! ## The times of crossings with the same number -/

/-- The crossing of a line with a given number. -/
theorem nth_crossing (a : World) (s t v : Int) (c n : Nat) (h : c < (crossingsAlong a s t v n).length) :
    ∃ p, p < n ∧ CrossesAlong a s t v p ∧ (crossingsAlong a s t v p).length = c := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero c)
  | succ n ih =>
    by_cases g : c < (crossingsAlong a s t v n).length
    · obtain ⟨p, hp, rest⟩ := ih g
      exact ⟨p, by omega, rest⟩
    · rw [list_succ] at h
      by_cases cross : CrossesAlong a s t v n
      · rw [case_yes cross, List.length_append, List.length_singleton] at h
        exact ⟨n, Nat.lt_succ_self n, cross, by omega⟩
      · rw [case_no cross, List.append_nil] at h
        exact absurd h g

/-- Between two moments on different sides of a line there is a crossing. -/
theorem count_less (a : World) (s t v : Int) {m n : Nat} (le : m ≤ n) (one : along s t (run m a).pos < v)
    (two : v ≤ along s t (run n a).pos) : (crossingsAlong a s t v m).length < (crossingsAlong a s t v n).length := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  induction d with
  | zero => exact absurd two (by rw [Nat.add_zero]; omega)
  | succ d ih =>
    by_cases h : v ≤ along s t (run (m + d) a).pos
    · exact Nat.lt_of_lt_of_le (ih (by omega) h) (list_length_mono a s t v (by omega))
    · have cross : CrossesAlong a s t v (m + d) := by
        unfold CrossesAlong
        rw [Nat.add_assoc]
        omega
      have := list_length_mono a s t v (show m ≤ m + d by omega)
      rw [← Nat.add_assoc, list_succ, case_yes cross, List.length_append, List.length_singleton]
      omega

/-- If a line has been crossed equally often at two moments, the ant is on the same side of it. -/
theorem same_side (a : World) (s t v : Int) {m n : Nat} (le : m ≤ n)
    (eq : (crossingsAlong a s t v m).length = (crossingsAlong a s t v n).length) :
    along s t (run m a).pos < v ↔ along s t (run n a).pos < v := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  induction d with
  | zero => rfl
  | succ d ih =>
    have one := list_length_mono a s t v (show m ≤ m + d by omega)
    have two := list_length_mono a s t v (show m + d ≤ m + (d + 1) by omega)
    refine (ih (by omega) (by omega)).trans ?_
    refine Classical.byContradiction fun h => ?_
    have cross : CrossesAlong a s t v (m + d) := h
    rw [← Nat.add_assoc, list_succ, case_yes cross, List.length_append, List.length_singleton] at eq
    omega

section times

variable {a : World} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {lo hi : Int}
  (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c)

include hs ht zone

/-- The crossings of the lines `w` and `w + 4k` with the same number are `104k` steps apart, in the direction of the highway. -/
theorem same_time (wide : lo + 4 ≤ hi) {w : Int} (k : Nat) (low : lo ≤ w) (high : w + 4 * k ≤ hi + 1) {i j : Nat}
    (cross : CrossesAlong a s t w i) (cross' : CrossesAlong a s t (w + 4 * k) j)
    (number : (crossingsAlong a s t w i).length = (crossingsAlong a s t (w + 4 * k) j).length) :
    (Near a s t 1 i ∧ Near a s t 1 j ∧ j = i + 104 * k) ∨ (Near a s t (-1) i ∧ Near a s t (-1) j ∧ i = j + 104 * k) := by
  have pair : ∃ p, CrossesAlong a s t (w + 4 * k) p ∧ crossingsAlong a s t w i = crossingsAlong a s t (w + 4 * k) p ∧
      ((Near a s t 1 i ∧ Near a s t 1 p ∧ p = i + 104 * k) ∨ (Near a s t (-1) i ∧ Near a s t (-1) p ∧ i = p + 104 * k)) := by
    clear cross' number
    induction k with
    | zero =>
      rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
      refine ⟨i, cross, rfl, ?_⟩
      have ends := ends_of hs ht cross
      obtain ⟨n, hn, c, on, low', high'⟩ : ∃ n, (n = i ∨ n = i + 1) ∧ ∃ c, along s t (run n a).pos = c ∧ lo ≤ c ∧ c ≤ hi := by
        by_cases h : w ≤ hi
        · rcases ends with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨i + 1, Or.inr rfl, w, q, low, h⟩
          · exact ⟨i, Or.inl rfl, w, p, low, h⟩
        · rcases ends with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨i, Or.inl rfl, w - 1, p, by omega, by omega⟩
          · exact ⟨i + 1, Or.inr rfl, w - 1, q, by omega, by omega⟩
      obtain ⟨σ, inner⟩ := inner_of_repeats (zone c low' high') on
      rcases inner.sign with rfl | rfl
      · exact Or.inl ⟨⟨n, hn, inner⟩, ⟨n, hn, inner⟩, by omega⟩
      · exact Or.inr ⟨⟨n, hn, inner⟩, ⟨n, hn, inner⟩, by omega⟩
    | succ k ih =>
      obtain ⟨p, cross, lists, kind⟩ := ih (by omega)
      obtain ⟨q, link⟩ := forward hs ht zone (w := w + 4 * k) (by omega) (by omega) wide cross
      have next : w + 4 * ((k + 1 : Nat) : Int) = w + 4 * k + 4 := by omega
      rw [next]
      refine ⟨q, link.2.1, lists.trans (same_until hs ht zone (by omega) (by omega) wide fun x y other =>
        in_order hs other link), ?_⟩
      have clash : Near a s t 1 p → Near a s t (-1) p → False := by
        rintro ⟨n, hn, x⟩ ⟨n', hn', y⟩
        exact absurd (x.common hs y (by omega) (by omega)) (by decide)
      rcases kind with ⟨x, y, e⟩ | ⟨x, y, e⟩ <;> rcases link.2.2.2 with ⟨x', y', e'⟩ | ⟨x', y', e'⟩
      · exact Or.inl ⟨x, y', by omega⟩
      · exact absurd (clash y x') id
      · exact absurd (clash x' y) id
      · exact Or.inr ⟨x, y', by omega⟩
  obtain ⟨p, cross'', lists, kind⟩ := pair
  rw [lists] at number
  have less : ∀ {p q : Nat}, CrossesAlong a s t (w + 4 * k) p →
      (crossingsAlong a s t (w + 4 * k) p).length = (crossingsAlong a s t (w + 4 * k) q).length → ¬p < q := by
    intro p q on eq h
    have := list_length_mono a s t (w + 4 * k) (show p + 1 ≤ q from h)
    rw [list_succ, case_yes on, List.length_append, List.length_singleton] at this
    omega
  have : p = j := by
    have := less cross'' number
    have := less cross' number.symm
    omega
  exact this ▸ kind

/-- **A step that is made too late.** Let `α` and `β` be the lines `w` and `w + 4k`, in one of the two orders. At step `T` the ant is above
both, and later, at step `i`, below `α`. If `β` has been crossed more often before `T` than `α` before `i`, then the walk has made
the step `i` before, on the same line across the strip and shortly before a step on the strip. -/
theorem made_before (wide : lo + 4 ≤ hi) {w : Int} {k : Nat} (some : 0 < k) (low : lo ≤ w) (high : w + 4 * k ≤ hi + 1)
    (same : SameListAlong a s t w (w + 4 * k)) {α β J : Int} (which : (α = w ∧ β = w + 4 * k ∧ J = k) ∨
      (α = w + 4 * k ∧ β = w ∧ J = -k)) {T i : Nat} (above : w + 4 * k ≤ along s t (run T a).pos) (late : T < i)
    (here : along s t (run i a).pos < α) (less : (crossingsAlong a s t α i).length < (crossingsAlong a s t β T).length) :
    ∃ y e, y ≤ e ∧ e ≤ y + 104 ∧ e ≤ T ∧ w ≤ along s t (run e a).pos ∧ along s t (run e a).pos < w + 4 * k ∧
      (run y a).pos = plus (jump s t J) (run i a).pos := by
  -- The next crossing of `α` and the crossing of `β` with the same number.
  obtain ⟨p', hp', cross', number'⟩ := nth_crossing a s t β _ T less
  obtain ⟨p, hp, cross, number⟩ : ∃ p, i ≤ p ∧ CrossesAlong a s t α p ∧
      (crossingsAlong a s t α p).length = (crossingsAlong a s t α i).length := by
    obtain ⟨N, all⟩ := same
    have total := all (N + T) (by omega)
    have more := list_length_mono a s t β (show T ≤ N + T by omega)
    have eq : (crossingsAlong a s t α (N + T)).length = (crossingsAlong a s t β (N + T)).length := by
      rcases which with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rw [total.1, total.2.1, total.2.2]
    obtain ⟨p, _, cross, number⟩ := nth_crossing a s t α (crossingsAlong a s t α i).length (N + T) (by omega)
    refine ⟨p, Nat.le_of_not_lt fun h => ?_, cross, number⟩
    have := list_length_mono a s t α (show p + 1 ≤ i from h)
    rw [list_succ, case_yes cross, List.length_append, List.length_singleton] at this
    omega
  -- From `i` to `p` the ant stays below `α`.
  have stay : ∀ n, i ≤ n → n ≤ p → along s t (run n a).pos < α := by
    intro n one two
    have := list_length_mono a s t α one
    have := list_length_mono a s t α two
    exact (same_side a s t α one (by omega)).mp here
  have ends := ends_of hs ht cross
  have last := stay p hp (Nat.le_refl p)
  have value := fun j z => along_moved hs ht j z
  rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, eq, rfl⟩
  · -- The ant comes from above.
    have again := same_number hs ht zone wide k low high cross cross' (number.trans number'.symm)
    rcases same_time hs ht zone wide k low high cross cross' (number.trans number'.symm) with ⟨_, _, e⟩ | ⟨⟨n, hn, near⟩, _, e⟩
    · have : 104 * 1 ≤ 104 * k := Nat.mul_le_mul_left 104 some
      omega
    have := near.late
    have close : p ≤ i + 103 := by
      refine Nat.le_of_not_lt fun h => ?_
      have move := near.same (p - 103) (by omega) (by omega)
      rw [show p - 103 + 104 = p + 1 by omega] at move
      have move : (run (p + 1) a).pos = plus (jump s t (-1)) (run (p - 103) a).pos := by
        rw [move]
        exact Prod.ext (by simp only [plus, jump]; omega) (by simp only [plus, jump]; omega)
      have := value (-1) (run (p - 103) a).pos
      rw [← move] at this
      have := stay (p - 103) (by omega) (by omega)
      omega
    have back : ∀ g, g ≤ 103 → g ≤ p → g ≤ p' ∧ (run (p' - g) a).pos = plus (jump s t k) (run (p - g) a).pos := by
      intro g hg le
      cases g with
      | zero => exact ⟨Nat.zero_le _, congrArg Edge.src (again.1 0 (by omega))⟩
      | succ g =>
        obtain ⟨one, two⟩ := again.2 g (by omega)
        have := one.mpr (by omega)
        refine ⟨by omega, ?_⟩
        have := congrArg Edge.src (two this)
        rwa [show p' - 1 - g = p' - (g + 1) by omega, show p - 1 - g = p - (g + 1) by omega] at this
    obtain ⟨le, place⟩ := back (p - i) (by omega) (by omega)
    obtain ⟨_, place'⟩ := back 0 (by omega) (by omega)
    have := value k (run (p - 0) a).pos
    rw [← place'] at this
    simp only [Nat.sub_zero] at this
    exact ⟨p' - (p - i), p', by omega, by omega, by omega, by omega, by omega, by rw [place, show p - (p - i) = i by omega]⟩
  · -- The ant comes from below.
    obtain rfl := eq.symm
    have again := same_number hs ht zone wide k low high cross' cross (number'.trans number.symm)
    have e : p = p' + 104 * k := by
      rcases same_time hs ht zone wide k low high cross' cross (number'.trans number.symm) with ⟨_, _, e⟩ | ⟨_, _, e⟩
      · exact e
      · omega
    -- The crossing before.
    have before : 0 < (crossingsAlong a s t (w + 4 * k) i).length := by
      refine Nat.pos_of_ne_zero fun h => ?_
      have := list_length_mono a s t (w + 4 * k) (Nat.le_of_lt late)
      have := (same_side a s t (w + 4 * k) (Nat.le_of_lt late) (by omega)).mpr here
      omega
    obtain ⟨d, hd, crossd, numberd⟩ := nth_crossing a s t (w + 4 * k) ((crossingsAlong a s t (w + 4 * k) i).length - 1) i (by omega)
    obtain ⟨d', hd', crossd', numberd'⟩ := nth_crossing a s t w ((crossingsAlong a s t (w + 4 * k) i).length - 1) p' (by omega)
    have order : T ≤ d := by
      refine Nat.le_of_not_lt fun h => ?_
      have one := list_length_mono a s t (w + 4 * k) (show d + 1 ≤ T from h)
      rw [list_succ, case_yes crossd, List.length_append, List.length_singleton] at one
      have two := list_length_mono a s t (w + 4 * k) (Nat.le_of_lt late)
      have := (same_side a s t (w + 4 * k) (Nat.le_of_lt late) (by omega)).mpr here
      omega
    have endsd := ends_of hs ht crossd
    have after : ∀ n, d + 1 ≤ n → n ≤ i → along s t (run n a).pos < w + 4 * k := by
      intro n one two
      have h := list_length_mono a s t (w + 4 * k) one
      rw [list_succ, case_yes crossd, List.length_append, List.length_singleton] at h
      have := list_length_mono a s t (w + 4 * k) two
      exact (same_side a s t (w + 4 * k) two (by omega)).mpr here
    have first := after (d + 1) (Nat.le_refl _) (by omega)
    have close : p ≤ d + 103 := by
      refine Nat.le_of_not_lt fun h => ?_
      rcases same_time hs ht zone wide k low high crossd' crossd (numberd'.trans numberd.symm) with ⟨_, ⟨n, hn, near⟩, _⟩ | ⟨_, _, e⟩
      · have move := near.same d (by omega) (by omega)
        have move : (run (d + 104) a).pos = plus (jump s t 1) (run d a).pos := by
          rw [move]
          exact Prod.ext (by simp only [plus, jump]; omega) (by simp only [plus, jump]; omega)
        have := value 1 (run d a).pos
        rw [← move] at this
        by_cases g : d + 104 ≤ i
        · have := after (d + 104) (by omega) g
          omega
        · have := stay (d + 104) (by omega) (by omega)
          omega
      · omega
    have back : ∀ g, g ≤ 103 → g ≤ p' → g ≤ p ∧ (run (p - g) a).pos = plus (jump s t k) (run (p' - g) a).pos := by
      intro g hg le
      cases g with
      | zero => exact ⟨Nat.zero_le _, congrArg Edge.src (again.1 0 (by omega))⟩
      | succ g =>
        obtain ⟨one, two⟩ := again.2 g (by omega)
        have := one.mpr (by omega)
        refine ⟨by omega, ?_⟩
        have := congrArg Edge.src (two this)
        rwa [show p - 1 - g = p - (g + 1) by omega, show p' - 1 - g = p' - (g + 1) by omega] at this
    have room : p - i ≤ p' := by
      by_cases h : p - i = 0
      · omega
      · have := (again.2 (p - i - 1) (by omega)).1.mp (by omega)
        omega
    obtain ⟨_, place⟩ := back (p - i) (by omega) room
    have next := congrArg (fun e => e.dst.pos) (again.1 0 (by omega))
    have next : (run (p + 1) a).pos = plus (jump s t k) (run (p' + 1) a).pos := by rw [run_succ, run_succ]; exact next
    have := value k (run (p' + 1) a).pos
    rw [← next] at this
    refine ⟨p' - (p - i), p' + 1, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [show p - (p - i) = i by omega] at place
    rw [place, jump_jump, show -(k : Int) + k = 0 by omega]
    exact (still s t _).symm

end times

/-! ## Two sides of a walk glued together, and a later part of another walk -/

theorem steps_grow (part : Square → Bool) (a : World) {m n : Nat} (le : m ≤ n) :
    (stepsIn part a m).length ≤ (stepsIn part a n).length := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  rw [steps_add, List.length_append]
  omega

theorem steps_less {part : Square → Bool} {a : World} {m n : Nat} (on : part (run m a).pos = true) (less : m < n) :
    (stepsIn part a m).length < (stepsIn part a n).length := by
  have := steps_grow part a (show m + 1 ≤ n from less)
  rw [steps_succ, on, case_yes rfl, List.length_append, List.length_singleton] at this
  omega

/-- A step in a part is known by the number of the steps in this part before it. -/
theorem steps_unique {part : Square → Bool} {a : World} {m n : Nat} (on : part (run m a).pos = true)
    (on' : part (run n a).pos = true) (eq : (stepsIn part a m).length = (stepsIn part a n).length) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · have := steps_less on h
    omega
  · exact h
  · have := steps_less on' h
    omega

/-- Pieces of two walks that agree have the same number of steps in the two parts. -/
theorem steps_window {part part' : Square → Bool} {a b : World} {x y : Nat} (g : Nat)
    (same : ∀ f, f < g → part' (run (x + f) b).pos = part (run (y + f) a).pos) :
    (stepsIn part' b (x + g)).length + (stepsIn part a y).length =
      (stepsIn part a (y + g)).length + (stepsIn part' b x).length := by
  induction g with
  | zero => simp only [Nat.add_zero]; omega
  | succ g ih =>
    have := ih fun f hf => same f (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc, steps_succ, steps_succ, same g (by omega), List.length_append, List.length_append]
    cases part (run (y + g) a).pos <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_nil, List.length_singleton] <;>
      omega

/-- The squares before a step, in two walks that are close there. -/
theorem Close.back {s t J : Int} {a b : World} {i x : Nat} (close : Close s t J a i b x) (f : Nat) (hf : f ≤ 104) :
    (f ≤ x ↔ f ≤ i) ∧ (f ≤ x → (run (x - f) b).pos = plus (jump s t J) (run (i - f) a).pos) := by
  cases f with
  | zero => exact ⟨⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, fun _ => close.same_place⟩
  | succ f =>
    obtain ⟨one, two⟩ := close.2 f (by omega)
    refine ⟨by omega, fun h => ?_⟩
    have := congrArg Edge.src (two (by omega))
    rwa [show x - 1 - f = x - (f + 1) by omega, show i - 1 - f = i - (f + 1) by omega] at this

theorem last_below (a : World) {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (v : Int) {m n : Nat} (le : m ≤ n)
    (one : along s t (run m a).pos < v) (two : v ≤ along s t (run n a).pos) :
    ∃ e, m ≤ e ∧ e < n ∧ along s t (run e a).pos = v - 1 := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  induction d with
  | zero => exact absurd two (by rw [Nat.add_zero]; omega)
  | succ d ih =>
    by_cases h : v ≤ along s t (run (m + d) a).pos
    · obtain ⟨e, p, q, r⟩ := ih (by omega) h
      exact ⟨e, p, by omega, r⟩
    · have := step_near a (m + d) hs ht
      rw [Nat.add_assoc] at this
      exact ⟨m + d, by omega, by omega, by omega⟩

/-- No piece of a walk can repeat itself along both axes. -/
theorem two_ways {a c : World} {s t s' t' v v' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hs' : s' = 1 ∨ s' = -1)
    (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) {T y e : Nat} (same : ∀ n, n ≤ T → (run n c).pos = (run n a).pos)
    (one : RepeatsAlong a s t v) (on : along s t (run e a).pos = v) (two : RepeatsAlong c s' t' v')
    (on' : along s' t' (run y c).pos = v') (le : y ≤ e) (near : e ≤ y + 104) (early : e ≤ T) : False := by
  obtain ⟨late, σ, hσ, move⟩ := one e on
  obtain ⟨late', τ, hτ, move'⟩ := two y on'
  have p := move (e - 104) (by omega) (by omega)
  have q := move' (e - 104) (by omega) (by omega)
  rw [show e - 104 + 104 = e by omega] at p q
  rw [same e early, same (e - 104) (by omega), p] at q
  have x := congrArg Prod.fst q
  have y := congrArg Prod.snd q
  simp only [plus] at x y
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;>
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

/-- The walk `b` is glued together from two sides of the walk `a`: below the line `γ` from the steps below `α`, moved by `I`
periods, and from `γ` on from the steps from `β` on, moved by `J`. The crossings of `γ` keep the numbers that they have as
crossings of `α` and of `β`, and on the upper side the steps keep their numbers. -/
structure Glued (a b : World) (s t α β γ I J : Int) : Prop where
  out : ∀ x, along s t (run x b).pos < γ → ∃ i, along s t (run i a).pos < α ∧ Close s t I a i b x ∧
    (crossingsAlong b s t γ x).length = (crossingsAlong a s t α i).length
  on : ∀ x, γ ≤ along s t (run x b).pos → ∃ i, β ≤ along s t (run i a).pos ∧ Close s t J a i b x ∧
    (crossingsAlong b s t γ x).length = (crossingsAlong a s t β i).length ∧
      (stepsIn (fun z => decide (γ ≤ along s t z)) b x).length = (stepsIn (fun z => decide (β ≤ along s t z)) a i).length

/-- The walk `c` leaves the walk `a` at step `T`, the walk `d` leaves `b` at step `T'`, and from there on `d` is `c`, moved by `J`
periods. At these steps the ants are on the upper side, after the same number of steps there. -/
structure Leaves (a b c d : World) (s t β γ J : Int) (T T' : Nat) : Prop where
  old : ∀ n, n ≤ T → (run n c).pos = (run n a).pos
  new : ∀ n, n ≤ T' → (run n d).pos = (run n b).pos
  after : ∀ i, (run (T' + i) d).pos = plus (jump s t J) (run (T + i) c).pos
  steps : (stepsIn (fun z => decide (γ ≤ along s t z)) b T').length = (stepsIn (fun z => decide (β ≤ along s t z)) a T).length

/-- The 209 steps around step `x` of `d` are those around step `y` of `c`, moved by `v`, if `c` has made 104 steps before `y`. -/
def Follows (v : Square) (c : World) (y : Nat) (d : World) (x : Nat) : Prop :=
  104 ≤ y → 104 ≤ x ∧ ∀ e, e ≤ 209 → (run (x - 104 + e) d).pos = plus v (run (y - 104 + e) c).pos

/-- Every step of `b` on the value `c'` follows a step of `a` on the value `c`. -/
def Takes (a b : World) (s t c c' : Int) : Prop :=
  ∀ x, along s t (run x b).pos = c' → ∃ y v, along s t (run y a).pos = c ∧ Follows v a y b x

theorem Takes.trans {a b c : World} {s t u u' u'' : Int} (one : Takes a b s t u u') (two : Takes b c s t u' u'') :
    Takes a c s t u u'' := by
  intro x on
  obtain ⟨y, v, on, follows⟩ := two x on
  obtain ⟨z, w, on, follows'⟩ := one y on
  refine ⟨z, plus v w, on, fun late => ?_⟩
  obtain ⟨late, one⟩ := follows' late
  obtain ⟨late, two⟩ := follows late
  exact ⟨late, fun e he => by rw [two e he, one e he, plus_assoc]⟩

theorem Takes.repeats {a b : World} {s t c c' : Int} (takes : Takes a b s t c c') (clean : RepeatsAlong a s t c) :
    RepeatsAlong b s t c' := by
  intro x on
  obtain ⟨i, v, on', follows⟩ := takes x on
  obtain ⟨late, σ, sign, period⟩ := clean i on'
  obtain ⟨late', place⟩ := follows late
  refine ⟨late', σ, sign, fun j lo hi => ?_⟩
  have one := place (j - (x - 104)) (by omega)
  have two := place (j - (x - 104) + 104) (by omega)
  rw [show x - 104 + (j - (x - 104)) = j by omega] at one
  rw [show x - 104 + (j - (x - 104) + 104) = j + 104 by omega,
    show i - 104 + (j - (x - 104) + 104) = i - 104 + (j - (x - 104)) + 104 by omega,
    period (i - 104 + (j - (x - 104))) (by omega) (by omega)] at two
  rw [one, two, plus_assoc]

theorem Takes.clean {a b : World} {s t c c' : Int} (takes : Takes a b s t c c') (clean : CleanAlong a s t c) :
    CleanAlong b s t c' := by
  intro x on
  obtain ⟨i, v, on', follows⟩ := takes x on
  obtain ⟨late, h, p, sign, turns⟩ := clean i on'
  obtain ⟨late', place⟩ := follows late
  refine ⟨late', h, p, sign, fun e he => ?_⟩
  rw [← turns e he]
  have one := place e (by omega)
  have two := place (e + 1) (by omega)
  rw [← Nat.add_assoc, ← Nat.add_assoc, pos_succ, pos_succ a (i - 104 + e), one, plus_assoc] at two
  exact unit_inj _ _ (plus_cancel.mp (plus_cancel.mp two))

section glued

variable {a b c d : World} {s t α β γ I J : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
  (glued : Glued a b s t α β γ I J) (width : 4 * J = γ - β) {T T' : Nat} (leaves : Leaves a b c d s t β γ J T T')
  (above : β ≤ along s t (run T a).pos)

include hs ht glued width leaves above

/-- At the steps `T` and `T'` the two old walks are close, with the same number of crossings. -/
theorem Glued.meets : γ ≤ along s t (run T' b).pos ∧ Close s t J a T b T' ∧
    (crossingsAlong b s t γ T').length = (crossingsAlong a s t β T).length := by
  have place : (run T' b).pos = plus (jump s t J) (run T a).pos := by
    have := leaves.after 0
    rw [Nat.add_zero, Nat.add_zero, leaves.old T (Nat.le_refl T), leaves.new T' (Nat.le_refl T')] at this
    exact this
  have value := along_moved hs ht J (run T a).pos
  rw [← place] at value
  obtain ⟨i, side, close, number, steps⟩ := glued.on T' (by omega)
  obtain rfl : i = T := steps_unique (part := fun z => decide (β ≤ along s t z)) (decide_eq_true side) (decide_eq_true above)
    (steps.symm.trans leaves.steps)
  exact ⟨by omega, close, number⟩

/-- Every step of `d` on the upper side, and every step from `T'` on, follows a step of `c`. -/
theorem Glued.upper (x : Nat) (side : x < T' → γ ≤ along s t (run x b).pos) :
    ∃ y, (run x d).pos = plus (jump s t J) (run y c).pos ∧ Follows (jump s t J) c y d x := by
  obtain ⟨on, meet, _⟩ := glued.meets hs ht width leaves above
  by_cases h : T' ≤ x
  · obtain ⟨j, rfl⟩ := Nat.le.dest h
    refine ⟨T + j, leaves.after j, fun late => ?_⟩
    have least : 104 ≤ T' + j := by
      by_cases g : T ≤ 104
      · have := (meet.back T g).1.mpr (Nat.le_refl T)
        omega
      · have := (meet.back 104 (Nat.le_refl _)).1.mpr (by omega)
        omega
    refine ⟨least, fun e he => ?_⟩
    by_cases g : T' ≤ T' + j - 104 + e
    · obtain ⟨l, hl⟩ := Nat.le.dest g
      have : T + j - 104 + e = T + l := by omega
      rw [← hl, this]
      exact leaves.after l
    · have near := meet.back (T' - (T' + j - 104 + e)) (by omega)
      have le := near.1.mp (by omega)
      have := near.2 (by omega)
      rw [show T' - (T' - (T' + j - 104 + e)) = T' + j - 104 + e by omega,
        show T - (T' - (T' + j - 104 + e)) = T + j - 104 + e by omega] at this
      rw [leaves.new _ (by omega), leaves.old _ (by omega), this]
  · have h : x < T' := Nat.lt_of_not_le h
    have on' := side h
    obtain ⟨i, side', close, _, steps⟩ := glued.on x on'
    have before : i < T := by
      refine Nat.lt_of_not_le fun g => ?_
      have one := steps_less (part := fun z => decide (γ ≤ along s t z)) (a := b) (decide_eq_true on') h
      have two := steps_grow (fun z => decide (β ≤ along s t z)) a g
      have := leaves.steps
      omega
    -- Near the end both steps are equally far from it.
    have parts : ∀ z, decide (γ ≤ along s t (plus (jump s t J) z)) = decide (β ≤ along s t z) := by
      intro z
      have := along_moved hs ht J z
      exact decide_eq_decide.mpr (by omega)
    have count : ∀ g, g ≤ 104 → g ≤ T' → (stepsIn (fun z => decide (γ ≤ along s t z)) b (T' - g)).length =
        (stepsIn (fun z => decide (β ≤ along s t z)) a (T - g)).length := by
      intro g hg le
      have le' := (meet.back g hg).1.mp le
      have := steps_window (part := fun z => decide (β ≤ along s t z)) (part' := fun z => decide (γ ≤ along s t z)) (a := a) (b := b)
        (x := T' - g) (y := T - g) g fun f hf => by
          have := (meet.back (g - f) (by omega)).2 (by omega)
          rw [show T' - (g - f) = T' - g + f by omega, show T - (g - f) = T - g + f by omega] at this
          rw [this]
          exact parts _
      rw [show T' - g + g = T' by omega, show T - g + g = T by omega] at this
      have := leaves.steps
      omega
    have equal : T' ≤ x + 104 ∨ T ≤ i + 104 → T' - x = T - i := by
      rintro (g | g)
      · have eq := count (T' - x) (by omega) (by omega)
        have near := meet.back (T' - x) (by omega)
        have le := near.1.mp (by omega)
        have place := near.2 (by omega)
        rw [show T' - (T' - x) = x by omega] at eq place
        have := along_moved hs ht J (run (T - (T' - x)) a).pos
        rw [← place] at this
        have := steps_unique (part := fun z => decide (β ≤ along s t z)) (a := a) (decide_eq_true side')
          (decide_eq_true (show β ≤ along s t (run (T - (T' - x)) a).pos by omega)) (steps.symm.trans eq)
        omega
      · have near := meet.back (T - i) (by omega)
        have le := near.1.mpr (by omega)
        have eq := count (T - i) (by omega) le
        have place := near.2 le
        rw [show T - (T - i) = i by omega] at eq place
        have := along_moved hs ht J (run i a).pos
        rw [← place] at this
        have := steps_unique (part := fun z => decide (γ ≤ along s t z)) (a := b) (decide_eq_true on')
          (decide_eq_true (show γ ≤ along s t (run (T' - (T - i)) b).pos by omega)) (steps.trans eq.symm)
        omega
    refine ⟨i, by rw [leaves.new x (by omega), leaves.old i (by omega), close.same_place], fun late => ?_⟩
    obtain ⟨late', place⟩ := close.places late
    refine ⟨late', fun e he => ?_⟩
    by_cases g : x - 104 + e ≤ T' ∧ i - 104 + e ≤ T
    · rw [leaves.new _ g.1, leaves.old _ g.2, place e he]
    · have eq := equal (by omega)
      obtain ⟨l, hl⟩ : ∃ l, x - 104 + e = T' + l := ⟨x - 104 + e - T', by omega⟩
      rw [hl, show i - 104 + e = T + l by omega]
      exact leaves.after l

/-- A step of `d` on the lower side before `T'` follows a step of `c` as well, if its value on the other axis is clean for `c`. -/
theorem Glued.lower {lo hi w : Int} {k : Nat} (zone : ∀ v, lo ≤ v → v ≤ hi → RepeatsAlong a s t v) (wide : lo + 4 ≤ hi)
    (some : 0 < k) (low : lo ≤ w) (high : w + 4 * k ≤ hi + 1) (same : SameListAlong a s t w (w + 4 * k))
    (which : (α = w ∧ β = w + 4 * k ∧ J - I = -k) ∨ (α = w + 4 * k ∧ β = w ∧ J - I = k))
    (top : w + 4 * k ≤ along s t (run T a).pos) {s' t' : Int} (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1)
    (other : s' * t' = -(s * t)) {v : Int} (clean : RepeatsAlong c s' t' v) (x : Nat) (early : x < T')
    (side : along s t (run x b).pos < γ) (value : along s' t' (run x d).pos = v) :
    ∃ y, along s' t' (run y c).pos = v ∧ Follows (jump s t I) c y d x := by
  obtain ⟨on, meet, number⟩ := glued.meets hs ht width leaves above
  obtain ⟨i, side', close, count⟩ := glued.out x side
  rw [leaves.new x (by omega)] at value
  have still := fun J z => still_value hs ht hs' ht' other J z
  -- A step of `c` on the value `v` shortly before `T`, from which the ant still climbs over the strip.
  have clash : ∀ y, y ≤ T → T ≤ y + 104 → along s t (run y a).pos < w + 4 * k → along s' t' (run y a).pos = v → False := by
    intro y le near under here
    obtain ⟨e, p, q, r⟩ := last_below a hs ht (w + 4 * k) le under top
    exact two_ways hs ht hs' ht' other leaves.old (zone _ (by omega) (by omega)) r clean
      (by rw [leaves.old y le]; exact here) p (by omega) (by omega)
  have here : along s' t' (run i a).pos = v := by rw [← value, close.same_place, still]
  -- The step is not less than 105 steps before `T'`.
  have far : x + 105 ≤ T' := by
    refine Nat.le_of_not_lt fun h => ?_
    have near := meet.back (T' - x) (by omega)
    have le := near.1.mp (by omega)
    have place := near.2 (by omega)
    rw [show T' - (T' - x) = x by omega] at place
    have move := along_moved hs ht J (run (T - (T' - x)) a).pos
    rw [← place] at move
    refine clash (T - (T' - x)) (by omega) (by omega) ?_ ?_
    · rcases which with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
    · rw [← value, place, still]
  have far' : i + 105 ≤ T := by
    refine Nat.le_of_not_lt fun h => ?_
    by_cases le : i ≤ T
    · exact clash i le (by omega) (by rcases which with ⟨h, _⟩ | ⟨h, _⟩ <;> omega) here
    · -- The step is made too late.
      have less := count_less b s t γ (Nat.le_of_lt early) side on
      obtain ⟨y, e, p, q, r, u, u', place⟩ := made_before hs ht zone wide some low high same (α := α) (β := β) (J := I - J)
        (by rcases which with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
            · exact Or.inl ⟨h, h', by omega⟩
            · exact Or.inr ⟨h, h', by omega⟩) top (by omega) side' (by omega)
      refine two_ways hs ht hs' ht' other leaves.old (zone _ (by omega) (by omega)) rfl clean ?_ p q r
      rw [leaves.old y (by omega), place, still, here]
  refine ⟨i, by rw [leaves.old i (by omega), here], fun late => ?_⟩
  obtain ⟨late', place⟩ := close.places late
  exact ⟨late', fun e he => by rw [leaves.new _ (by omega), leaves.old _ (by omega), place e he]⟩

end glued

/-! ## One cut -/

theorem flip_value (s t : Int) (z : Square) : along (-s) (-t) z = -along s t z := by
  unfold along
  rw [Int.neg_mul, Int.neg_mul]
  omega

theorem flip_jump (s t J : Int) : jump (-s) (-t) J = jump s t (-J) := by
  unfold jump
  exact Prod.ext (by simp only [Int.mul_neg, Int.neg_mul]) (by simp only [Int.mul_neg, Int.neg_mul])

theorem flip_repeats {a : World} {s t c : Int} : RepeatsAlong a (-s) (-t) (-c) ↔ RepeatsAlong a s t c := by
  have shift : ∀ σ : Int, ((2 * -s * -σ, 2 * -t * -σ) : Square) = (2 * s * σ, 2 * t * σ) := by
    intro σ
    refine Prod.ext ?_ ?_ <;> simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  constructor
  · intro h n on
    obtain ⟨late, σ, sign, move⟩ := h n (by rw [flip_value, on])
    exact ⟨late, -σ, by omega, fun i lo hi => by rw [move i lo hi, ← shift, Int.neg_neg]⟩
  · intro h n on
    obtain ⟨late, σ, sign, move⟩ := h n (by rw [flip_value] at on; omega)
    exact ⟨late, -σ, by omega, fun i lo hi => by rw [move i lo hi, shift]⟩

theorem flip_takes {a b : World} {s t c c' : Int} (h : Takes a b (-s) (-t) (-c) (-c')) : Takes a b s t c c' := by
  intro x on
  obtain ⟨y, v, on, follows⟩ := h x (by rw [flip_value, on])
  exact ⟨y, v, by rw [flip_value] at on; omega, follows⟩

theorem same_turn {a : World} {s t v v' : Int} (h : SameListAlong a s t v v') : SameListAlong a s t v' v := by
  obtain ⟨N, all⟩ := h
  exact ⟨N, fun n hn => ⟨(all n hn).2.1, (all n hn).1, (all n hn).2.2.symm⟩⟩

/-- A line with a finite list is crossed for the last time at some step. -/
theorem last_of_same {a : World} {s t v v' : Int} (h : SameListAlong a s t v v') : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong a s t v n := by
  obtain ⟨N, all⟩ := h
  refine ⟨N, fun n hn cross => ?_⟩
  have := congrArg List.length ((all (n + 1) (by omega)).1.trans (all n hn).1.symm)
  rw [list_succ, case_yes cross, List.length_append, List.length_singleton] at this
  omega

/-- Two sides of a walk, glued together at one line, with the numbers of the steps on both sides. -/
structure Halves (a b : World) (s t α β J : Int) : Prop where
  low : ∀ x, along s t (run x b).pos < α → ∃ i, along s t (run i a).pos < α ∧ Close s t 0 a i b x ∧
    (crossingsAlong b s t α x).length = (crossingsAlong a s t α i).length ∧
      (stepsIn (fun z => decide (along s t z < α)) b x).length = (stepsIn (fun z => decide (along s t z < α)) a i).length
  high : ∀ x, α ≤ along s t (run x b).pos → ∃ i, β ≤ along s t (run i a).pos ∧ Close s t J a i b x ∧
    (crossingsAlong b s t α x).length = (crossingsAlong a s t β i).length ∧
      (stepsIn (fun z => decide (α ≤ along s t z)) b x).length = (stepsIn (fun z => decide (β ≤ along s t z)) a i).length

theorem Halves.above {a b : World} {s t α β J : Int} (h : Halves a b s t α β J) : Glued a b s t α β α 0 J where
  out x hx := by
    obtain ⟨i, one, two, three, _⟩ := h.low x hx
    exact ⟨i, one, two, three⟩
  on := h.high

theorem Halves.beneath {a b : World} {s t α β J : Int} (h : Halves a b s t α β J) :
    Glued a b (-s) (-t) (1 - β) (1 - α) (1 - α) (-J) 0 where
  out x hx := by
    rw [flip_value] at hx
    obtain ⟨i, one, two, three, _⟩ := h.high x (by omega)
    refine ⟨i, by rw [flip_value]; omega, ?_, ?_⟩
    · unfold Close at two ⊢
      rw [flip_jump, Int.neg_neg]
      exact two
    · rw [list_flip, list_flip, List.length_map, List.length_map, Int.sub_sub_self, Int.sub_sub_self, three]
  on x hx := by
    rw [flip_value] at hx
    obtain ⟨i, one, two, three, four⟩ := h.low x (by omega)
    refine ⟨i, by rw [flip_value]; omega, ?_, ?_, ?_⟩
    · unfold Close at two ⊢
      rw [flip_jump, Int.neg_zero]
      exact two
    · rw [list_flip, list_flip, List.length_map, List.length_map, Int.sub_sub_self, three]
    · have parts : (fun z => decide (1 - α ≤ along (-s) (-t) z)) = fun z => decide (along s t z < α) :=
        funext fun z => decide_eq_decide.mpr (by rw [flip_value]; omega)
      rw [parts, four]

/-- Without the strip, and with two copies of it, the new walk is glued together from two sides of the old one. -/
theorem halves (P : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start P) s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (below : 0 < w) (free : EmptyAlong P s t w k)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start P) s t w n) (some : 0 < k) :
    Halves (start P) (start (copiesAlong P s t w k 0)) s t w (w + 4 * k) (-k) ∧
      Halves (start P) (start (copiesAlong P s t w k 2)) s t (w + 4 * k) w k := by
  have close := close_edges P s t hs ht lo hi zone wide w k low high below free last
  have value := along_moved hs ht
  have count : ∀ (a : World) (v : Int) (n : Nat), (crossingsAlong a s t v n).length = (word (side s t v) n a).length := by
    intro a v n
    rw [list_word, List.length_map]
  have steps : ∀ (part : Square → Bool) (a : World) (n : Nat), (stepsIn part a n).length =
      ((path n a).filter fun e => part e.src).length := by
    intro part a n
    rw [steps_path, List.length_map]
  have none : ((0 : Nat) : Int) * k = 0 := by omega
  have less : ((0 : Nat) : Int) - 1 = -1 := rfl
  have two : ((2 : Nat) : Int) - 1 = 1 := rfl
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨i, J, move, near, rank⟩ := close 0 x
    have rank := rank some
    have place := value J (run i (start P)).pos
    rw [← near.same_place] at place
    rcases move with ⟨h, rfl⟩ | ⟨_, j, hj, _⟩ | ⟨h, rfl⟩
    · refine ⟨i, h, near, ?_, ?_⟩
      · rw [count, count, rank.none rfl, case_yes h]
      · rw [steps, steps]
        exact congrArg List.length (rank.low h)
    · omega
    · rw [less] at place
      omega
  · obtain ⟨i, J, move, near, rank⟩ := close 0 x
    have rank := rank some
    have place := value J (run i (start P)).pos
    rw [← near.same_place] at place
    rcases move with ⟨h, rfl⟩ | ⟨_, j, hj, _⟩ | ⟨h, rfl⟩
    · omega
    · omega
    · refine ⟨i, h, by rwa [less, Int.neg_mul, Int.one_mul] at near, ?_, ?_⟩
      · rw [count, count, rank.none rfl, case_no (by omega)]
      · rw [steps, steps]
        have := congrArg List.length (rank.high h)
        rw [List.length_map, none] at this
        simpa using this
  · obtain ⟨i, J, move, near, rank⟩ := close 2 x
    have rank := rank some
    have place := value J (run i (start P)).pos
    rw [← near.same_place] at place
    have zero : along s t (run i (start P)).pos < w + 4 * k ∧ J = 0 := by
      rcases move with ⟨h, rfl⟩ | ⟨⟨h, h'⟩, j, hj, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨by omega, rfl⟩
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact ⟨h', none⟩
        · omega
      · rw [two] at place
        omega
    obtain ⟨h, rfl⟩ := zero
    refine ⟨i, h, near, ?_, ?_⟩
    · rw [count, count, rank.two rfl, case_yes rfl]
    · rw [steps, steps]
      exact congrArg List.length (rank.first (by omega) h rfl)
  · obtain ⟨i, J, move, near, rank⟩ := close 2 x
    have rank := rank some
    have place := value J (run i (start P)).pos
    rw [← near.same_place] at place
    have one : w ≤ along s t (run i (start P)).pos ∧ J = k := by
      rcases move with ⟨h, rfl⟩ | ⟨⟨h, h'⟩, j, hj, rfl⟩ | ⟨h, rfl⟩
      · omega
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · omega
        · exact ⟨h, by omega⟩
      · exact ⟨by omega, by rw [two]; omega⟩
    obtain ⟨h, rfl⟩ := one
    refine ⟨i, h, near, ?_, ?_⟩
    · rw [count, count, rank.two rfl, case_no (by omega)]
    · rw [steps, steps]
      have := congrArg List.length (rank.last (by omega) h (by rw [two]; omega))
      rw [List.length_map, two, Int.one_mul] at this
      exact this

/-- **Part (3) for one cut.** -/
theorem Glued.takes {a b c d : World} {s t α β γ I J : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (glued : Glued a b s t α β γ I J) (width : 4 * J = γ - β) {T T' : Nat} (leaves : Leaves a b c d s t β γ J T T')
    {lo hi w : Int} {k : Nat} (zone : ∀ v, lo ≤ v → v ≤ hi → RepeatsAlong a s t v) (wide : lo + 4 ≤ hi)
    (some : 0 < k) (low : lo ≤ w) (high : w + 4 * k ≤ hi + 1) (same : SameListAlong a s t w (w + 4 * k))
    (which : (α = w ∧ β = w + 4 * k ∧ J - I = -k) ∨ (α = w + 4 * k ∧ β = w ∧ J - I = k))
    (top : w + 4 * k ≤ along s t (run T a).pos) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ v, RepeatsAlong c s' t' v →
        Takes c d s' t' v v) ∧
      ∀ v, γ ≤ v + 4 * J → Takes c d s t v (v + 4 * J) := by
  have above : β ≤ along s t (run T a).pos := by rcases which with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  refine ⟨fun s' t' hs' ht' other v clean x on => ?_, fun v hv x on => ?_⟩
  · by_cases h : x < T' ∧ along s t (run x b).pos < γ
    · obtain ⟨y, one, two⟩ := glued.lower hs ht width leaves above zone wide some low high same which top hs' ht' other clean x
        h.1 h.2 on
      exact ⟨y, _, one, two⟩
    · obtain ⟨y, one, two⟩ := glued.upper hs ht width leaves above x fun g => by omega
      exact ⟨y, _, by rw [← on, one, still_value hs ht hs' ht' other], two⟩
  · obtain ⟨y, one, two⟩ := glued.upper hs ht width leaves above x fun g => by rw [← leaves.new x (by omega)]; omega
    have := along_moved hs ht J (run y c).pos
    rw [← one] at this
    exact ⟨y, _, by omega, two⟩

/-- Part (3) without the strip and with two copies of it. -/
theorem NoContact.cut {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) (some : 0 < k) (which : m = 0 ∨ m = 2) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
        Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c c) ∧
      ∀ c, (if up then w + 4 * k ≤ c else c < w) →
        Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s t c (c + 4 * move k m up) := by
  obtain ⟨hs, ht⟩ := h.signs
  obtain ⟨list, T', first', before, _, later', on⟩ := h.matched
  have parts := halves P s t hs ht lo hi h.zone h.wide w k h.low h.high h.below h.free (last_of_same h.same) some
  have away : ∀ z ∈ q :: Q, ∀ n, n < T → (run n (start P)).pos ≠ z := by
    intro z hz n hn
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.first.2 n hn
    · exact h.later z hz n (by omega)
  have away' : ∀ y ∈ (q :: Q).map (plus (periods s t (move k m up))), ∀ n, n < T' →
      (run n (start (copiesAlong P s t w k m))).pos ≠ y := by
    intro y hy n hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hz with rfl | hz
    · exact first'.2 n hn
    · exact later' z hz n (by omega)
  have old := fun n hn => (until_squares P (q :: Q) T away n hn).1
  have new := fun n hn => (until_squares (copiesAlong P s t w k m) _ T' away' n hn).1
  rw [← list] at new
  have after := fun i => (on i).pos
  have count := congrArg List.length before
  rw [List.length_map] at count
  have near := h.near q List.mem_cons_self
  cases up with
  | true =>
    unfold OnSide at near count
    simp only [ite_true] at near count ⊢
    have top : w + 4 * k ≤ along s t (run T (start P)).pos := by rw [h.first.1]; exact near
    rcases which with rfl | rfl
    · have e : move k 0 true = -k := by unfold move; simp only [ite_true]; rw [show ((0 : Nat) : Int) - 1 = -1 from rfl]; omega
      have l : newLine w k 0 true = w := by unfold newLine; simp
      have l' : oldLine w k 0 true = w + 4 * k := by unfold oldLine; simp
      rw [e] at after
      rw [l, l'] at count
      rw [e]
      have := parts.1.above.takes hs ht (by omega) ⟨old, new, after, count⟩ h.zone h.wide some h.low h.high h.same
        (Or.inl ⟨rfl, rfl, by omega⟩) top
      exact ⟨this.1, fun c hc => this.2 c (by omega)⟩
    · have e : move k 2 true = k := by unfold move; simp only [ite_true]; rw [show ((2 : Nat) : Int) - 1 = 1 from rfl]; omega
      have l : newLine w k 2 true = w + 4 * k := by
        unfold newLine; simp only [ite_true]; rw [show ((2 - 1 : Nat) : Int) = 1 from rfl]; omega
      have l' : oldLine w k 2 true = w := by unfold oldLine; simp
      rw [e] at after
      rw [l, l'] at count
      rw [e]
      have := parts.2.above.takes hs ht (by omega) ⟨old, new, after, count⟩ h.zone h.wide some h.low h.high h.same
        (Or.inr ⟨rfl, rfl, by omega⟩) top
      exact ⟨this.1, fun c hc => this.2 c (by omega)⟩
  | false =>
    unfold OnSide at near count
    simp only [Bool.false_eq_true, ite_false] at near count ⊢
    have hs' : -s = 1 ∨ -s = -1 := by omega
    have ht' : -t = 1 ∨ -t = -1 := by omega
    have e : move k m false = 0 := rfl
    rw [e] at after ⊢
    have after : ∀ i, (run (T' + i) (start (copiesAlong (P ++ q :: Q) s t w k m))).pos =
        plus (jump (-s) (-t) 0) (run (T + i) (start (P ++ q :: Q))).pos := by
      intro i
      rw [flip_jump, Int.neg_zero]
      exact after i
    have zone : ∀ v, -hi ≤ v → v ≤ -lo → RepeatsAlong (start P) (-s) (-t) v := by
      intro v one two
      have := flip_repeats.mpr (h.zone (-v) (by omega) (by omega))
      rwa [Int.neg_neg] at this
    have bottom : 1 - (w + 4 * k) + 4 * k = 1 - w := by omega
    have same : SameListAlong (start P) (-s) (-t) (1 - (w + 4 * k)) (1 - (w + 4 * k) + 4 * k) := by
      rw [bottom, flip_same, Int.sub_sub_self, Int.sub_sub_self]
      exact same_turn h.same
    have wide := h.wide
    have low := h.low
    have high := h.high
    have top : 1 - (w + 4 * k) + 4 * k ≤ along (-s) (-t) (run T (start P)).pos := by rw [flip_value, h.first.1]; omega
    have sides : ∀ v : Int, (fun z => decide (1 - v ≤ along (-s) (-t) z)) = fun z => decide (along s t z < v) := by
      intro v
      exact funext fun z => decide_eq_decide.mpr (by rw [flip_value]; omega)
    have finish : ∀ v, v = w ∨ v = w + 4 * k → (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(-s * -t) →
          ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
            Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c c) ∧
        (∀ c, 1 - v ≤ c + 4 * 0 →
          Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) (-s) (-t) c (c + 4 * 0)) →
        (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
            Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c c) ∧
          ∀ c, c < w → Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s t c (c + 4 * 0) := by
      intro v hv both
      refine ⟨fun s' t' hs' ht' other => both.1 s' t' hs' ht' (by rw [Int.neg_mul_neg]; exact other), fun c hc => ?_⟩
      have := both.2 (-c) (by omega)
      rw [Int.mul_zero, Int.add_zero] at this ⊢
      exact flip_takes this
    rcases which with rfl | rfl
    · have l : newLine w k 0 false = w := by unfold newLine; simp
      have l' : oldLine w k 0 false = w := by unfold oldLine; simp
      rw [l, l'] at count
      exact finish w (Or.inl rfl) (parts.1.beneath.takes hs' ht' (by omega)
        ⟨old, new, after, by rw [sides]; exact count⟩ zone (by omega) some (by omega) (by omega) same
        (Or.inl ⟨rfl, by omega, by omega⟩) top)
    · have l : newLine w k 2 false = w + 4 * k := by unfold newLine; simp
      have l' : oldLine w k 2 false = w + 4 * k := by unfold oldLine; simp
      rw [l, l'] at count
      exact finish (w + 4 * k) (Or.inr rfl) (parts.2.beneath.takes hs' ht' (by omega)
        ⟨old, new, after, by rw [sides]; exact count⟩ zone (by omega) some (by omega) (by omega) same
        (Or.inr ⟨by omega, rfl, by omega⟩) top)

/-! ## More copies -/

/-- If two walks make the same steps in two parts, and the first one changes the side only finitely often, then so does the
second one. -/
theorem last_of_steps {a b : World} {part part' : Square → Bool} {v : Square} (parts : ∀ z, part' (plus v z) = part z)
    (same : SameSteps a part b part' v) (last : ∃ N, ∀ n, N ≤ n → part (run n a).pos = part (run (n + 1) a).pos) :
    ∃ N, ∀ n, N ≤ n → part' (run n b).pos = part' (run (n + 1) b).pos := by
  obtain ⟨N, last⟩ := last
  -- A late step in the part leads to a square of the part.
  have goes : ∀ x, (stepsIn part a N).length ≤ (stepsIn part' b x).length → part' (run x b).pos = true →
      part' (run (x + 1) b).pos = true := by
    intro x many on
    obtain ⟨n, hn⟩ := same.2 (x + 1)
    rw [steps_succ, on, case_yes rfl] at hn
    rcases List.map_eq_append_iff.mp hn.symm with ⟨L, R, whole, left, right⟩
    obtain ⟨e, rfl, he⟩ := List.map_eq_singleton_iff.mp right
    obtain ⟨i, _, before, here, next⟩ := steps_last _ _ _ _ _ whole
    have he : (plus v e.1, plus v e.2) = ((run x b).pos, (run (x + 1) b).pos) := he
    have one : plus v (run i a).pos = (run x b).pos := by rw [here]; exact congrArg Prod.fst he
    have two : plus v (run (i + 1) a).pos = (run (x + 1) b).pos := by rw [next]; exact congrArg Prod.snd he
    have on' : part (run i a).pos = true := by rw [← parts, one]; exact on
    have late : N ≤ i := by
      refine Nat.le_of_not_lt fun g => ?_
      have := steps_less on' g
      rw [before, ← List.length_map (as := L) (f := fun e : Square × Square => (plus v e.1, plus v e.2)), left] at this
      omega
    rw [← two, parts, ← last i late]
    exact on'
  by_cases h : ∃ x, (stepsIn part a N).length ≤ (stepsIn part' b x).length ∧ part' (run x b).pos = true
  · obtain ⟨x, many, on⟩ := h
    have all : ∀ d, part' (run (x + d) b).pos = true := by
      intro d
      induction d with
      | zero => exact on
      | succ d ih => exact goes (x + d) (Nat.le_trans many (steps_grow part' b (by omega))) ih
    refine ⟨x, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.le.dest hn
    rw [all d, Nat.add_assoc, all (d + 1)]
  · -- There are only finitely many steps in the part.
    have few : ∀ x, part' (run x b).pos = true → (stepsIn part' b x).length < (stepsIn part a N).length := fun x on =>
      Nat.lt_of_not_le fun g => h ⟨x, g, on⟩
    have ends : ∃ M, ∀ n, M ≤ n → part' (run n b).pos = false := by
      refine Classical.byContradiction fun no => ?_
      have more : ∀ j, ∃ n, j ≤ (stepsIn part' b n).length := by
        intro j
        induction j with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ j ih =>
          obtain ⟨n, hn⟩ := ih
          refine Classical.byContradiction fun g => no ⟨n, fun l hl => ?_⟩
          cases on : part' (run l b).pos with
          | false => rfl
          | true =>
            have := steps_less on (show l < l + 1 by omega)
            have := steps_grow part' b hl
            exact absurd ⟨l + 1, by omega⟩ g
      obtain ⟨n, hn⟩ := more ((stepsIn part a N).length + 1)
      refine no ⟨n, fun l hl => ?_⟩
      cases on : part' (run l b).pos with
      | false => rfl
      | true =>
        have := few l on
        have := steps_grow part' b hl
        omega
    obtain ⟨M, out⟩ := ends
    exact ⟨M, fun n hn => by rw [out n hn, out (n + 1) (by omega)]⟩

/-- The strip that is repeated next: the highest copy if `q` lies above, the lowest one if `q` lies below. -/
def nextLine (w : Int) (k m : Nat) (up : Bool) : Int := if up then w + 4 * (((m : Int) - 1) * k) else w

/-- The copy of the strip in which a value lies. -/
theorem in_copy (w c : Int) (k m : Nat) (some : 0 < m) (low : w ≤ c) (high : c < w + 4 * k + 4 * (((m : Int) - 1) * k)) :
    ∃ j : Nat, j < m ∧ w + 4 * ((j : Int) * k) ≤ c ∧ c < w + 4 * ((j : Int) * k) + 4 * k := by
  induction m with
  | zero => exact absurd some (by omega)
  | succ m ih =>
    rw [show ((m + 1 : Nat) : Int) - 1 = m by omega] at high
    by_cases top : w + 4 * ((m : Int) * k) ≤ c
    · exact ⟨m, by omega, top, by omega⟩
    · cases m with
      | zero => exact absurd (show w + 4 * (((0 : Nat) : Int) * k) ≤ c by omega) top
      | succ m =>
        have e : ((m + 1 : Nat) : Int) * k = (m : Int) * k + k := by
          rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul]
        obtain ⟨j, hj, rest⟩ := ih (by omega) (by rw [show ((m + 1 : Nat) : Int) - 1 = m by omega]; omega)
        exact ⟨j, by omega, rest⟩

/-- With `m ≥ 1` copies of the strip, one of the copies is again a strip without contact. -/
theorem NoContact.again {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) (some : 0 < m) :
    ∃ T', NoContact (copiesAlong P s t w k m) (plus (periods s t (move k m up)) q) (Q.map (plus (periods s t (move k m up)))) s t lo
      (hi + 4 * (((m : Int) - 1) * k)) (nextLine w k m up) k 2 T' up := by
  obtain ⟨hs, ht⟩ := h.signs
  obtain ⟨list, T', first', _, _, later', on⟩ := h.matched
  have wide := h.wide
  have low := h.low
  have high := h.high
  have below := h.below
  have more : 0 ≤ ((m : Int) - 1) * k := Int.mul_nonneg (by omega) (by omega)
  have value := along_moved hs ht
  have zero : m ≠ 0 := by omega
  have repeats := (repeats_copies P s t hs ht lo hi h.zone wide w k low high below h.free (last_of_same h.same) m).2
  have zone : ∀ c, lo ≤ c → c ≤ hi + 4 * (((m : Int) - 1) * k) →
      RepeatsAlong (start (copiesAlong P s t w k m)) s t c := by
    intro c one two
    by_cases g : c < w
    · exact repeats c c (h.zone c one (by omega)) (Or.inl ⟨g, rfl⟩)
    · by_cases g' : w + 4 * k + 4 * (((m : Int) - 1) * k) ≤ c
      · exact repeats (c - 4 * (((m : Int) - 1) * k)) c (h.zone _ (by omega) (by omega)) (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · -- The copy in which `c` lies.
        obtain ⟨j, hj, one', two'⟩ := in_copy w c k m some (by omega) (by omega)
        exact repeats (c - 4 * ((j : Int) * k)) c (h.zone _ (by omega) (by omega))
          (Or.inr (Or.inl ⟨by omega, by omega, j, hj, by omega⟩))
  have crossing : ∀ {a : World} {v : Int} {n : Nat}, decide (along s t (run n a).pos < v) = decide (along s t (run (n + 1) a).pos < v) ↔
      ¬CrossesAlong a s t v n := by
    intro a v n
    unfold CrossesAlong
    exact decide_eq_decide.trans Classical.not_not.symm
  have crossing' : ∀ {a : World} {v : Int} {n : Nat}, decide (v ≤ along s t (run n a).pos) = decide (v ≤ along s t (run (n + 1) a).pos) ↔
      ¬CrossesAlong a s t v n := by
    intro a v n
    unfold CrossesAlong
    rw [decide_eq_decide]
    omega
  obtain ⟨N, lastP⟩ := last_of_same h.same
  have last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start (copiesAlong P s t w k m)) s t (nextLine w k m up) n := by
    cases up with
    | true =>
      have := last_of_steps (side_moves hs ht w k m true) (side_steps hs ht below h.free h.same m true)
        ⟨N, fun n hn => by
          have e : oldLine w k m true = w := by unfold oldLine; simp [zero]
          simp only [OnSide, ite_true, e]
          exact crossing'.mpr (lastP n hn)⟩
      obtain ⟨M, all⟩ := this
      refine ⟨M, fun n hn => ?_⟩
      have := all n hn
      have e : newLine w k m true = nextLine w k m true := by
        unfold newLine nextLine
        simp only [ite_true]
        rw [show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega]
      simp only [OnSide, ite_true, e] at this
      exact crossing'.mp this
    | false =>
      have := last_of_steps (part := fun z => decide (along s t z < w)) (part' := fun z => decide (along s t z < w)) (v := (0, 0))
        (fun z => by rw [zero_plus]) (good_of_lists P s t hs ht w k below h.free h.same m).2 ⟨N, fun n hn => crossing.mpr (lastP n hn)⟩
      obtain ⟨M, all⟩ := this
      exact ⟨M, fun n hn => crossing.mp (all n hn)⟩
  have low' : lo ≤ nextLine w k m up := by unfold nextLine; split <;> omega
  have high' : nextLine w k m up + 4 * k ≤ hi + 4 * (((m : Int) - 1) * k) + 1 := by unfold nextLine; split <;> omega
  refine ⟨T', ⟨⟨h.signs, ?_, ?_, ?_, ?_, first', ?_, ?_, ?_⟩, by omega, zone, low', high'⟩⟩
  · unfold nextLine; split <;> omega
  · intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    have off := h.free z hz
    by_cases g : w ≤ along s t z
    · rw [shift_high g, value]
      unfold nextLine; split <;> omega
    · rw [shift_low (by omega)]
      unfold nextLine; split <;> omega
  · exact same_of_repeats _ s t hs ht lo _ zone (by omega) _ k low' high' last
  · intro g
    exact h.new ((side_black hs ht h.free m up q (near_old m (h.near q List.mem_cons_self))).mp g)
  · intro y hy n hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact later' z hz n hn
  · intro y hy
    have : ∃ z ∈ q :: Q, y = plus (periods s t (move k m up)) z := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨q, List.mem_cons_self, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := this
    have near := h.near z hz
    rw [periods_jump]
    have := value (move k m up) z
    cases up <;> simp only [OnSide, nextLine, move, Bool.false_eq_true, ite_true, ite_false] at near this ⊢ <;> omega
  · intro i
    have stay := h.stays i
    rw [← List.map_cons, ← list, (on i).pos, periods_jump]
    have := value (move k m up) (run (T + i) (start (P ++ q :: Q))).pos
    cases up <;> simp only [OnSide, oldLine, nextLine, move, zero, Bool.false_eq_true, ite_true, ite_false] at stay this ⊢ <;> omega

/-- One copy more is the same as two copies of the next strip. -/
theorem copies_next (S : List Square) {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k m : Nat) (some : 0 < m)
    (up : Bool) : copiesAlong (copiesAlong S s t w k m) s t (nextLine w k m up) k 2 = copiesAlong S s t w k (m + 1) := by
  have more : 0 ≤ ((m : Int) - 1) * k := Int.mul_nonneg (by omega) (by omega)
  have value := along_moved hs ht
  unfold copiesAlong
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  show shiftAlong s t (nextLine w k m up) _ (shiftAlong s t w _ z) = _
  by_cases h : w ≤ along s t z
  · rw [shift_high h, shift_high h, shift_high (by rw [value]; unfold nextLine; split <;> omega), jump_jump]
    congr 2
    have e : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
    rw [show ((2 : Nat) : Int) - 1 = 1 from rfl, show ((m + 1 : Nat) : Int) - 1 = m by omega]
    omega
  · have h : along s t z < w := by omega
    have h' : along s t z < nextLine w k m up := by unfold nextLine; split <;> omega
    rw [shift_low h, shift_low h, shift_low h']

/-- A strip without contact may be repeated any number of times. -/
theorem NoContact.other {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m m' T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) (some : 0 < m) (some' : 0 < m') : NoContact P q Q s t lo hi w k m' T up :=
  { h with
    stays := by
      have e : oldLine w k m' up = oldLine w k m up := by
        unfold oldLine
        rw [case_no (show ¬m = 0 by omega), case_no (show ¬m' = 0 by omega)]
      rw [e]
      exact h.stays }

/-- Part (3), with the steps that are followed. -/
theorem NoContact.takes {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
        Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c c) ∧
      ∀ c, (if up then w + 4 * k ≤ c else c < w) →
        Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s t c (c + 4 * move k m up) := by
  have trivial : ∀ m, move k m up = 0 → copiesAlong (P ++ q :: Q) s t w k m = P ++ q :: Q →
      (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
          Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c c) ∧
        ∀ c, (if up then w + 4 * k ≤ c else c < w) →
          Takes (start (P ++ q :: Q)) (start (copiesAlong (P ++ q :: Q) s t w k m)) s t c (c + 4 * move k m up) := by
    intro m none e
    rw [e, none]
    have self : ∀ (a : World) (s t c : Int), Takes a a s t c c := fun a s t c x on =>
      ⟨x, (0, 0), on, fun late => ⟨late, fun e _ => (zero_plus _).symm⟩⟩
    exact ⟨fun _ _ _ _ _ _ _ => self _ _ _ _, fun c _ => by rw [Int.mul_zero, Int.add_zero]; exact self _ _ _ _⟩
  by_cases hk : k = 0
  · subst hk
    exact trivial m (by unfold move; split <;> simp) (copies_none _ s t w m)
  have hk := Nat.pos_of_ne_zero hk
  by_cases hm : m = 0
  · exact h.cut hk (Or.inl hm)
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction j with
  | zero =>
    refine trivial 1 (by unfold move; split <;> simp) ?_
    unfold copiesAlong
    refine (List.map_congr_left fun y _ => ?_).trans (List.map_id _)
    unfold shiftAlong plus
    split <;> simp
  | succ j ih =>
    have h' := h.other (m' := j + 1) (by omega) (by omega)
    have before := ih h'
    obtain ⟨T', next⟩ := h'.again (by omega)
    have cut := next.cut hk (Or.inr rfl)
    obtain ⟨list, _⟩ := h'.matched
    rw [← List.map_cons, ← list, copies_next _ h.signs.1 h.signs.2 w k (j + 1) (by omega) up] at cut
    refine ⟨fun s' t' hs' ht' other c clean => ?_, fun c hc => ?_⟩
    · have one := before.1 s' t' hs' ht' other c clean
      exact one.trans (cut.1 s' t' hs' ht' other c (one.repeats clean))
    have e : ((j + 1 + 1 : Nat) : Int) - 1 = (j : Int) + 1 := by omega
    have e' : ((j + 1 : Nat) : Int) - 1 = j := by omega
    have e2 : ((2 : Nat) : Int) - 1 = 1 := rfl
    have e3 : ((j : Int) + 1) * k = (j : Int) * k + k := by rw [Int.add_mul, Int.one_mul]
    have := cut.2 (c + 4 * move k (j + 1) up) (by
      cases up <;> simp only [nextLine, move, Bool.false_eq_true, ite_true, ite_false, e'] at hc ⊢ <;> omega)
    have place : c + 4 * move k (j + 1) up + 4 * move k 2 up = c + 4 * move k (j + 1 + 1) up := by
      cases up <;> simp only [move, Bool.false_eq_true, ite_true, ite_false, e, e', e2] <;> omega
    rw [place] at this
    exact (before.2 c hc).trans this

public section

/-- **Clean values without contact** (`lem:mixed` and `lem:long`, part 3). Every value of the other axis that is clean in the walk of `S`
is clean after the change, and every clean value on the side of `q` is clean again, at its new place. Nothing is asked about the
length of the strip. -/
theorem no_contact_repeats {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start (P ++ q :: Q)) s' t' c →
        RepeatsAlong (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c) ∧
      ∀ c, (if up then w + 4 * k ≤ c else c < w) → RepeatsAlong (start (P ++ q :: Q)) s t c →
        RepeatsAlong (start (copiesAlong (P ++ q :: Q) s t w k m)) s t (c + 4 * move k m up) :=
  ⟨fun s' t' hs' ht' other c clean => (h.takes.1 s' t' hs' ht' other c clean).repeats clean,
    fun c hc clean => (h.takes.2 c hc).repeats clean⟩

/-- The same with the turns of the highway. -/
theorem no_contact_clean {P Q : List Square} {q : Square} {s t lo hi w : Int} {k m T : Nat} {up : Bool}
    (h : NoContact P q Q s t lo hi w k m T up) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, CleanAlong (start (P ++ q :: Q)) s' t' c →
        CleanAlong (start (copiesAlong (P ++ q :: Q) s t w k m)) s' t' c) ∧
      ∀ c, (if up then w + 4 * k ≤ c else c < w) → CleanAlong (start (P ++ q :: Q)) s t c →
        CleanAlong (start (copiesAlong (P ++ q :: Q) s t w k m)) s t (c + 4 * move k m up) :=
  ⟨fun s' t' hs' ht' other c clean => (h.takes.1 s' t' hs' ht' other c (repeats_of_clean clean)).clean clean,
    fun c hc clean => (h.takes.2 c hc).clean clean⟩

end

end AntSurgery
