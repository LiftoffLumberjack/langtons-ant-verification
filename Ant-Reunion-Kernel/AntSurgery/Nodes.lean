module

public import AntSurgery.Zones
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import AntSurgery.Walk

/-!
# The walk of a node decides its family

The theorem `many` in the form of the article (`prop:settled`), for the reasons "lists" and "clean zone". Every gap has a
strip whose lines have equal finite lists. If a gap of the other axis is changed later, the steps outside of the part of
the first gap must keep their order. This follows from the numbers of the complete passages, from the numbers of the visits,
or from a clean zone with a distance of 9 values at one end. The end of the walk needs nothing else, and for the new
squares the lines of each strip must have been crossed equally often at the first visit to the last square.
-/

namespace AntSurgery

open Walk CutProof Sides Trail

public section

/-- No step that begins on the part of `g` crosses one of the two lines of the strip of `h` or a line at an end of the
part of `h`. If the order of the steps outside of the part of `h` is not needed, the part of `h` can be the strip. -/
@[expose] def Gap.Clear (S : List Square) (g h : Gap) : Prop :=
  ∀ l, (l = h.low ∨ l = h.line ∨ l = h.line + 4 * h.width ∨ l = h.high) → ∀ n, CrossesAlong (start S) h.s h.t l n →
    ¬g.On (run n (start S)).pos

/-- The conditions on the gaps of a node, in the order in which they are changed. Only the walk from `S` is asked. -/
structure Ready (S : List Square) (gs : List Gap) : Prop where
  lists : ∀ g ∈ gs, g.Lists S
  order : gs.Pairwise fun g h => (h.s = g.s → h.t = g.t → g.high < h.low ∨ h.high < g.low) ∧
    (h.s * h.t = -(g.s * g.t) → g.Steady S ∧ Gap.Clear S g h)

end

/-! ## The steps with a property in two walks -/

theorem rank_quiet {r : Edge → Bool} {a : World} {n : Nat} (d : Nat)
    (none : ∀ i, n ≤ i → i < n + d → ¬r (nextEdge (run i a)) = true) : rank r a (n + d) = rank r a n := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, rank_succ, case_no (none (n + d) (by omega) (by omega)), ih fun i h h' => none i h (by omega),
      Nat.add_zero]

theorem follows_until {r r' : Edge → Bool} {f : Edge → Edge} {a b : World} {n u i z : Nat}
    (follows : (path u b).filter r' = ((path n a).filter r).map f) (hi : i ≤ n) (hz : z ≤ u)
    (e : rank r a i = rank r' b z) : (path z b).filter r' = ((path i a).filter r).map f := by
  obtain ⟨c, rfl⟩ := Nat.le.dest hi
  obtain ⟨d, rfl⟩ := Nat.le.dest hz
  rw [path_add, path_add, List.filter_append, List.filter_append, List.map_append] at follows
  exact (List.append_inj follows (by rw [List.length_map]; exact e.symm)).1

theorem follows_step {r r' : Edge → Bool} {f : Edge → Edge} {a b : World} {n u i z : Nat}
    (follows : (path u b).filter r' = ((path n a).filter r).map f) (hi : i < n) (hz : z < u)
    (ri : r (nextEdge (run i a)) = true) (rz : r' (nextEdge (run z b)) = true) (e : rank r a i = rank r' b z) :
    nextEdge (run z b) = f (nextEdge (run i a)) := by
  have := follows_until (i := i + 1) (z := z + 1) follows hi hz (by rw [rank_succ, rank_succ, case_yes ri, case_yes rz, e])
  rw [next_path, next_path, List.filter_append, List.filter_append, List.filter_cons_of_pos rz, List.filter_cons_of_pos ri,
    List.map_append] at this
  have := (List.append_inj this (by rw [List.length_map]; exact e.symm)).2
  exact (List.cons.inj this).1

theorem list_size (a : World) (s t l : Int) (n : Nat) :
    (crossingsAlong a s t l n).length = ((path n a).filter (marked (over s t l))).length := by
  rw [list_word, List.length_map]
  rfl

section change

variable {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) {m : Nat} {D : Int}
  (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D)

/-- One of the four lines that count. -/
def Gap.Four (h : Gap) (l : Int) : Prop := l = h.low ∨ l = h.line ∨ l = h.line + 4 * h.width ∨ l = h.high

include good in
/-- A copy of a step lies on the part of the changed strip exactly if the step does. -/
theorem own_part {z : Square} {J : Int} (move : g.Moves m z J) :
    (g.low ≤ along g.s g.t (plus z (periods g.s g.t J)) ∧
      along g.s g.t (plus z (periods g.s g.t J)) < g.high + 4 * (((m : Int) - 1) * g.width)) ↔ g.On z := by
  have wide := good.inside
  have value := along_moved good.signs.1 good.signs.2 J z
  rw [← periods_jump, plus_turn] at value
  have split : ((m : Int) - 1) * g.width = (m : Int) * g.width - g.width := by rw [Int.sub_mul, Int.one_mul]
  have top : 0 ≤ (m : Int) * g.width := Int.mul_nonneg (by omega) (by omega)
  rw [value, split]
  unfold Gap.On
  rcases move with ⟨h, rfl⟩ | ⟨ins, j, hj, rfl⟩ | ⟨h, rfl⟩
  · omega
  · have := Nat.mul_le_mul_right g.width (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    have : (j : Int) * g.width + g.width ≤ (m : Int) * g.width := by exact_mod_cast this
    have : 0 ≤ (j : Int) * g.width := Int.mul_nonneg (by omega) (by omega)
    unfold Band.In InStrip at ins
    omega
  · rw [split]
    omega

include good good' lies

omit good lies in
theorem four_part {l : Int} (four : h.Four l) : h.low ≤ l ∧ l ≤ h.high := by
  have := good'.inside
  unfold Gap.Four at four
  omega

variable (off : ∀ l, h.Four l → ∀ n, CrossesAlong (start S) h.s h.t l n → ¬g.On (run n (start S)).pos)

include off

/-- The same in the new walk. -/
theorem off_new {l : Int} (four : h.Four l) (x : Nat)
    (cross : CrossesAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) x) :
    ¬(g.low ≤ along g.s g.t (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos ∧
      along g.s g.t (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos < g.high + 4 * (((m : Int) - 1) * g.width)) := by
  obtain ⟨i, J, move, here, there⟩ := good.copy_step m x
  have part := four_part good' four
  have same := over_stays good good' lies move part.1 part.2
  rw [← here, ← there] at same
  have old := (over_step _ _ _ _ _).mp (same.symm.trans ((over_step _ _ _ _ _).mpr cross))
  rw [here, own_part good move]
  exact off l four i old

/-- While the ant is on the part of the changed strip, it stays on its sides of the four lines. -/
theorem sides_kept {x d : Nat} (on : ∀ j, x ≤ j → j < x + d →
      g.low ≤ along g.s g.t (run j (start (copiesAlong S g.s g.t g.line g.width m))).pos ∧
        along g.s g.t (run j (start (copiesAlong S g.s g.t g.line g.width m))).pos < g.high + 4 * (((m : Int) - 1) * g.width))
    {l : Int} (four : h.Four l) :
    l + D ≤ along h.s h.t (run (x + d) (start (copiesAlong S g.s g.t g.line g.width m))).pos ↔
      l + D ≤ along h.s h.t (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos := by
  induction d with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [← ih fun j a b => on j a (by omega)]
    have none : ¬CrossesAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) (x + d) :=
      fun cross => off_new good good' lies off four (x + d) cross (on (x + d) (by omega) (by omega))
    unfold CrossesAlong at none
    rw [← Nat.add_assoc]
    omega

variable (steady : g.Steady S)

include steady

omit good' lies off in
/-- The steps outside of the part of the changed strip are made in the old order. -/
theorem outside_kept {n u : Nat}
    (known : Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u) :
    (path u (start (copiesAlong S g.s g.t g.line g.width m))).filter
        (marked fun p _ => decide ¬(g.low ≤ along g.s g.t p ∧ along g.s g.t p < g.high + 4 * (((m : Int) - 1) * g.width))) =
      ((path n (start S)).filter (marked fun p _ => decide ¬g.On p)).map (carry g.s g.t g.line g.width m) := by
  have own : ∀ {i J}, g.Moves m (run i (start S)).pos J →
      (g.low ≤ along g.s g.t (plus (jump g.s g.t J) (run i (start S)).pos) ∧
        along g.s g.t (plus (jump g.s g.t J) (run i (start S)).pos) < g.high + 4 * (((m : Int) - 1) * g.width) ↔
          g.On (run i (start S)).pos) := by
    intro i J move
    rw [plus_turn]
    exact own_part good move
  refine order_kept good.signs.1 good.signs.2 good.fits.2.2 good.empty good.same (fun i c => ?_) (fun i c => ?_)
    (fun i ins => ⟨decide_eq_false fun no => no (good.strip_on ins), fun j hj => decide_eq_false fun no => no
      ((own (Or.inr (Or.inl ⟨ins, j, hj, rfl⟩))).mpr (good.strip_on ins))⟩)
    (fun i i' less c c' sides => steady i i' less (of_decide_eq_true c) (of_decide_eq_true c') sides) n u known
  · have := own (i := i) (J := 0) (Or.inl ⟨c, rfl⟩)
    rw [still] at this
    exact decide_eq_decide.mpr (not_congr this)
  · exact decide_eq_decide.mpr (not_congr (own (Or.inr (Or.inr ⟨c, rfl⟩))))

/-- At moments with equally many steps outside of the part, the lines have been crossed equally often. -/
theorem counts_kept {n u i z : Nat}
    (known : Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u) (hi : i ≤ n)
    (hz : z ≤ u) (e : rank (marked fun p _ => decide ¬g.On p) (start S) i =
      rank (marked fun p _ => decide ¬(g.low ≤ along g.s g.t p ∧ along g.s g.t p < g.high + 4 * (((m : Int) - 1) * g.width)))
        (start (copiesAlong S g.s g.t g.line g.width m)) z) {l : Int} (four : h.Four l) :
    (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) z).length =
      (crossingsAlong (start S) h.s h.t l i).length := by
  have part := four_part good' four
  have prefix_ := follows_until (outside_kept good steady known) hi hz e
  rw [list_size, list_size]
  have old : (path i (start S)).filter (marked (over h.s h.t l)) =
      ((path i (start S)).filter (marked fun p _ => decide ¬g.On p)).filter (marked (over h.s h.t l)) := by
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    obtain ⟨j, _, rfl⟩ := edge_of_path he
    cases c : marked (over h.s h.t l) (nextEdge (run j (start S))) with
    | false => rfl
    | true =>
      rw [marked_next] at c
      exact (decide_eq_true (off l four j ((over_step _ _ _ _ _).mp c))).symm
  have new : (path z (start (copiesAlong S g.s g.t g.line g.width m))).filter (marked (over h.s h.t (l + D))) =
      ((path z (start (copiesAlong S g.s g.t g.line g.width m))).filter
        (marked fun p _ => decide ¬(g.low ≤ along g.s g.t p ∧ along g.s g.t p < g.high + 4 * (((m : Int) - 1) * g.width)))).filter
          (marked (over h.s h.t (l + D))) := by
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    obtain ⟨j, _, rfl⟩ := edge_of_path he
    cases c : marked (over h.s h.t (l + D)) (nextEdge (run j (start (copiesAlong S g.s g.t g.line g.width m)))) with
    | false => rfl
    | true =>
      rw [marked_next] at c
      exact (decide_eq_true (off_new good good' lies off four j ((over_step _ _ _ _ _).mp c))).symm
  rw [old, new, prefix_, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun e he => ?_
  obtain ⟨he, out⟩ := List.mem_filter.mp he
  obtain ⟨j, _, rfl⟩ := edge_of_path he
  rw [marked_next] at out
  have out : ¬g.On (run j (start S)).pos := of_decide_eq_true out
  have wide := good.inside
  show marked (over h.s h.t (l + D)) (carry g.s g.t g.line g.width m (nextEdge (run j (start S)))) = _
  rw [marked_next]
  unfold carry
  by_cases c : along g.s g.t (run j (start S)).pos < g.line
  · have stay := over_stays good good' lies (i := j) (J := 0) (Or.inl ⟨c, rfl⟩) part.1 part.2
    rw [periods_none, periods_none] at stay
    rw [case_yes (show along g.s g.t (nextEdge (run j (start S))).src < g.line from c), marked_next]
    exact stay
  · have high : g.line + 4 * g.width ≤ along g.s g.t (run j (start S)).pos := by
      unfold Gap.On at out
      omega
    have stay := over_stays good good' lies (i := j) (Or.inr (Or.inr ⟨high, rfl⟩)) part.1 part.2
    rw [case_no (show ¬along g.s g.t (nextEdge (run j (start S))).src < g.line from c)]
    rw [run_succ] at stay
    refine Eq.trans ?_ (stay.trans (by rw [run_succ]))
    rw [plus_turn _ (periods _ _ _), plus_turn _ (periods _ _ _)]
    rfl

/-- **The order condition survives a change.** -/
theorem steady_again (steady' : h.Steady S)
    (eq : g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D }) :
    (g.after m h).Steady (copiesAlong S g.s g.t g.line g.width m) := by
  rw [eq]
  intro x x' less out out' sides
  unfold Gap.On at out out'
  simp only at out out' sides ⊢
  obtain ⟨n₀, u₀, _, matches_⟩ := good.late_matches m 0
  have known := matches_ (x' + 1)
  have follows := outside_kept good steady known
  have size := congrArg List.length follows
  rw [List.length_map] at size
  have size : rank (marked fun p _ => decide ¬(g.low ≤ along g.s g.t p ∧
      along g.s g.t p < g.high + 4 * (((m : Int) - 1) * g.width))) (start (copiesAlong S g.s g.t g.line g.width m)) (u₀ + (x' + 1)) =
        rank (marked fun p _ => decide ¬g.On p) (start S) (n₀ + (x' + 1)) := size
  have counts := fun {i z : Nat} => counts_kept (i := i) (z := z) good good' lies off steady known
  have kept := fun {x d : Nat} => sides_kept (x := x) (d := d) good good' lies off
  -- The sides of a copied step.
  have moved : ∀ {n z : Nat}, n < n₀ + (x' + 1) → z < u₀ + (x' + 1) → ¬g.On (run n (start S)).pos →
      nextEdge (run z (start (copiesAlong S g.s g.t g.line g.width m))) =
        carry g.s g.t g.line g.width m (nextEdge (run n (start S))) → ∀ l, h.Four l →
          (l + D ≤ along h.s h.t (run z (start (copiesAlong S g.s g.t g.line g.width m))).pos ↔
            l ≤ along h.s h.t (run n (start S)).pos) ∧
          (l + D ≤ along h.s h.t (run (z + 1) (start (copiesAlong S g.s g.t g.line g.width m))).pos ↔
            l ≤ along h.s h.t (run (n + 1) (start S)).pos) := by
    intro n z _ _ off_ edge l four
    have part := four_part good' four
    have wide := good.inside
    have copy : ∃ J, g.Moves m (run n (start S)).pos J ∧ nextEdge (run z (start (copiesAlong S g.s g.t g.line g.width m))) =
        arrow (jump g.s g.t J) (nextEdge (run n (start S))) := by
      unfold carry at edge
      by_cases c : along g.s g.t (run n (start S)).pos < g.line
      · rw [case_yes (show along g.s g.t (nextEdge (run n (start S))).src < g.line from c)] at edge
        refine ⟨0, Or.inl ⟨c, rfl⟩, edge.trans ?_⟩
        unfold arrow
        rw [still, still]
      · rw [case_no (show ¬along g.s g.t (nextEdge (run n (start S))).src < g.line from c)] at edge
        refine ⟨_, Or.inr (Or.inr ⟨?_, rfl⟩), edge⟩
        unfold Gap.On at off_
        omega
    obtain ⟨J, move, edge⟩ := copy
    have here : (run z (start (copiesAlong S g.s g.t g.line g.width m))).pos =
        plus (run n (start S)).pos (periods g.s g.t J) := by
      rw [plus_turn]
      exact congrArg Edge.src edge
    have there : (run (z + 1) (start (copiesAlong S g.s g.t g.line g.width m))).pos =
        plus (run (n + 1) (start S)).pos (periods g.s g.t J) := by
      rw [plus_turn, run_succ, run_succ]
      exact congrArg (fun e => e.dst.pos) edge
    rw [here, there]
    exact ends_stay good good' lies move part.1 part.2
  generalize hb : start (copiesAlong S g.s g.t g.line g.width m) = b at *
  generalize hr' : (marked fun p _ => decide ¬(g.low ≤ along g.s g.t p ∧
      along g.s g.t p < g.high + 4 * (((m : Int) - 1) * g.width))) = r' at *
  generalize hr : (marked fun p _ => decide ¬g.On p) = r at *
  have rb : ∀ j, r' (nextEdge (run j b)) = true ↔ ¬(g.low ≤ along g.s g.t (run j b).pos ∧
      along g.s g.t (run j b).pos < g.high + 4 * (((m : Int) - 1) * g.width)) := by
    intro j
    rw [← hr', marked_next]
    exact decide_eq_true_iff
  have ra : ∀ j, r (nextEdge (run j (start S))) = true ↔ ¬g.On (run j (start S)).pos := by
    intro j
    rw [← hr, marked_next]
    exact decide_eq_true_iff
  have wide := good'.inside
  -- The first step from `x` on that begins outside of the part of `g`.
  have some : ∃ j, x ≤ j ∧ j < x' ∧ r' (nextEdge (run j b)) = true := by
    refine Classical.byContradiction fun none => sides ?_
    obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt less)
    have := kept (x := x) (d := d) (fun j a c => Classical.byContradiction fun no => none ⟨j, a, c, (rb j).mpr no⟩)
      (l := h.line) (Or.inr (Or.inl rfl))
    omega
  obtain ⟨j, hj⟩ := some
  obtain ⟨y, ⟨xy, yx', ry⟩, before⟩ := first_one (P := fun j => x ≤ j ∧ j < x' ∧ r' (nextEdge (run j b)) = true) hj
  have stay : ∀ l, h.Four l → (l + D ≤ along h.s h.t (run y b).pos ↔ l + D ≤ along h.s h.t (run x b).pos) := by
    intro l four
    obtain ⟨d, rfl⟩ := Nat.le.dest xy
    exact kept (fun j a c => Classical.byContradiction fun no => before j c ⟨a, by omega, (rb j).mpr no⟩) four
  have same_rank : rank r' b y = rank r' b x := by
    obtain ⟨d, rfl⟩ := Nat.le.dest xy
    exact rank_quiet d fun j a c yes => before j c ⟨a, by omega, yes⟩
  -- The last one before `x'`.
  obtain ⟨y', hy', ry', after⟩ := last_one (P := fun j => r' (nextEdge (run j b)) = true) x' ⟨y, yx', ry⟩
  have yy' : y ≤ y' := Nat.le_of_not_lt fun a => after y a yx' ry
  have stay' : ∀ l, h.Four l → (l + D ≤ along h.s h.t (run x' b).pos ↔ l + D ≤ along h.s h.t (run (y' + 1) b).pos) := by
    intro l four
    obtain ⟨d, rfl⟩ := Nat.le.dest (show y' + 1 ≤ x' from hy')
    exact kept (fun j a c => Classical.byContradiction fun no => after j (by omega) c ((rb j).mpr no)) four
  have same_rank' : rank r' b x' = rank r' b y' + 1 := by
    obtain ⟨d, rfl⟩ := Nat.le.dest (show y' + 1 ≤ x' from hy')
    rw [rank_quiet d fun j a c => after j (by omega) c, rank_succ, case_yes ry']
  -- The old steps.
  have top := rank_mono r' b (show x' ≤ u₀ + (x' + 1) by omega)
  have order := rank_mono r' b yy'
  obtain ⟨n, hn, rn, en⟩ := rank_exists r (start S) (n₀ + (x' + 1)) (rank r' b y) (by omega)
  obtain ⟨n', hn', rn', en'⟩ := rank_exists r (start S) (n₀ + (x' + 1)) (rank r' b y') (by omega)
  have nn' : n ≤ n' := Nat.le_of_not_lt fun a => by
    have := rank_mono r (start S) (show n' + 1 ≤ n from a)
    rw [rank_succ, case_yes rn'] at this
    omega
  have one := moved hn (z := y) (by omega) ((ra n).mp rn) (follows_step follows hn (by omega) rn ry en)
  have two := moved hn' (z := y') (by omega) ((ra n').mp rn') (follows_step follows hn' (by omega) rn' ry' en')
  have f₁ : h.Four h.low := Or.inl rfl
  have f₂ : h.Four h.line := Or.inr (Or.inl rfl)
  have f₃ : h.Four (h.line + 4 * h.width) := Or.inr (Or.inr (Or.inl rfl))
  have f₄ : h.Four h.high := Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨i, ni, in', even⟩ := steady' n (n' + 1) (by omega)
    (by
      have := (one _ f₁).1; have := (one _ f₄).1; have := stay _ f₁; have := stay _ f₄
      unfold Gap.On
      omega)
    (by
      have := (two _ f₁).2; have := (two _ f₄).2; have := stay' _ f₁; have := stay' _ f₄
      unfold Gap.On
      omega)
    (by
      have := (one _ f₂).1; have := (two _ f₂).2; have := stay _ f₂; have := stay' _ f₂
      omega)
  -- The moment in the new walk with equally many steps outside of the part of `g`.
  have low := rank_mono r (start S) (show n + 1 ≤ i from ni)
  rw [rank_succ, case_yes rn] at low
  have high := rank_mono r (start S) in'
  rw [rank_succ, case_yes rn'] at high
  have finish : ∀ z, x < z → z ≤ x' → rank r (start S) i = rank r' b z → ∃ i, x < i ∧ i ≤ x' ∧
      EvenAt b h.s h.t (h.line + D) h.width i := by
    intro z xz zx' e
    refine ⟨z, xz, zx', ?_⟩
    unfold EvenAt at even ⊢
    rw [show h.line + D + 4 * (h.width : Int) = h.line + 4 * h.width + D by omega,
      counts (by omega) (by omega) e f₂, counts (by omega) (by omega) e f₃]
    exact even
  by_cases last : rank r (start S) i = rank r' b x'
  · exact finish x' less (Nat.le_refl _) last
  · obtain ⟨z, zx', _, ez⟩ := rank_exists r' b x' (rank r (start S) i) (by omega)
    refine finish z (Nat.lt_of_not_le fun a => ?_) (by omega) ez.symm
    have := rank_mono r' b a
    omega

end change

/-- No step on the part of `h` crosses one of the lines of `k`: this survives a change of the strip of `g`. -/
theorem clear_again {S : List Square} {g h k : Gap} (good : g.Lists S) (goodh : h.Lists S) (goodk : k.Lists S) {m : Nat}
    {D E : Int} (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D)
    (lies' : ∀ l, k.low ≤ l → l ≤ k.high → Lies g.toBand m 1 k.s k.t l E) (clear : Gap.Clear S h k)
    (eq : g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D })
    (eq' : g.after m k = { k with line := k.line + E, low := k.low + E, high := k.high + E }) :
    Gap.Clear (copiesAlong S g.s g.t g.line g.width m) (g.after m h) (g.after m k) := by
  rw [eq, eq']
  intro l' which x cross on
  simp only at which cross
  obtain ⟨l, four, rfl⟩ : ∃ l, k.Four l ∧ l' = l + E := by
    unfold Gap.Four
    rcases which with e | e | e | e
    · exact ⟨_, Or.inl rfl, e⟩
    · exact ⟨_, Or.inr (Or.inl rfl), e⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), e⟩
  have part := four_part goodk four
  obtain ⟨i, J, move, here, there⟩ := good.copy_step m x
  unfold Gap.On at on
  simp only at on
  rw [here] at on
  have onh := (part_stays good goodh lies move).1.mp on
  have same := over_stays good goodk lies' move part.1 part.2
  rw [← here, ← there] at same
  exact clear l four i ((over_step _ _ _ _ _).mp (same.symm.trans ((over_step _ _ _ _ _).mpr cross))) onh

/-- The condition of `Gap.Before` for the pairs of a ready node. -/
theorem before_of_order {S : List Square} {g h : Gap} (order : (h.s = g.s → h.t = g.t → g.high < h.low ∨ h.high < g.low) ∧
    (h.s * h.t = -(g.s * g.t) → g.Steady S ∧ Gap.Clear S g h)) : Gap.Before S g h :=
  ⟨order.1, fun other n cross => by
    rcases cross with c | c
    · exact (order.2 other).2 _ (Or.inr (Or.inl rfl)) n c
    · exact (order.2 other).2 _ (Or.inr (Or.inr (Or.inl rfl))) n c⟩

/-- A line of another part is crossed only by steps outside of the part of `g`. -/
theorem off_four {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S)
    (order : (h.s = g.s → h.t = g.t → g.high < h.low ∨ h.high < g.low) ∧
      (h.s * h.t = -(g.s * g.t) → g.Steady S ∧ Gap.Clear S g h)) (l : Int) (four : h.Four l) (n : Nat)
    (cross : CrossesAlong (start S) h.s h.t l n) : ¬g.On (run n (start S)).pos := by
  have near := step_near (start S) n good'.signs.1 good'.signs.2
  have part := four_part good' four
  have := good'.below
  have := good.below
  rcases four_ways good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 with e | e | e
  · have := order.1 e.1 e.2
    unfold CrossesAlong at cross
    unfold Gap.On
    rw [← e.1, ← e.2]
    omega
  · have turn : along h.s h.t (run n (start S)).pos = -along g.s g.t (run n (start S)).pos := by
      unfold along
      rw [e.1, e.2, Int.neg_mul, Int.neg_mul]
      omega
    unfold CrossesAlong at cross
    unfold Gap.On
    omega
  · exact (order.2 e).2 l four n cross

public section

/-- **The conditions of a node survive a change of its first gap.** -/
theorem Ready.next (S : List Square) (g : Gap) (gs : List Gap) (ready : Ready S (g :: gs)) (m : Nat) :
    Ready (copiesAlong S g.s g.t g.line g.width m) (gs.map (g.after m)) := by
  have good := ready.lists g List.mem_cons_self
  have rest : ∀ h ∈ gs, h.Lists S := fun h hh => ready.lists h (List.mem_cons_of_mem _ hh)
  obtain ⟨first, order⟩ := List.pairwise_cons.mp ready.order
  refine ⟨fun h' hh' => ?_, ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
    have before := before_of_order (first h hh)
    obtain ⟨D, eq, pos, lies⟩ := Gap.after_moves good (rest h hh) before m
    exact lists_again good (rest h hh) before lies (fun axis => ((first h hh).2 axis).1) eq pos
  · rw [List.pairwise_map]
    refine order.imp_of_mem fun {h k} ha hb hk => ?_
    have goodh := rest h ha
    have goodk := rest k hb
    have gh := first h ha
    have gk := first k hb
    obtain ⟨D, eq, _, lies⟩ := Gap.after_moves good goodh (before_of_order gh) m
    obtain ⟨E, eq', _, lies'⟩ := Gap.after_moves good goodk (before_of_order gk) m
    refine ⟨(before_again good goodh goodk (before_of_order gh) (before_of_order gk) (before_of_order hk) m).1,
      fun other => ?_⟩
    have other' : k.s * k.t = -(h.s * h.t) := by
      rw [eq, eq'] at other
      exact other
    -- One of the two gaps lies along the other axis than `g`, so the steps outside of the part of `g` keep their order.
    have steady : g.Steady S := by
      by_cases axis : h.s * h.t = -(g.s * g.t)
      · exact (gh.2 axis).1
      · refine (gk.2 ?_).1
        have a := goodh.signs
        have b := good.signs
        rcases a.1 with a₁ | a₁ <;> rcases a.2 with a₂ | a₂ <;> rcases b.1 with b₁ | b₁ <;> rcases b.2 with b₂ | b₂ <;>
          rw [a₁, a₂, b₁, b₂] at axis <;> rw [other', a₁, a₂, b₁, b₂] <;> first | rfl | exact absurd rfl axis
    exact ⟨steady_again good goodh lies (off_four good goodh gh) steady (hk.2 other').1 eq,
      clear_again good goodh goodk lies lies' (hk.2 other').2 eq eq'⟩

end

/-- The first visit to the last square of a start is one moment. -/
theorem complete_one {S : List Square} {N M : Nat} (one : Complete S N) (two : Complete S M) : N = M := by
  have less : ∀ {N M}, Complete S N → Complete S M → N ≤ M := by
    intro N M one two
    refine Nat.le_of_not_lt fun h => ?_
    obtain ⟨y, hy, never⟩ := one.2 M h
    obtain ⟨i, hi, e⟩ := two.1 y hy
    exact never i hi e
  exact Nat.le_antisymm (less one two) (less two one)

/-- How often another line has been crossed at a moment that belongs to a moment of the old walk. Nothing is asked about the
order of the steps. -/
theorem same_count {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) (order : Gap.Before S g h) {m : Nat}
    {D : Int} (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D) {l : Int}
    (which : l = h.line ∨ l = h.line + 4 * h.width) {n u : Nat}
    (known : Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u) :
    (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) u).length =
      (crossingsAlong (start S) h.s h.t l n).length := by
  have wide := good'.inside
  have low : h.low ≤ l := by omega
  have high : l ≤ h.high := by omega
  rw [list_size, list_size, size_marked, size_marked, known.count]
  refine tally_congr fun i _ => ?_
  have moved : ∀ J, g.Moves m (run i (start S)).pos J →
      over h.s h.t (l + D) (plus (jump g.s g.t J) (run i (start S)).pos) (plus (jump g.s g.t J) (run (i + 1) (start S)).pos) =
        over h.s h.t l (run i (start S)).pos (run (i + 1) (start S)).pos := by
    intro J move
    rw [plus_turn, plus_turn (jump _ _ _)]
    exact over_stays good good' lies move low high
  unfold spread
  dsimp only
  by_cases c : along g.s g.t (run i (start S)).pos < g.line
  · have := moved 0 (Or.inl ⟨c, rfl⟩)
    rw [still, still] at this
    rw [case_yes c, this]
  · rw [case_no c]
    by_cases c' : along g.s g.t (run i (start S)).pos < g.line + 4 * g.width
    · have ins : g.In (run i (start S)).pos := ⟨by omega, c'⟩
      have none : over h.s h.t l (run i (start S)).pos (run (i + 1) (start S)).pos = false :=
        Bool.eq_false_iff.mpr fun cross =>
          off_part good good' order which i ((over_step _ _ _ _ _).mp cross) (good.strip_on ins)
      rw [case_yes c', none]
      refine (congrArg List.sum (List.map_congr_left (g := fun _ => 0) fun j hj => ?_)).trans (zeros _)
      rw [moved _ (Or.inr (Or.inl ⟨ins, j, List.mem_range.mp hj, rfl⟩)), none]
      rfl
    · rw [case_no c', moved _ (Or.inr (Or.inr ⟨by omega, rfl⟩))]

/-- The condition for the new squares survives a change. Nothing is asked about the order of the steps. -/
theorem last_again {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) (order : Gap.Before S g h) {m : Nat}
    {D : Int} (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D)
    (last : ∀ N, Complete S N → EvenAt (start S) g.s g.t g.line g.width N ∧ EvenAt (start S) h.s h.t h.line h.width N)
    (eq : g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D }) (M : Nat)
    (all : Complete (copiesAlong S g.s g.t g.line g.width m) M) :
    EvenAt (start (copiesAlong S g.s g.t g.line g.width m)) (g.after m h).s (g.after m h).t (g.after m h).line
      (g.after m h).width M := by
  obtain ⟨hs, ht, below⟩ := good.fits
  have seen : ∀ y ∈ S, ∃ n, (run n (start S)).pos = y := by
    intro y hy
    have copy : CopyOf g.s g.t g.line g.width m y (shiftAlong g.s g.t g.line (((m : Int) - 1) * g.width) y) :=
      Or.inl ⟨good.empty y hy, rfl⟩
    obtain ⟨i, _, e⟩ := all.1 _ ((mem_copies good.empty m _).mpr ⟨y, hy, copy⟩)
    obtain ⟨z, copy', visited⟩ := (visited_copies hs ht below good.empty good.same m _).mp ⟨i, e⟩
    exact CopyOf.unique hs ht copy copy' ▸ visited
  obtain ⟨N, now⟩ := complete_exists seen
  obtain ⟨one, two⟩ := last N now
  obtain ⟨u, known⟩ := good.matches_at m one
  obtain rfl := complete_one all (complete_copies now hs ht below good.empty known)
  have lists := fun {l : Int} (which : l = h.line ∨ l = h.line + 4 * h.width) => same_count good good' order lies which known
  rw [eq]
  unfold EvenAt at two ⊢
  simp only
  rw [show h.line + D + 4 * (h.width : Int) = h.line + 4 * h.width + D by omega, lists (Or.inl rfl), lists (Or.inr rfl)]
  exact two

/-- The two theorems below at once. -/
theorem ready_walk (new : Prop) (S : List Square) (gs : List Gap) (ready : Ready S gs)
    (last : new → ∀ N, Complete S N → ∀ g ∈ gs, EvenAt (start S) g.s g.t g.line g.width N) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) :
    (Highway (start (varied S L)) ↔ Highway (start S)) ∧ (new → Decides S L) := by
  generalize size : L.length = r
  induction r generalizing S gs L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero size
    subst this
    have same : varied S [] = S := by
      unfold varied
      exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id S)
    unfold Decides
    rw [same]
    exact ⟨Iff.rfl, fun _ => ⟨Iff.rfl, fun z' => ⟨fun h => ⟨z', h, rfl⟩, fun ⟨z, h, e⟩ => by rw [show z' = z from e]; exact h⟩⟩⟩
  | succ r ih =>
    match L, gs, size, which with
    | (b, m) :: L, [], _, which => exact absurd which (by simp)
    | (b, m) :: L, g :: gs, size, which =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at which
      obtain ⟨e, which⟩ := which
      simp only at e
      subst e
      have good := ready.lists g List.mem_cons_self
      obtain ⟨hs, ht, below⟩ := good.fits
      have rest : ∀ h ∈ gs, h.Lists S := fun h hh => ready.lists h (List.mem_cons_of_mem _ hh)
      obtain ⟨first, _⟩ := List.pairwise_cons.mp ready.order
      have others : ∀ c ∈ L, c.1.Fits ∧ g.toBand.Disjoint c.1 := by
        intro c hc
        have : c.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hc
        obtain ⟨h, hh, e⟩ := List.mem_map.mp this
        have good' := rest h hh
        rw [← e]
        refine ⟨good'.fits, fun es et => ?_⟩
        have := (first h hh).1 es et
        have := good.inside
        have := good'.inside
        omega
      have next := ih (copiesAlong S g.s g.t g.line g.width m) (gs.map (g.after m)) (Ready.next S g gs ready m)
        (fun yes M all h' hh' => by
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
          have before := before_of_order (first h hh)
          obtain ⟨D, eq, _, lies⟩ := Gap.after_moves good (rest h hh) before m
          exact last_again good (rest h hh) before lies
            (fun N now => ⟨last yes N now g List.mem_cons_self, last yes N now h (List.mem_cons_of_mem _ hh)⟩) eq M all)
        (L.map fun c => (g.toBand.after m c.1, c.2))
        (by
          rw [List.map_map, List.map_map]
          have one : L.map (Prod.fst ∘ fun c : Band × Nat => (g.toBand.after m c.1, c.2)) =
              (L.map Prod.fst).map (g.toBand.after m) := by
            rw [List.map_map]
            rfl
          rw [one, which, List.map_map]
          exact List.map_congr_left fun h _ => (band_after g m h).symm)
        (by rw [List.length_map]; exact Nat.succ.inj size)
      refine ⟨?_, fun yes => decides_cons S g.toBand m L good.fits good.empty others
        (decides_lists S g good (fun N now => last yes N now g List.mem_cons_self) m) (next.2 yes)⟩
      rw [varied_cons good.fits good.empty m others]
      exact next.1.trans (strip_along S g.s g.t hs ht g.line g.width below good.empty good.same m)

public section

/-- **The walk of a node decides the end of the walk for its family**, for any number of gaps on both axes. -/
theorem highway_of_ready (S : List Square) (gs : List Gap) (ready : Ready S gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Highway (start (varied S L)) ↔ Highway (start S) :=
  (ready_walk False S gs ready (fun h => h.elim) L which).1

/-- **The same with the new squares.** At the first visit to the square of `S` that is visited last the two lines of every
strip must have been crossed equally often. If not all squares are visited, this condition is empty and there are no
new squares. -/
theorem decides_of_ready (S : List Square) (gs : List Gap) (ready : Ready S gs)
    (last : ∀ N, Complete S N → ∀ g ∈ gs, EvenAt (start S) g.s g.t g.line g.width N) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Decides S L :=
  (ready_walk True S gs ready (fun _ => last) L which).2 trivial

/-! ## Where the conditions come from -/

/-- The numbers of the complete passages give the order. -/
theorem Gap.steady_of_passages (g : Gap) (S : List Square) (below : 0 < g.low)
    (inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high)
    (numbers : SameNumbers (start S) g.s g.t g.line (g.line + 4 * g.width) (passages (start S) g.s g.t g.low g.high)) :
    g.Steady S := fun n n' less out out' sides =>
  moment_of_passages S g.s g.t g.line g.width g.low g.high below inside.1 inside.2 numbers n n' less out out' sides

/-- The numbers of the visits give the order. -/
theorem Gap.steady_of_numbers (g : Gap) (S : List Square) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high)
    (numbers : SameNumbers (start S) g.s g.t g.line (g.line + 4 * g.width) fun n =>
      visitsBy (start S) g.s g.t g.low g.high (n + 1)) : g.Steady S := fun _ n' less _ out' _ =>
  ⟨n', less, Nat.le_refl n',
    even_of_visit_numbers _ g.s g.t signs.1 signs.2 g.line g.width g.low g.high inside.1 inside.2 numbers n' out'⟩

/-- A clean zone gives the order if the strip has the distance 9 from one of its ends. -/
theorem Gap.steady_of_clean (g : Gap) (S : List Square) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (zone : ∀ c, g.low ≤ c → c < g.high → CleanAlong (start S) g.s g.t c)
    (inside : g.low < g.line ∧ g.line + 4 * g.width < g.high)
    (margin : g.low + 9 ≤ g.line ∨ g.line + 4 * g.width + 9 ≤ g.high) : g.Steady S := by
  have zone' : ∀ c, g.low ≤ c → c ≤ g.high - 1 → CleanAlong (start S) g.s g.t c := fun c a b => zone c a (by omega)
  have even := even_of_clean (start S) g.s g.t signs.1 signs.2 g.low (g.high - 1) zone' g.line g.width inside.1 (by omega)
  -- The first step from beyond the end of the zone does not cross the lines.
  have next : ∀ n, (along g.s g.t (run n (start S)).pos < g.low ∨ g.high ≤ along g.s g.t (run n (start S)).pos) →
      EvenAt (start S) g.s g.t g.line g.width n → EvenAt (start S) g.s g.t g.line g.width (n + 1) := by
    intro n out here
    have near := step_near (start S) n signs.1 signs.2
    unfold EvenAt at here ⊢
    rw [list_succ, list_succ, case_no (show ¬CrossesAlong (start S) g.s g.t g.line n by unfold CrossesAlong; omega),
      case_no (show ¬CrossesAlong (start S) g.s g.t (g.line + 4 * g.width) n by unfold CrossesAlong; omega),
      List.append_nil, List.append_nil]
    exact here
  intro n n' less out out' sides
  unfold Gap.On at out out'
  rcases margin with e | e
  · by_cases low : along g.s g.t (run n' (start S)).pos < g.low
    · exact ⟨n', less, Nat.le_refl _, even n' (Or.inl ⟨low, e⟩)⟩
    · have low : along g.s g.t (run n (start S)).pos < g.low := by omega
      exact ⟨n + 1, Nat.lt_succ_self n, less, next n (Or.inl low) (even n (Or.inl ⟨low, e⟩))⟩
  · by_cases high : g.high ≤ along g.s g.t (run n' (start S)).pos
    · exact ⟨n', less, Nat.le_refl _, even n' (Or.inr ⟨by omega, by omega⟩)⟩
    · have high : g.high ≤ along g.s g.t (run n (start S)).pos := by omega
      exact ⟨n + 1, Nat.lt_succ_self n, less, next n (Or.inr high) (even n (Or.inr ⟨by omega, by omega⟩))⟩

/-- No step on a clean zone of one axis crosses a line of a clean zone of the other axis. The turns of the highway are not
needed. -/
theorem Gap.clear_of_clean (S : List Square) (g h : Gap) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (signs' : (h.s = 1 ∨ h.s = -1) ∧ (h.t = 1 ∨ h.t = -1)) (other : h.s * h.t = -(g.s * g.t))
    (zone : ∀ c, g.low ≤ c → c < g.high → RepeatsAlong (start S) g.s g.t c)
    (zone' : ∀ c, h.low ≤ c → c < h.high → RepeatsAlong (start S) h.s h.t c)
    (inside : h.low ≤ h.line ∧ h.line + 4 * h.width ≤ h.high ∧ h.low < h.high) : Gap.Clear S g h := by
  intro l four n cross on
  obtain ⟨σ, inner⟩ := inner_of_repeats (zone _ on.1 on.2) rfl
  obtain ⟨c, hc, m, hm, at_⟩ : ∃ c, (h.low ≤ c ∧ c < h.high) ∧ ∃ m, (m = n ∨ m = n + 1) ∧
      along h.s h.t (run m (start S)).pos = c := by
    have ends := ends_of signs'.1 signs'.2 cross
    by_cases low : l < h.high
    · rcases ends with e | e
      · exact ⟨l, ⟨by omega, low⟩, n + 1, Or.inr rfl, e.2⟩
      · exact ⟨l, ⟨by omega, low⟩, n, Or.inl rfl, e.1⟩
    · rcases ends with e | e
      · exact ⟨l - 1, ⟨by omega, by omega⟩, n, Or.inl rfl, e.1⟩
      · exact ⟨l - 1, ⟨by omega, by omega⟩, n + 1, Or.inr rfl, e.2⟩
  obtain ⟨σ', inner'⟩ := inner_of_repeats (zone' c hc.1 hc.2) at_
  exact inner.apart signs.1 signs.2 signs'.1 signs'.2 other inner' (by omega) (by omega)

end

end AntSurgery
