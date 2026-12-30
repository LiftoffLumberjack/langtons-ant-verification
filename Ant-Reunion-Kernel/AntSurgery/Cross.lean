module

public import AntSurgery.Fresh
public import AntSurgery.Contact
import all AntSurgery.Fresh
import all AntSurgery.Tree
import all AntSurgery.Contact
import AntSurgery.Walk
import AntSurgery.Records

/-!
# Strips on both axes

A strip `A` on one diagonal axis and a strip `B` on the other one. Taking `A` out or repeating it does not move the
lines of `B`. The steps on each side of `A` keep their order, but a step on one side and a step on the other side
can change places, and a line of `B` is crossed on both sides of `A`. So equal finite lists of `A` and of `B` do not
suffice for a proof. For a walk between regions that need not come from an ant, the lists of `B` can be different after
the change of `A`. No start of the ant is known where this happens.

What is needed is a moment between any two such steps at which the two lines of `A` have been crossed equally often
(`Ordered`). There are four ways to find such moments:

* `ordered_of_visits`: whenever the ant stands in `B`, the two lines of `A` have been crossed equally often;
* `ordered_of_side`: this holds at all steps over the lines of `B` on one of the two sides of `A`;
* `ordered_of_passages`: the lists of `A` agree together with the numbers of the complete passages through a part of the
  gap (Section 5 of the article; `outside_order` says that then all steps outside of the part keep their order);
* `ordered_of_visit_numbers`: they agree together with the numbers of the visits to the part (Section 6).

Then the lists of `B` stay equal, and one walk decides all numbers of copies of both strips (`two_axes`).
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-- The two lines of the strip `w, …, w + 4k - 1` have been crossed equally often in the first `n` steps. -/
@[expose] def EvenAt (a : World) (s t w : Int) (k n : Nat) : Prop :=
  (crossingsAlong a s t w n).length = (crossingsAlong a s t (w + 4 * k) n).length

/-- The condition on the order, for a line `v` of the axis `s', t'` and the strip `w, …, w + 4k - 1` of the axis
`s, t`. No step that crosses the line `v` begins in the strip. If two such steps begin on different sides of the strip,
there is a moment between them at which the two lines of the strip have been crossed equally often. -/
@[expose] def Ordered (a : World) (s t w : Int) (k : Nat) (s' t' v : Int) : Prop :=
  (∀ n, CrossesAlong a s' t' v n → ¬InStrip s t w k (run n a).pos) ∧
    ∀ n n', n < n' → CrossesAlong a s' t' v n → CrossesAlong a s' t' v n' →
      ¬(along s t (run n a).pos < w ↔ along s t (run n' a).pos < w) → ∃ i, n < i ∧ i ≤ n' ∧ EvenAt a s t w k i

end

/-! ## The other axis does not see the move -/

theorem still_value {s t s' t' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hs' : s' = 1 ∨ s' = -1)
    (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (J : Int) (z : Square) :
    along s' t' (plus (jump s t J) z) = along s' t' z := by
  rw [along_plus]
  unfold along jump
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    rcases ht' with rfl | rfl <;> simp only at other ⊢ <;> omega

/-- The value along the first axis, from the second entry of a list of the other axis. -/
theorem value_back {s t s' t' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hs' : s' = 1 ∨ s' = -1)
    (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (z : Square) :
    (s' * s) * along s' (-t') z = along s t z := by
  unfold along
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    rcases ht' with rfl | rfl <;> omega

/-! ## Counting -/

theorem tally_one (a : World) (n : Nat) : tally (fun _ _ => 1) a n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tally, ih]

theorem tally_mono (f : Square → Square → Nat) (a : World) (n d : Nat) : tally f a n ≤ tally f a (n + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, tally]
    omega

/-- The edges with a property of their two squares. -/
def marked (Q : Square → Square → Bool) (e : Edge) : Bool := Q e.src e.dst.pos

theorem marked_next (Q : Square → Square → Bool) (a : World) (n : Nat) :
    marked Q (nextEdge (run n a)) = Q (run n a).pos (run (n + 1) a).pos := by
  rw [run_succ]
  rfl

theorem size_marked (Q : Square → Square → Bool) (a : World) (n : Nat) :
    ((path n a).filter (marked Q)).length = tally (fun p q => if Q p q = true then 1 else 0) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have here := marked_next Q a n
    rw [next_path, List.filter_append, List.length_append, ih, tally, ← here]
    cases h : marked Q (nextEdge (run n a)) <;> simp [h]

theorem path_add (a : World) (m n : Nat) : path (m + n) a = path m a ++ path n (run m a) := by
  induction n with
  | zero => rw [Nat.add_zero, show path 0 (run m a) = [] from rfl, List.append_nil]
  | succ n ih => rw [← Nat.add_assoc, next_path, ih, next_path, List.append_assoc, run_add]

theorem edge_of_path {a : World} {n : Nat} {e : Edge} (h : e ∈ path n a) : ∃ i, i < n ∧ e = nextEdge (run i a) := by
  induction n with
  | zero => exact absurd h List.not_mem_nil
  | succ n ih =>
    rw [next_path] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨n, Nat.lt_succ_self n, List.mem_singleton.mp h⟩

theorem zeros {α : Type} (L : List α) : (L.map fun _ => 0).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.map_cons, List.sum_cons, ih]

/-- The last number below `n` with a property. -/
theorem last_one {P : Nat → Prop} (n : Nat) (h : ∃ i, i < n ∧ P i) :
    ∃ i, i < n ∧ P i ∧ ∀ j, i < j → j < n → ¬P j := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ n ih =>
    by_cases now : P n
    · exact ⟨n, Nat.lt_succ_self n, now, fun j _ _ => by omega⟩
    · obtain ⟨i, hi, p⟩ := h
      have : i ≠ n := fun e => now (e ▸ p)
      obtain ⟨l, hl, q, later⟩ := ih ⟨i, by omega, p⟩
      refine ⟨l, by omega, q, fun j hj hn => ?_⟩
      by_cases e : j = n
      · exact e ▸ now
      · exact later j hj (by omega)

theorem list_front (a : World) (s t v : Int) (n d : Nat) :
    ∃ R, crossingsAlong a s t v (n + d) = crossingsAlong a s t v n ++ R := by
  induction d with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ d ih =>
    obtain ⟨R, e⟩ := ih
    exact ⟨_, by rw [← Nat.add_assoc, list_succ, e, List.append_assoc]⟩

/-! ## The order of the steps on both sides -/

/-- A step outside of the strip, moved with its side. -/
def carry (s t w : Int) (k m : Nat) (e : Edge) : Edge :=
  if along s t e.src < w then e else arrow (jump s t (((m : Int) - 1) * k)) e

/-- One stretch of the walk whose marked steps lie on one side. -/
theorem grow {a b : World} {l n i u : Nat} (hn : l ≤ n) (hu : i ≤ u) {Q Q' F F' : Edge → Bool} {f g : Edge → Edge}
    (part : ∀ e, F' e = true → Q' e = true)
    (now : (path u b).filter F' = ((path n a).filter F).map g)
    (before : (path i b).filter F' = ((path l a).filter F).map g)
    (all : ∀ j, l ≤ j → j < n → F (nextEdge (run j a)) = Q (nextEdge (run j a)))
    (move : ∀ j, l ≤ j → j < n → Q (nextEdge (run j a)) = true → f (nextEdge (run j a)) = g (nextEdge (run j a)))
    (size : ((path u b).filter Q').length = ((path n a).filter Q).length)
    (old : (path i b).filter Q' = ((path l a).filter Q).map f) :
    (path u b).filter Q' = ((path n a).filter Q).map f := by
  obtain ⟨x, rfl⟩ := Nat.le.dest hn
  obtain ⟨y, rfl⟩ := Nat.le.dest hu
  have inner : ∀ e, e ∈ path x (run l a) → ∃ j, l ≤ j ∧ j < l + x ∧ e = nextEdge (run j a) := by
    intro e h
    obtain ⟨j, hj, rfl⟩ := edge_of_path h
    exact ⟨l + j, by omega, by omega, by rw [run_add]⟩
  have same : (path x (run l a)).filter F = (path x (run l a)).filter Q := by
    refine List.filter_congr fun e h => ?_
    obtain ⟨j, hj, hx, rfl⟩ := inner e h
    exact all j hj hx
  have maps : ((path x (run l a)).filter Q).map g = ((path x (run l a)).filter Q).map f := by
    refine List.map_congr_left fun e h => ?_
    obtain ⟨h, q⟩ := List.mem_filter.mp h
    obtain ⟨j, hj, hx, rfl⟩ := inner e h
    exact (move j hj hx q).symm
  rw [path_add, path_add, List.filter_append, List.filter_append, List.map_append, before, same, maps] at now
  have now := List.append_cancel_left now
  rw [path_add, path_add, List.filter_append, List.filter_append, List.length_append, List.length_append, old,
    List.length_map] at size
  rw [path_add, path_add, List.filter_append, List.filter_append, List.map_append, old]
  congr 1
  rw [← now]
  have sub : ((path y (run i b)).filter F').Sublist ((path y (run i b)).filter Q') := by
    have : (path y (run i b)).filter F' = ((path y (run i b)).filter Q').filter F' := by
      rw [List.filter_filter]
      refine List.filter_congr fun e _ => ?_
      cases h : F' e with
      | false => rfl
      | true => rw [part e h]; rfl
    rw [this]
    exact List.filter_sublist
  refine (sub.eq_of_length ?_).symm
  rw [now, List.length_map]
  omega

/-- **The order is kept.** Let `Q` be a property of steps of the old walk and `Q'` the same property of the
copies. Let no step with this property begin in the strip, and let there be a moment with equal numbers between two of
them on different sides. Then, up to any moment with equal numbers, the new walk makes the copies of these steps in
the old order. -/
theorem order_kept {S : List Square} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {w : Int} {k m : Nat}
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
    {Q Q' : Square → Square → Bool}
    (low : ∀ i, along s t (run i (start S)).pos < w →
      Q' (run i (start S)).pos (run (i + 1) (start S)).pos = Q (run i (start S)).pos (run (i + 1) (start S)).pos)
    (high : ∀ i, w + 4 * k ≤ along s t (run i (start S)).pos →
      Q' (plus (jump s t (((m : Int) - 1) * k)) (run i (start S)).pos)
          (plus (jump s t (((m : Int) - 1) * k)) (run (i + 1) (start S)).pos) =
        Q (run i (start S)).pos (run (i + 1) (start S)).pos)
    (inside : ∀ i, InStrip s t w k (run i (start S)).pos →
      Q (run i (start S)).pos (run (i + 1) (start S)).pos = false ∧ ∀ j : Nat, j < m →
        Q' (plus (jump s t ((j : Int) * k)) (run i (start S)).pos)
          (plus (jump s t ((j : Int) * k)) (run (i + 1) (start S)).pos) = false)
    (between : ∀ i i', i < i' → Q (run i (start S)).pos (run (i + 1) (start S)).pos = true →
      Q (run i' (start S)).pos (run (i' + 1) (start S)).pos = true →
        ¬(along s t (run i (start S)).pos < w ↔ along s t (run i' (start S)).pos < w) →
          ∃ l, i < l ∧ l ≤ i' ∧ EvenAt (start S) s t w k l) (n : Nat) :
    ∀ u, Match s t w k m (start S) (start (copiesAlong S s t w k m)) n u →
      (path u (start (copiesAlong S s t w k m))).filter (marked Q') =
        ((path n (start S)).filter (marked Q)).map (carry s t w k m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u known
    -- The numbers of marked steps agree.
    have size : ∀ {n u}, Match s t w k m (start S) (start (copiesAlong S s t w k m)) n u →
        ((path u (start (copiesAlong S s t w k m))).filter (marked Q')).length =
          ((path n (start S)).filter (marked Q)).length := by
      intro n u known
      rw [size_marked, size_marked, known.count]
      refine tally_congr fun i _ => ?_
      have ins := inside i
      have low := low i
      have high := high i
      generalize (run i (start S)).pos = p, (run (i + 1) (start S)).pos = q at ins low high ⊢
      unfold spread
      by_cases h : along s t p < w
      · rw [case_yes h]
        show (if Q' p q = true then 1 else 0) = _
        rw [low h]
      · rw [case_no h]
        by_cases g : along s t p < w + 4 * k
        · obtain ⟨no, none⟩ := ins ⟨by omega, g⟩
          rw [case_yes g, no]
          show ((List.range m).map fun j : Nat => if Q' (plus (jump s t ((j : Int) * k)) p)
              (plus (jump s t ((j : Int) * k)) q) = true then 1 else 0).sum = 0
          have : ((List.range m).map fun j : Nat => if Q' (plus (jump s t ((j : Int) * k)) p)
              (plus (jump s t ((j : Int) * k)) q) = true then 1 else 0) = (List.range m).map fun _ => 0 := by
            refine List.map_congr_left fun j hj => ?_
            rw [none j (List.mem_range.mp hj)]
            rfl
          rw [this]
          exact zeros _
        · rw [case_no g]
          show (if Q' _ _ = true then 1 else 0) = _
          rw [high (by omega)]
    by_cases zero : n = 0
    · subst zero
      exact List.length_eq_zero_iff.mp (size known)
    -- A moment with equal numbers, after which all marked steps lie on one side.
    have cut : ∃ l, l < n ∧ EvenAt (start S) s t w k l ∧
        ((∀ j, l ≤ j → j < n → marked Q (nextEdge (run j (start S))) = true → along s t (run j (start S)).pos < w) ∨
          ∀ j, l ≤ j → j < n → marked Q (nextEdge (run j (start S))) = true → ¬along s t (run j (start S)).pos < w) := by
      simp only [marked_next]
      by_cases some : ∃ i, i < n ∧ Q (run i (start S)).pos (run (i + 1) (start S)).pos = true
      · obtain ⟨i', hi', q', later⟩ := last_one n some
        by_cases other : ∃ i, i < i' ∧ (Q (run i (start S)).pos (run (i + 1) (start S)).pos = true ∧
            ¬(along s t (run i (start S)).pos < w ↔ along s t (run i' (start S)).pos < w))
        · obtain ⟨i, hi, ⟨q, sides⟩, after⟩ := last_one i' other
          obtain ⟨l, hl, hl', even⟩ := between i i' hi q q' sides
          have one : ∀ j, l ≤ j → j < n → Q (run j (start S)).pos (run (j + 1) (start S)).pos = true →
              (along s t (run j (start S)).pos < w ↔ along s t (run i' (start S)).pos < w) := by
            intro j hj hn q
            by_cases e : j = i'
            · rw [e]
            · by_cases g : j < i'
              · exact Decidable.byContradiction fun h => after j (by omega) g ⟨q, h⟩
              · exact absurd q (later j (by omega) hn)
          refine ⟨l, by omega, even, ?_⟩
          by_cases h : along s t (run i' (start S)).pos < w
          · exact Or.inl fun j hj hn q => (one j hj hn q).mpr h
          · exact Or.inr fun j hj hn q g => h ((one j hj hn q).mp g)
        · have one : ∀ j, j < n → Q (run j (start S)).pos (run (j + 1) (start S)).pos = true →
              (along s t (run j (start S)).pos < w ↔ along s t (run i' (start S)).pos < w) := by
            intro j hn q
            by_cases e : j = i'
            · rw [e]
            · by_cases g : j < i'
              · exact Decidable.byContradiction fun h => other ⟨j, g, q, h⟩
              · exact absurd q (later j (by omega) hn)
          refine ⟨0, by omega, rfl, ?_⟩
          by_cases h : along s t (run i' (start S)).pos < w
          · exact Or.inl fun j _ hn q => (one j hn q).mpr h
          · exact Or.inr fun j _ hn q g => h ((one j hn q).mp g)
      · exact ⟨0, by omega, rfl, Or.inl fun j _ hn q => absurd ⟨j, hn, q⟩ some⟩
    obtain ⟨l, hl, even, side⟩ := cut
    obtain ⟨i, known'⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same even)) m
    have old := ih l hl i known'
    have clock := fun {i j : Nat} (h : Match s t w k m (start S) (start (copiesAlong S s t w k m)) i j) =>
      (tally_one _ j).symm.trans (h.count fun _ _ => 1)
    have hu : i ≤ u := by
      rw [clock known, clock known']
      obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt hl)
      exact tally_mono _ _ _ _
    rcases side with side | side
    · refine grow (F := fun e => decide (along s t e.src < w) && marked Q' e)
        (F' := fun e => decide (along s t e.src < w) && marked Q' e) (g := id) (Nat.le_of_lt hl) hu
        (fun e h => (Bool.and_eq_true_iff.mp h).2) ?_ ?_ ?_ ?_ (size known) old
      · rw [List.map_id]
        exact known.low _ fun e h => by rw [decide_eq_false (by omega), Bool.false_and]
      · rw [List.map_id]
        exact known'.low _ fun e h => by rw [decide_eq_false (by omega), Bool.false_and]
      · intro j hj hn
        by_cases h : along s t (run j (start S)).pos < w
        · show (decide (along s t (run j (start S)).pos < w) && _) = _
          rw [decide_eq_true h, Bool.true_and]
          rw [marked_next, marked_next]
          exact low j h
        · show (decide (along s t (run j (start S)).pos < w) && _) = _
          rw [decide_eq_false h, Bool.false_and]
          cases q : marked Q (nextEdge (run j (start S))) with
          | false => rfl
          | true => exact absurd (side j hj hn q) h
      · intro j hj hn q
        exact case_yes (side j hj hn q)
    · have top : ∀ p, w + 4 * k + 4 * (((m : Int) - 1) * k) ≤ along s t (plus (jump s t (((m : Int) - 1) * k)) p) ↔
          w + 4 * k ≤ along s t p := by
        intro p
        rw [along_moved hs ht]
        omega
      refine grow
        (F := fun e => decide (w + 4 * k + 4 * (((m : Int) - 1) * k) ≤
            along s t (arrow (jump s t (((m : Int) - 1) * k)) e).src) &&
          marked Q' (arrow (jump s t (((m : Int) - 1) * k)) e))
        (F' := fun e => decide (w + 4 * k + 4 * (((m : Int) - 1) * k) ≤ along s t e.src) && marked Q' e)
        (g := arrow (jump s t (((m : Int) - 1) * k))) (Nat.le_of_lt hl) hu
        (fun e h => (Bool.and_eq_true_iff.mp h).2) ?_ ?_ ?_ ?_ (size known) old
      · exact known.high _ fun e h => by rw [decide_eq_false (by omega), Bool.false_and]
      · exact known'.high _ fun e h => by rw [decide_eq_false (by omega), Bool.false_and]
      · intro j hj hn
        by_cases h : w + 4 * k ≤ along s t (run j (start S)).pos
        · show (decide (_ ≤ along s t (plus _ (run j (start S)).pos)) && _) = _
          rw [decide_eq_true ((top _).mpr h), Bool.true_and]
          rw [marked_next, ← high j h, run_succ]
          rfl
        · show (decide (_ ≤ along s t (plus _ (run j (start S)).pos)) && _) = _
          rw [decide_eq_false fun g => h ((top _).mp g), Bool.false_and]
          cases q : marked Q (nextEdge (run j (start S))) with
          | false => rfl
          | true =>
            have up := side j hj hn q
            rw [marked_next, (inside j ⟨by omega, by omega⟩).1] at q
            exact absurd q Bool.false_ne_true
      · intro j hj hn q
        exact case_no (side j hj hn q)

/-! ## One line of the other axis -/

/-- The step from `p` to `q` crosses the line `v`. -/
def over (s t v : Int) (p q : Square) : Bool := side s t v p != side s t v q

theorem over_step (a : World) (s t v : Int) (n : Nat) :
    over s t v (run n a).pos (run (n + 1) a).pos = true ↔ CrossesAlong a s t v n := by
  unfold over side CrossesAlong
  by_cases p : along s t (run n a).pos < v <;> by_cases q : along s t (run (n + 1) a).pos < v <;> simp [p, q]

/-- An entry of a list of the other axis after the change. -/
def carried (s t w : Int) (k m : Nat) (s' t' : Int) (e : Fin 4 × Int) : Fin 4 × Int :=
  (e.1, if (s' * s) * e.2 < w then e.2 else along s' (-t') (jump s t (((m : Int) - 1) * k)) + e.2)

section line

variable {S : List Square} {s t s' t' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
  (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) {w v : Int} {k m : Nat}
  (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k))
  (ordered : Ordered (start S) s t w k s' t' v)

include hs ht hs' ht' other below free same ordered

/-- **The list of a line of the other axis.** At a moment when the two lines of the strip have been crossed equally
often, the new walk has the same list as the old one, with the entries moved with their side. -/
theorem cross_list {n u : Nat} (known : Match s t w k m (start S) (start (copiesAlong S s t w k m)) n u) :
    crossingsAlong (start (copiesAlong S s t w k m)) s' t' v u =
      (crossingsAlong (start S) s' t' v n).map (carried s t w k m s' t') := by
  have still : ∀ J p, side s' t' v (plus (jump s t J) p) = side s' t' v p := by
    intro J p
    unfold side
    rw [still_value hs ht hs' ht' other]
  have sameOver : ∀ J p q, over s' t' v (plus (jump s t J) p) (plus (jump s t J) q) = over s' t' v p q := by
    intro J p q
    unfold over
    rw [still, still]
  have kept := order_kept (Q := over s' t' v) (Q' := over s' t' v) hs ht below free same (fun _ _ => rfl)
    (fun _ _ => sameOver _ _ _)
    (fun i ins => by
      have none : over s' t' v (run i (start S)).pos (run (i + 1) (start S)).pos = false :=
        Bool.eq_false_iff.mpr fun h => ordered.1 i ((over_step _ _ _ _ _).mp h) ins
      exact ⟨none, fun j _ => by rw [sameOver, none]⟩)
    (fun i i' h q q' => ordered.2 i i' h ((over_step _ _ _ _ _).mp q) ((over_step _ _ _ _ _).mp q')) n u known
  rw [list_word, list_word]
  have words : ∀ (a : World) (n : Nat), word (side s' t' v) n a = (path n a).filter (marked (over s' t' v)) :=
    fun _ _ => rfl
  rw [words, words, kept, List.map_map, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show ((carry s t w k m e).dst.dir, along s' (-t') (carry s t w k m e).src) = carried s t w k m s' t' _
  unfold carry carried
  simp only [value_back hs ht hs' ht' other]
  by_cases h : along s t e.src < w
  · rw [case_yes h, case_yes h]
  · rw [case_no h, case_no h]
    show (e.dst.dir, along s' (-t') (plus _ e.src)) = _
    rw [plus_turn, along_plus, Int.add_comm]

end line

/-- A time after which nothing happens at the two lines, later than a given one. -/
theorem late {S : List Square} {s t w : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {k : Nat} (below : 0 < w)
    (same : SameListAlong (start S) s t w (w + 4 * k)) (n₀ : Nat) : ∃ n, n₀ ≤ n ∧
      Fixed (side s t w) (jump s t k) (start S) n ∧ ((∀ i, along s t (run (n + i) (start S)).pos < w) ∨
        ∀ i, w + 4 * k ≤ along s t (run (n + i) (start S)).pos) := by
  obtain ⟨n₁, h⟩ := same
  have h' : ∀ m, n₁ + n₀ ≤ m → crossingsAlong (start S) s t w m = crossingsAlong (start S) s t w (n₁ + n₀) ∧
      crossingsAlong (start S) s t (w + 4 * k) m = crossingsAlong (start S) s t (w + 4 * k) (n₁ + n₀) :=
    fun m hm => ⟨(h m (by omega)).1.trans (h _ (by omega)).1.symm,
      (h m (by omega)).2.1.trans (h _ (by omega)).2.1.symm⟩
  have now : crossingsAlong (start S) s t w (n₁ + n₀) = crossingsAlong (start S) s t (w + 4 * k) (n₁ + n₀) := by
    have := h (n₁ + n₀) (by omega)
    rw [this.1, this.2.1, this.2.2]
  have fixed := fixed_of_list hs ht now
  have last := last_side (start_below below S) (side_nest hs ht w k) fixed
    (side_stays fun m hm => (h' m hm).1) (by rw [far_side hs ht]; exact side_stays fun m hm => (h' m hm).2)
  refine ⟨n₁ + n₀, by omega, fixed, ?_⟩
  rw [far_side hs ht] at last
  rcases last with h | h
  · exact Or.inl fun i => of_decide_eq_true (h i)
  · exact Or.inr fun i => by have := of_decide_eq_false (h i); omega

public section

/-- **The lines of the other axis keep their lists.** Let the two lines `v, v'` of the other axis have equal finite
lists, and let `Ordered` hold for both. Then, after the strip has been taken out or repeated, they have
equal finite lists again. If each pair of lines had been crossed equally often when the last square of the start was
visited for the first time, this is so again for `v, v'`. -/
theorem lists_across (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (below : 0 < w) (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (v v' : Int)
    (ordered : Ordered (start S) s t w k s' t' v) (ordered' : Ordered (start S) s t w k s' t' v')
    (equal : SameListAlong (start S) s' t' v v') :
    SameListAlong (start (copiesAlong S s t w k m)) s' t' v v' ∧
      ∀ N, Complete S N → EvenAt (start S) s t w k N →
        (crossingsAlong (start S) s' t' v N).length = (crossingsAlong (start S) s' t' v' N).length →
          ∃ M, Complete (copiesAlong S s t w k m) M ∧
            (crossingsAlong (start (copiesAlong S s t w k m)) s' t' v M).length =
              (crossingsAlong (start (copiesAlong S s t w k m)) s' t' v' M).length := by
  constructor
  · obtain ⟨n₀, g⟩ := equal
    obtain ⟨n, hn, fixed, last⟩ := late hs ht below same n₀
    obtain ⟨u, known⟩ := match_copies hs ht below free fixed m
    have quiet : ∀ m, n ≤ m → crossingsAlong (start S) s' t' v m = crossingsAlong (start S) s' t' v n ∧
        crossingsAlong (start S) s' t' v' m = crossingsAlong (start S) s' t' v' n :=
      fun m hm => ⟨(g m (by omega)).1.trans (g _ hn).1.symm, (g m (by omega)).2.1.trans (g _ hn).2.1.symm⟩
    have done : ∀ x, (∀ m, n ≤ m → crossingsAlong (start S) s' t' x m = crossingsAlong (start S) s' t' x n) →
        ∀ i, u ≤ i → crossingsAlong (start (copiesAlong S s t w k m)) s' t' x i =
          crossingsAlong (start (copiesAlong S s t w k m)) s' t' x u := by
      intro x quiet i hi
      have stay := side_stays quiet
      have place : ∀ i, side s' t' x (run (u + i) (start (copiesAlong S s t w k m))).pos =
          side s' t' x (run (n + i) (start S)).pos := by
        intro i
        obtain ⟨J, _, e⟩ := copy_move.mp (known.rest last i)
        unfold side
        rw [e, still_value hs ht hs' ht' other]
      have := list_const (fun i => (place i).trans ((stay i).trans (place 0).symm)) (i - u)
      rwa [show u + (i - u) = i by omega] at this
    refine ⟨u, fun i hi => ⟨done v (fun m hm => (quiet m hm).1) i hi, done v' (fun m hm => (quiet m hm).2) i hi, ?_⟩⟩
    have now := g n hn
    rw [cross_list hs ht hs' ht' other below free same ordered known,
      cross_list hs ht hs' ht' other below free same ordered' known,
      now.1, now.2.1, now.2.2]
  · intro N all even even'
    obtain ⟨u, known⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same even)) m
    exact ⟨u, complete_copies all hs ht below free known, by
      rw [cross_list hs ht hs' ht' other below free same ordered known,
        cross_list hs ht hs' ht' other below free same ordered' known, List.length_map, List.length_map, even']⟩

/-- A strip of the other axis visitsBy where it is, and visitsBy empty. -/
theorem empty_across (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k m : Nat)
    (free : EmptyAlong S s t w k) (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1)
    (other : s' * t' = -(s * t)) (v : Int) (j : Nat) (free' : EmptyAlong S s' t' v j) :
    EmptyAlong (copiesAlong S s t w k m) s' t' v j := by
  intro y' hy'
  obtain ⟨y, hy, copy⟩ := (mem_copies free m y').mp hy'
  obtain ⟨J, _, rfl⟩ := copy_move.mp copy
  rw [still_value hs ht hs' ht' other]
  exact free' y hy

/-- **The condition in terms of visits.** Let no visited square lie in both strips, and let the two lines of the first
strip have been crossed equally often whenever the ant stands in the second strip. If the lines of the second
strip have equal finite lists, `Ordered` holds for both. -/
theorem ordered_of_visits (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (hk : 0 < k) (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (v : Int)
    (j : Nat) (hj : 0 < j) (equal : SameListAlong a s' t' v (v + 4 * j))
    (apart : ∀ n, ¬(InStrip s t w k (run n a).pos ∧ InStrip s' t' v j (run n a).pos))
    (order : ∀ n, InStrip s' t' v j (run n a).pos → EvenAt a s t w k n) :
    Ordered a s t w k s' t' v ∧ Ordered a s t w k s' t' (v + 4 * j) := by
  suffices calm : (∀ n, CrossesAlong a s' t' v n → ¬InStrip s t w k (run n a).pos ∧ EvenAt a s t w k n) ∧
      ∀ n, CrossesAlong a s' t' (v + 4 * j) n → ¬InStrip s t w k (run n a).pos ∧ EvenAt a s t w k n from
    ⟨⟨fun n c => (calm.1 n c).1, fun _ n h _ c _ => ⟨n, h, Nat.le_refl n, (calm.1 n c).2⟩⟩,
      ⟨fun n c => (calm.2 n c).1, fun _ n h _ c _ => ⟨n, h, Nat.le_refl n, (calm.2 n c).2⟩⟩⟩
  obtain ⟨n₀, h⟩ := equal
  -- An entry of the list of a line, and the step behind it.
  have entry : ∀ x n, CrossesAlong a s' t' x n →
      ((run (n + 1) a).dir, along s' (-t') (run n a).pos) ∈ crossingsAlong a s' t' x (n + 1 + n₀) := by
    intro x n c
    obtain ⟨R, e⟩ := list_front a s' t' x (n + 1) n₀
    rw [e, list_succ, case_yes c]
    simp
  have source : ∀ x N e, e ∈ crossingsAlong a s' t' x N → ∃ n, CrossesAlong a s' t' x n ∧
      ((run (n + 1) a).dir, along s' (-t') (run n a).pos) = e := by
    intro x N e he
    unfold crossingsAlong at he
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp he
    exact ⟨n, of_decide_eq_true (List.mem_filter.mp hn).2, rfl⟩
  have lists : ∀ n, crossingsAlong a s' t' v (n + 1 + n₀) = crossingsAlong a s' t' (v + 4 * j) (n + 1 + n₀) := by
    intro n
    have := h (n + 1 + n₀) (by omega)
    rw [this.1, this.2.1, this.2.2]
  -- What one step does on both axes.
  have value : ∀ n x : Nat, (run (n + 1) a).dir = (run (x + 1) a).dir →
      along s' (-t') (run n a).pos = along s' (-t') (run x a).pos →
        along s t (run n a).pos = along s t (run x a).pos ∧
          along s t (run (n + 1) a).pos = along s t (run (x + 1) a).pos ∧
            along s' t' (run (n + 1) a).pos - along s' t' (run n a).pos =
              along s' t' (run (x + 1) a).pos - along s' t' (run x a).pos := by
    intro n x d e
    have first : along s t (run n a).pos = along s t (run x a).pos := by
      rw [← value_back hs ht hs' ht' other, ← value_back hs ht hs' ht' other, e]
    refine ⟨first, ?_, ?_⟩
    · rw [pos_succ a n, pos_succ a x, along_plus, along_plus, d, first]
    · rw [pos_succ a n, pos_succ a x, along_plus, along_plus, d]
      omega
  have near : ∀ n, (along s t (run (n + 1) a).pos = along s t (run n a).pos + 1 ∨
      along s t (run (n + 1) a).pos = along s t (run n a).pos - 1) ∧
        (along s' t' (run (n + 1) a).pos = along s' t' (run n a).pos + 1 ∨
          along s' t' (run (n + 1) a).pos = along s' t' (run n a).pos - 1) := by
    intro n
    rw [pos_succ, along_plus, along_plus]
    generalize (run (n + 1) a).dir = e
    constructor
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        match e with
        | 0 | 1 | 2 | 3 => simp [along, unit] <;> omega
    · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;>
        match e with
        | 0 | 1 | 2 | 3 => simp [along, unit] <;> omega
  -- The common part: a step over one line and its partner over the other one.
  have pair : ∀ n x, CrossesAlong a s' t' v n → CrossesAlong a s' t' (v + 4 * j) x →
      (run (n + 1) a).dir = (run (x + 1) a).dir → along s' (-t') (run n a).pos = along s' (-t') (run x a).pos →
        (¬InStrip s t w k (run n a).pos ∧ ¬InStrip s t w k (run (n + 1) a).pos) ∧
          (¬InStrip s t w k (run x a).pos ∧ ¬InStrip s t w k (run (x + 1) a).pos) := by
    intro n x c c' d e
    obtain ⟨p, q, r⟩ := value n x d e
    have near₁ := (near n).2
    have near₂ := (near x).2
    have a₁ := apart n
    have a₂ := apart (n + 1)
    have a₃ := apart x
    have a₄ := apart (x + 1)
    unfold CrossesAlong at c c'
    unfold InStrip at a₁ a₂ a₃ a₄ ⊢
    omega
  -- The numbers at a step over a line, from the end of the step that lies in the second strip.
  have even : ∀ n, ¬InStrip s t w k (run n a).pos → ¬InStrip s t w k (run (n + 1) a).pos →
      (InStrip s' t' v j (run n a).pos ∨ InStrip s' t' v j (run (n + 1) a).pos) →
        EvenAt a s t w k n := by
    intro n out out' ins
    rcases ins with ins | ins
    · exact order n ins
    · have := order (n + 1) ins
      have none : ¬CrossesAlong a s t w n ∧ ¬CrossesAlong a s t (w + 4 * k) n := by
        have := (near n).1
        unfold CrossesAlong
        unfold InStrip at out out'
        omega
      unfold EvenAt at this ⊢
      rwa [list_succ, list_succ, case_no none.1, case_no none.2, List.append_nil, List.append_nil] at this
  constructor
  · intro n c
    have he := entry v n c
    rw [lists n] at he
    obtain ⟨x, c', e⟩ := source _ _ _ he
    have out := (pair n x c c' (congrArg Prod.fst e).symm (congrArg Prod.snd e).symm).1
    refine ⟨out.1, even n out.1 out.2 ?_⟩
    have := (near n).2
    unfold CrossesAlong at c
    unfold InStrip
    omega
  · intro x c'
    have he := entry (v + 4 * j) x c'
    rw [← lists x] at he
    obtain ⟨n, c, e⟩ := source _ _ _ he
    have out := (pair n x c c' (congrArg Prod.fst e) (congrArg Prod.snd e)).2
    refine ⟨out.1, even x out.1 out.2 ?_⟩
    have := (near x).2
    unfold CrossesAlong at c'
    unfold InStrip
    omega

/-- **Equal numbers on one side.** Let no step over the line `v` begin or end in the strip, and let the two lines of the
strip have been crossed equally often before every step over `v` that begins below the strip, or before every one that begins
above it. Then `Ordered` holds for `v`. -/
theorem ordered_of_side (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (s' t' v : Int)
    (out : ∀ n, CrossesAlong a s' t' v n → ¬InStrip s t w k (run n a).pos ∧ ¬InStrip s t w k (run (n + 1) a).pos)
    (even : (∀ n, CrossesAlong a s' t' v n → along s t (run n a).pos < w → EvenAt a s t w k n) ∨
      ∀ n, CrossesAlong a s' t' v n → ¬along s t (run n a).pos < w → EvenAt a s t w k n) :
    Ordered a s t w k s' t' v := by
  refine ⟨fun n c => (out n c).1, fun n n' less c c' sides => ?_⟩
  have next : EvenAt a s t w k n → EvenAt a s t w k (n + 1) := by
    intro h
    by_cases zero : k = 0
    · subst zero
      unfold EvenAt
      rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
    · have near : along s t (run (n + 1) a).pos = along s t (run n a).pos + 1 ∨
          along s t (run (n + 1) a).pos = along s t (run n a).pos - 1 := by
        rw [pos_succ, along_plus]
        generalize (run (n + 1) a).dir = e
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
          match e with
          | 0 | 1 | 2 | 3 => simp [along, unit] <;> omega
      have none : ¬CrossesAlong a s t w n ∧ ¬CrossesAlong a s t (w + 4 * k) n := by
        have := out n c
        unfold CrossesAlong
        unfold InStrip at this
        omega
      unfold EvenAt at h ⊢
      rwa [list_succ, list_succ, case_no none.1, case_no none.2, List.append_nil, List.append_nil]
  have one : EvenAt a s t w k n ∨ EvenAt a s t w k n' := by
    by_cases h : along s t (run n a).pos < w
    · have h' : ¬along s t (run n' a).pos < w := fun g => sides ⟨fun _ => g, fun _ => h⟩
      rcases even with e | e
      · exact Or.inl (e n c h)
      · exact Or.inr (e n' c' h')
    · have h' : along s t (run n' a).pos < w := Decidable.byContradiction fun g => sides ⟨fun x => absurd x h, fun x => absurd x g⟩
      rcases even with e | e
      · exact Or.inr (e n' c' h')
      · exact Or.inl (e n c h)
  rcases one with h | h
  · exact ⟨n + 1, by omega, by omega, next h⟩
  · exact ⟨n', less, Nat.le_refl n', h⟩

/-! ## The condition from numbered lists -/

/-- The numbers that `number` gives to the crossings of the line `v` in the first `n` steps. -/
@[expose] def numbersAlong (a : World) (s t v : Int) (number : Nat → Nat) (n : Nat) : List Nat :=
  ((List.range n).filter fun i => decide (CrossesAlong a s t v i)).map number

/-- The crossings of the two lines have the same numbers. -/
@[expose] def SameNumbers (a : World) (s t v v' : Int) (number : Nat → Nat) : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → numbersAlong a s t v number n = numbersAlong a s t v' number n

/-- The number of complete passages through the values `x, …, z - 1` in the first `n` steps. The ant starts below `x`.
So after an even number of passages the next one ends when the ant comes to a value of at least `z`, and after an odd
number when it comes below `x`. The number of a crossing in step `n` is `passages … n`. -/
@[expose] def passages (a : World) (s t x z : Int) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (passages a s t x z n % 2 = 0 ∧ z ≤ along s t (run (n + 1) a).pos) ∨
        (passages a s t x z n % 2 = 1 ∧ along s t (run (n + 1) a).pos < x) then passages a s t x z n + 1
    else passages a s t x z n

/-- The number of visits to the values `x, …, z - 1` that have begun in the first `n` steps. A visit begins with the
step that enters these values, so the number of a crossing in step `n` is `visitsBy … (n + 1)`. -/
@[expose] def visitsBy (a : World) (s t x z : Int) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if ¬(x ≤ along s t (run n a).pos ∧ along s t (run n a).pos < z) ∧
        (x ≤ along s t (run (n + 1) a).pos ∧ along s t (run (n + 1) a).pos < z) then visitsBy a s t x z n + 1
    else visitsBy a s t x z n

theorem grows {f : Nat → Nat} (h : ∀ n, f n ≤ f (n + 1)) {m n : Nat} (le : m ≤ n) : f m ≤ f n := by
  obtain ⟨d, rfl⟩ := Nat.le.dest le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (h _)

theorem passages_grow (a : World) (s t x z : Int) (n : Nat) : passages a s t x z n ≤ passages a s t x z (n + 1) := by
  rw [passages]
  split <;> omega

theorem visitsBy_grow (a : World) (s t x z : Int) (n : Nat) : visitsBy a s t x z n ≤ visitsBy a s t x z (n + 1) := by
  rw [visitsBy]
  split <;> omega

/-- If the numbers up to a moment are at most `p` and the later ones larger, equal numbers of the crossings mean that
both lines have been crossed equally often at this moment. -/
theorem even_of_numbers {a : World} {s t w : Int} {k : Nat} {number : Nat → Nat}
    (same : SameNumbers a s t w (w + 4 * k) number) {i p : Nat} (small : ∀ j, j < i → number j ≤ p)
    (large : ∀ j, i ≤ j → CrossesAlong a s t w j ∨ CrossesAlong a s t (w + 4 * k) j → p < number j) :
    EvenAt a s t w k i := by
  obtain ⟨n₀, h⟩ := same
  have count : ∀ v, (∀ j, i ≤ j → CrossesAlong a s t v j → p < number j) → ∀ d,
      ((numbersAlong a s t v number (i + d)).filter fun x => decide (x ≤ p)).length =
        (crossingsAlong a s t v i).length := by
    intro v large d
    induction d with
    | zero =>
      have : (numbersAlong a s t v number (i + 0)).filter (fun x => decide (x ≤ p)) =
          numbersAlong a s t v number i := by
        refine List.filter_eq_self.mpr fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact decide_eq_true (small j (List.mem_range.mp (List.mem_filter.mp hj).1))
      rw [this]
      unfold numbersAlong crossingsAlong
      rw [List.length_map, List.length_map]
    | succ d ih =>
      rw [← ih]
      unfold numbersAlong
      rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.map_append, List.filter_append, List.length_append]
      by_cases c : CrossesAlong a s t v (i + d)
      · have := large (i + d) (by omega) c
        simp [c, this]
      · simp [c]
  have first := count w (fun j hj c => large j hj (Or.inl c)) n₀
  have second := count (w + 4 * k) (fun j hj c => large j hj (Or.inr c)) n₀
  rw [h (i + n₀) (by omega)] at first
  exact first.symm.trans second

/-- Let the lists of the two lines of the strip agree together with the numbers of the complete passages through the
values `x, …, z - 1`. Then between two moments at which the ant stands on different sides of these values there is one
at which both lines have been crossed equally often. -/
theorem moment_of_passages (S : List Square) (s t w : Int) (k : Nat) (x z : Int) (hx : 0 < x) (hw : x ≤ w)
    (hz : w + 4 * k ≤ z) (same : SameNumbers (start S) s t w (w + 4 * k) (passages (start S) s t x z)) (n n' : Nat)
    (less : n < n') (out : ¬(x ≤ along s t (run n (start S)).pos ∧ along s t (run n (start S)).pos < z))
    (out' : ¬(x ≤ along s t (run n' (start S)).pos ∧ along s t (run n' (start S)).pos < z))
    (sides : ¬(along s t (run n (start S)).pos < w ↔ along s t (run n' (start S)).pos < w)) :
    ∃ i, n < i ∧ i ≤ n' ∧ EvenAt (start S) s t w k i := by
  have low : ∀ n, along s t (run n (start S)).pos < x → passages (start S) s t x z n % 2 = 0 := by
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      rw [passages]
      split <;> omega
  have high : ∀ n, z ≤ along s t (run n (start S)).pos → passages (start S) s t x z n % 2 = 1 := by
    intro n h
    cases n with
    | zero =>
      have : along s t (run 0 (start S)).pos = 0 := by show s * 0 + t * 0 = 0; omega
      omega
    | succ n =>
      rw [passages]
      split <;> omega
  have up := grows (passages_grow (start S) s t x z) (Nat.le_of_lt less)
  have more : passages (start S) s t x z n < passages (start S) s t x z n' := by
    by_cases h : along s t (run n (start S)).pos < w
    · have := low n (by omega)
      have := high n' (by omega)
      omega
    · have := high n (by omega)
      have := low n' (by omega)
      omega
  obtain ⟨i, hi, few, later⟩ := last_one (P := fun i => passages (start S) s t x z i ≤ passages (start S) s t x z n)
    n' ⟨n, less, Nat.le_refl _⟩
  have hn : n ≤ i := Nat.le_of_not_lt fun h => later n h less (Nat.le_refl _)
  have next : passages (start S) s t x z n < passages (start S) s t x z (i + 1) := by
    by_cases e : i + 1 = n'
    · rw [e]
      exact more
    · exact Nat.lt_of_not_le (later (i + 1) (by omega) (by omega))
  refine ⟨i + 1, by omega, by omega, even_of_numbers same (p := passages (start S) s t x z n) (fun j hj => ?_)
    fun j hj _ => ?_⟩
  · exact Nat.le_trans (grows (passages_grow (start S) s t x z) (by omega)) few
  · exact Nat.lt_of_lt_of_le next (grows (passages_grow (start S) s t x z) hj)

/-- **Numbers of the complete passages** (Section 5). If the lists of the two lines of the strip agree
together with these numbers, `Ordered` holds for every line of the other axis that is crossed by no step on the values
`x, …, z - 1`. -/
theorem ordered_of_passages (S : List Square) (s t w : Int) (k : Nat) (x z : Int) (hx : 0 < x) (hw : x ≤ w)
    (hz : w + 4 * k ≤ z) (same : SameNumbers (start S) s t w (w + 4 * k) (passages (start S) s t x z)) (s' t' v : Int)
    (apart : ∀ n, CrossesAlong (start S) s' t' v n →
      ¬(x ≤ along s t (run n (start S)).pos ∧ along s t (run n (start S)).pos < z)) :
    Ordered (start S) s t w k s' t' v :=
  ⟨fun n c ins => apart n c (by unfold InStrip at ins; omega), fun n n' less c c' sides =>
    moment_of_passages S s t w k x z hx hw hz same n n' less (apart n c) (apart n' c') sides⟩

/-- After the last crossings of the two lines every moment is one with equal numbers. -/
theorem even_late {a : World} {s t w : Int} {k : Nat} (same : SameListAlong a s t w (w + 4 * k)) :
    ∃ n₀, ∀ n, n₀ ≤ n → EvenAt a s t w k n := by
  obtain ⟨n₀, h⟩ := same
  refine ⟨n₀, fun n hn => ?_⟩
  have := h n hn
  unfold EvenAt
  rw [this.1, this.2.1, this.2.2]

/-- **The order outside of a part of the gap** (Section 5). Let the lists of the two lines agree together
with the numbers of the complete passages. Then the changed walk makes the steps on values outside of
`x, …, z - 1`, moved with their side, in the old order. This is said for the first `n` steps of the old walk, for every
`n` at which both lines have been crossed equally often, so by `even_late` for all large `n`. -/
theorem outside_order (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (x z : Int) (hx : 0 < x) (hw : x ≤ w) (hz : w + 4 * k ≤ z) (free : EmptyAlong S s t w k)
    (same : SameListAlong (start S) s t w (w + 4 * k))
    (numbers : SameNumbers (start S) s t w (w + 4 * k) (passages (start S) s t x z)) (m n : Nat)
    (even : EvenAt (start S) s t w k n) :
    ∃ u, stepsIn (fun y => decide (along s t y < x ∨ z + 4 * (((m : Int) - 1) * k) ≤ along s t y))
        (start (copiesAlong S s t w k m)) u =
      (stepsIn (fun y => decide (along s t y < x ∨ z ≤ along s t y)) (start S) n).map fun e =>
        if along s t e.1 < w then e
        else (plus (2 * s * (((m : Int) - 1) * k), 2 * t * (((m : Int) - 1) * k)) e.1,
          plus (2 * s * (((m : Int) - 1) * k), 2 * t * (((m : Int) - 1) * k)) e.2) := by
  have below : 0 < w := by omega
  have top : 0 ≤ (m : Int) * k := Int.mul_nonneg (by omega) (by omega)
  have split : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
  obtain ⟨u, known⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same even)) m
  refine ⟨u, ?_⟩
  have kept := order_kept (Q := fun y _ => decide (along s t y < x ∨ z ≤ along s t y))
    (Q' := fun y _ => decide (along s t y < x ∨ z + 4 * (((m : Int) - 1) * k) ≤ along s t y)) hs ht below free same
    (fun _ h => decide_eq_decide.mpr (by omega))
    (fun _ h => decide_eq_decide.mpr (by rw [along_moved hs ht]; omega))
    (fun i ins => by
      unfold InStrip at ins
      refine ⟨decide_eq_false (by omega), fun j hj => decide_eq_false ?_⟩
      have some : 0 ≤ (j : Int) * k := Int.mul_nonneg (by omega) (by omega)
      have less : (j : Int) * k + k ≤ (m : Int) * k := by
        have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        exact_mod_cast this
      rw [along_moved hs ht]
      omega)
    (fun i i' h q q' sides => moment_of_passages S s t w k x z hx hw hz numbers i i' h
      (by have := of_decide_eq_true q; omega) (by have := of_decide_eq_true q'; omega) sides) n u known
  rw [steps_path, steps_path]
  refine (congrArg (List.map fun e => (e.src, e.dst.pos)) kept).trans ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show ((carry s t w k m e).src, (carry s t w k m e).dst.pos) = _
  unfold carry
  simp only [Function.comp]
  by_cases h : along s t e.src < w
  · rw [case_yes h, case_yes h]
  · rw [case_no h, case_no h]
    rfl

/-- **Numbers of the visits** (Section 6). Let the lists of the two lines of the strip agree together with the numbers of
the visits to the values `x, …, z - 1`. Then both lines have been crossed equally often whenever the ant stands outside of
these values. -/
theorem even_of_visit_numbers (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat) (x z : Int)
    (hw : x ≤ w) (hz : w + 4 * k ≤ z) (same : SameNumbers a s t w (w + 4 * k) fun n => visitsBy a s t x z (n + 1)) (n : Nat)
    (out : ¬(x ≤ along s t (run n a).pos ∧ along s t (run n a).pos < z)) : EvenAt a s t w k n := by
  by_cases zero : k = 0
  · subst zero
    unfold EvenAt
    rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
  refine even_of_numbers same (p := visitsBy a s t x z n) (fun j hj => grows (visitsBy_grow a s t x z) hj) fun j hj c => ?_
  -- After the moment `n` a visit begins before the ant stands on the values again.
  have entered : ∀ m, n ≤ m → (x ≤ along s t (run m a).pos ∧ along s t (run m a).pos < z) →
      visitsBy a s t x z n < visitsBy a s t x z m := by
    intro m hm ins
    have ne : n ≠ m := fun e => out (e ▸ ins)
    obtain ⟨i, hi, ⟨hn, off⟩, later⟩ := last_one
      (P := fun i => n ≤ i ∧ ¬(x ≤ along s t (run i a).pos ∧ along s t (run i a).pos < z)) m ⟨n, by omega, Nat.le_refl n, out⟩
    have on : x ≤ along s t (run (i + 1) a).pos ∧ along s t (run (i + 1) a).pos < z := by
      by_cases e : i + 1 = m
      · rw [e]
        exact ins
      · exact Decidable.byContradiction fun h => later (i + 1) (by omega) (by omega) ⟨by omega, h⟩
    have one : visitsBy a s t x z (i + 1) = visitsBy a s t x z i + 1 := by
      rw [visitsBy]
      exact case_yes ⟨off, on⟩
    have := grows (visitsBy_grow a s t x z) hn
    have := grows (visitsBy_grow a s t x z) (show i + 1 ≤ m from hi)
    omega
  have near : along s t (run (j + 1) a).pos = along s t (run j a).pos + 1 ∨
      along s t (run (j + 1) a).pos = along s t (run j a).pos - 1 := by
    rw [pos_succ, along_plus]
    generalize (run (j + 1) a).dir = e
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      match e with
      | 0 | 1 | 2 | 3 => simp [along, unit] <;> omega
  have touch : (x ≤ along s t (run j a).pos ∧ along s t (run j a).pos < z) ∨
      (x ≤ along s t (run (j + 1) a).pos ∧ along s t (run (j + 1) a).pos < z) := by
    clear entered same out
    rcases c with c | c <;> unfold CrossesAlong at c <;> omega
  rcases touch with h | h
  · exact Nat.lt_of_lt_of_le (entered j hj h) (visitsBy_grow a s t x z j)
  · exact entered (j + 1) (by omega) h

/-- With the numbers of the visits, `Ordered` holds for every line of the other axis that is crossed by no step on
the values `x, …, z - 1`. -/
theorem ordered_of_visit_numbers (a : World) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (x z : Int) (hw : x ≤ w) (hz : w + 4 * k ≤ z)
    (same : SameNumbers a s t w (w + 4 * k) fun n => visitsBy a s t x z (n + 1)) (s' t' v : Int)
    (apart : ∀ n, CrossesAlong a s' t' v n → ¬(x ≤ along s t (run n a).pos ∧ along s t (run n a).pos < z)) :
    Ordered a s t w k s' t' v :=
  ⟨fun n c ins => apart n c (by unfold InStrip at ins; omega), fun _ n' less _ c' _ =>
    ⟨n', less, Nat.le_refl n', even_of_visit_numbers a s t hs ht w k x z hw hz same n' (apart n' c')⟩⟩

/-! ## The consequence for a start with two gaps -/

/-- **Strips on both axes.** Let a start have a strip `w` along one axis and a strip `v` along the other one, each with
the conditions of `fresh`, and let `Ordered` hold for the lines of `v`. Only the walk from this one start is
asked. Then for all numbers `l` of copies of the first and `i` of the second the changed start has the same end as the
old one, and its new squares are the copies of the copies of the new squares of the old one. -/
theorem two_axes (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (v : Int) (j : Nat)
    (below : 0 < w) (below' : 0 < v) (free : EmptyAlong S s t w k) (free' : EmptyAlong S s' t' v j)
    (same : SameListAlong (start S) s t w (w + 4 * k)) (same' : SameListAlong (start S) s' t' v (v + 4 * j))
    (ordered : Ordered (start S) s t w k s' t' v) (ordered' : Ordered (start S) s t w k s' t' (v + 4 * j)) (N : Nat)
    (all : Complete S N) (even : EvenAt (start S) s t w k N) (even' : EvenAt (start S) s' t' v j N)
    (l i : Nat) :
    (Highway (start (copiesAlong (copiesAlong S s t w k l) s' t' v j i)) ↔ Highway (start S)) ∧
      ∀ z', New (copiesAlong (copiesAlong S s t w k l) s' t' v j i) z' ↔
        ∃ z y, New S z ∧ CopyOf s t w k l z y ∧ CopyOf s' t' v j i y z' := by
  obtain ⟨list, time⟩ := lists_across S s t hs ht w k below free same l s' t' hs' ht' other v (v + 4 * j)
    ordered ordered' same'
  obtain ⟨M, all', even''⟩ := time N all even even'
  have empty := empty_across S s t hs ht w k l free s' t' hs' ht' other v j free'
  have first := fresh S s t hs ht w k below free same N all even l
  have second := fresh _ s' t' hs' ht' v j below' empty list M all' even'' i
  refine ⟨(strip_along _ s' t' hs' ht' v j below' empty list i).trans (strip_along S s t hs ht w k below free same l),
    fun z' => ?_⟩
  rw [second.2]
  constructor
  · rintro ⟨y, new, copy⟩
    obtain ⟨z, new, copy'⟩ := (first.2 y).mp new
    exact ⟨z, y, new, copy', copy⟩
  · rintro ⟨z, y, new, copy', copy⟩
    exact ⟨y, (first.2 y).mpr ⟨z, new, copy'⟩, copy⟩

/-- **Two gaps, with the numbers of the visits.** Let `x, …, z - 1` be values of one axis and `x', …, z' - 1` values of the
other one, all of them without squares of the start and larger than 0. In each part let two lines have equal finite lists,
together with the numbers of the visits to the part, and let the ant cross the two lines of the second part by no
step on the first one. Then this one walk decides all numbers of copies of both strips, and gives all new squares. -/
theorem two_gaps (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k : Nat) (x z : Int)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (v : Int) (j : Nat)
    (x' z' : Int) (hx : 0 < x) (hw : x ≤ w) (hz : w + 4 * k ≤ z) (hx' : 0 < x') (hv : x' ≤ v) (hz' : v + 4 * j ≤ z')
    (free : ∀ y ∈ S, ¬(x ≤ along s t y ∧ along s t y < z)) (free' : ∀ y ∈ S, ¬(x' ≤ along s' t' y ∧ along s' t' y < z'))
    (same : SameListAlong (start S) s t w (w + 4 * k)) (same' : SameListAlong (start S) s' t' v (v + 4 * j))
    (numbers : SameNumbers (start S) s t w (w + 4 * k) fun n => visitsBy (start S) s t x z (n + 1))
    (numbers' : SameNumbers (start S) s' t' v (v + 4 * j) fun n => visitsBy (start S) s' t' x' z' (n + 1))
    (apart : ∀ n, CrossesAlong (start S) s' t' v n ∨ CrossesAlong (start S) s' t' (v + 4 * j) n →
      ¬(x ≤ along s t (run n (start S)).pos ∧ along s t (run n (start S)).pos < z))
    (N : Nat) (all : Complete S N) (l i : Nat) :
    (Highway (start (copiesAlong (copiesAlong S s t w k l) s' t' v j i)) ↔ Highway (start S)) ∧
      ∀ y', New (copiesAlong (copiesAlong S s t w k l) s' t' v j i) y' ↔
        ∃ y y₁, New S y ∧ CopyOf s t w k l y y₁ ∧ CopyOf s' t' v j i y₁ y' := by
  -- After `N` steps the ant stands on a square of the start or on `(0, 0)`.
  have place : ∀ s t x z : Int, 0 < x → (∀ y ∈ S, ¬(x ≤ along s t y ∧ along s t y < z)) →
      ¬(x ≤ along s t (run N (start S)).pos ∧ along s t (run N (start S)).pos < z) := by
    intro s t x z hx free
    cases N with
    | zero =>
      show ¬(x ≤ s * 0 + t * 0 ∧ _)
      omega
    | succ N =>
      obtain ⟨y, hy, never⟩ := all.2 N (Nat.lt_succ_self N)
      obtain ⟨i, hi, e⟩ := all.1 y hy
      have : i = N + 1 := by
        have : ¬i ≤ N := fun h => never i h e
        omega
      rw [← this, e]
      exact free y hy
  exact two_axes S s t hs ht w k s' t' hs' ht' other v j (by omega) (by omega)
    (fun y hy ins => free y hy (by omega)) (fun y hy ins => free' y hy (by omega)) same same'
    (ordered_of_visit_numbers _ s t hs ht w k x z hw hz numbers s' t' v fun n c => apart n (Or.inl c))
    (ordered_of_visit_numbers _ s t hs ht w k x z hw hz numbers s' t' (v + 4 * j) fun n c => apart n (Or.inr c)) N all
    (even_of_visit_numbers _ s t hs ht w k x z hw hz numbers N (place s t x z hx free))
    (even_of_visit_numbers _ s' t' hs' ht' v j x' z' hv hz' numbers' N (place s' t' x' z' hx' free')) l i

/-- The order of the two changes does not matter for the start. -/
theorem copies_turn (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int) (k l : Nat)
    (s' t' : Int) (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (other : s' * t' = -(s * t)) (v : Int) (j i : Nat) :
    copiesAlong (copiesAlong S s t w k l) s' t' v j i = copiesAlong (copiesAlong S s' t' v j i) s t w k l := by
  unfold copiesAlong
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  have back : s * t = -(s' * t') := by omega
  have one := still_value hs ht hs' ht' other
  have two := still_value hs' ht' hs ht back
  show shiftAlong s' t' v _ (shiftAlong s t w _ z) = shiftAlong s t w _ (shiftAlong s' t' v _ z)
  by_cases h : w ≤ along s t z <;> by_cases g : v ≤ along s' t' z
  · rw [shift_high (y := z) h, shift_high (by rw [one]; exact g), shift_high (y := z) g,
      shift_high (by rw [two]; exact h), ← plus_assoc,
      ← plus_assoc, plus_turn (jump s' t' _) (jump s t _)]
  · rw [shift_high h, shift_low (by rw [one]; omega), shift_low (y := z) (by omega), shift_high h]
  · rw [shift_low (y := z) (by omega), shift_high g, shift_low (by rw [two]; omega)]
  · rw [shift_low (y := z) (w := w) (by omega), shift_low (y := z) (w := v) (by omega), shift_low (y := z) (by omega)]

end

end AntSurgery
