module

public import AntSurgery.Defs
import AntSurgery.Walk

/-!
# The tree of starts

Lemma `tree` of the section "The tree of starts", and what the section takes from it: every start has
the same walk as one of the starts that are found by going down the tree.
-/

namespace AntSurgery

open Walk

public section

/-- The walk stands on `z` in step `n` for the first time. -/
@[expose] def First (a : World) (z : Square) (n : Nat) : Prop :=
  (run n a).pos = z ∧ ∀ m, m < n → (run m a).pos ≠ z

/-- The square `q` is new for the start `S`: it is not in `S`, and the walk from `S` visits it for the
first time after all squares of `S`. -/
@[expose] def New (S : List Square) (q : Square) : Prop :=
  q ∉ S ∧ ∃ n, First (start S) q n ∧ ∀ z ∈ S, ∃ m, m < n ∧ First (start S) z m

/-- The starts that are found by going down the tree. The root is the empty grid, and a child has one
new square more. -/
inductive InTree : List Square → Prop
  | root : InTree []
  | child {S : List Square} {q : Square} : InTree S → New S q → InTree (S ++ [q])

end

theorem First.unique {a : World} {z : Square} {m n : Nat} (hm : First a z m) (hn : First a z n) :
    m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact absurd hm.1 (hn.2 m h)
  · exact h
  · exact absurd hn.1 (hm.2 n h)

/-- A square that is visited is visited for the first time. -/
theorem first_exists {a : World} {z : Square} {n : Nat} (h : (run n a).pos = z) : ∃ m, First a z m := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases early : ∃ m, m < n ∧ (run m a).pos = z
    · obtain ⟨m, hm, e⟩ := early
      exact ih m hm e
    · exact ⟨n, h, fun m hm e => early ⟨m, hm, e⟩⟩

/-- Starts that differ only in squares that the first walk does not visit before step `n`. -/
theorem same_walk (S P : List Square) (n : Nat)
    (away : ∀ m, m < n → ((run m (start S)).pos ∈ S ↔ (run m (start S)).pos ∈ P)) :
    (run n (start S)).pos = (run n (start P)).pos ∧ (run n (start S)).dir = (run n (start P)).dir ∧
      ∀ z, (z ∈ S ↔ z ∈ P) → (run n (start S)).black z = (run n (start P)).black z := by
  have := agree (start S) (start P) (fun z => ¬(z ∈ S ↔ z ∈ P)) rfl rfl
    (fun z hz => decide_eq_decide.mpr (Classical.not_not.mp hz)) n
    (fun m hm => Classical.not_not.mpr (away m hm))
  exact ⟨this.1, this.2.1, fun z hz => this.2.2 z (Classical.not_not.mpr hz)⟩

public section

/-- A square of the start that the ant never visits changes nothing. -/
theorem unvisited (S P : List Square) (sub : ∀ z ∈ P, z ∈ S)
    (never : ∀ z ∈ S, z ∉ P → ∀ n, (run n (start S)).pos ≠ z) (n : Nat) :
    (run n (start S)).pos = (run n (start P)).pos ∧ (run n (start S)).dir = (run n (start P)).dir ∧
      reads (start S) n = reads (start P) n := by
  have all : ∀ m, ((run m (start S)).pos ∈ S ↔ (run m (start S)).pos ∈ P) := by
    intro m
    refine ⟨fun h => ?_, sub _⟩
    apply Classical.byContradiction
    exact fun out => never _ h out m rfl
  have h := same_walk S P n fun m _ => all m
  refine ⟨h.1, h.2.1, ?_⟩
  unfold reads
  rw [h.2.2 _ (all n), h.1]

/-- **The tree of starts.** Let the ant visit every square of the start `p`, for the first time in the
steps `T z`, and let `p` be in the order of these visits. Then every square of `p` is new for the
squares before it: it is none of them, and the walk from them visits it for the first time after them,
in the same step as the walk from `p`. -/
theorem tree (p : List Square) (T : Square → Nat) (first : ∀ z ∈ p, First (start p) z (T z))
    (order : p.Pairwise fun y z => T y < T z) (j : Nat) (h : j < p.length) :
    p[j] ∉ p.take j ∧ First (start (p.take j)) p[j] (T p[j]) ∧
      ∀ z ∈ p.take j, First (start (p.take j)) z (T z) ∧ T z < T p[j] := by
  have split : p.take j ++ (p[j] :: p.drop (j + 1)) = p := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have parts := order
  rw [← split, List.pairwise_append] at parts
  obtain ⟨_, back, cross⟩ := parts
  have before : ∀ z ∈ p.take j, T z < T p[j] := fun z hz => cross z hz _ (List.mem_cons_self ..)
  have later : ∀ z ∈ p, z ∉ p.take j → T p[j] ≤ T z := by
    intro z hz out
    rw [← split, List.mem_append] at hz
    rcases List.mem_cons.mp (hz.resolve_left out) with e | e
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp back).1 z e)
  have walk : ∀ n, n ≤ T p[j] → (run n (start p)).pos = (run n (start (p.take j))).pos := by
    intro n hn
    refine (same_walk p (p.take j) n ?_).1
    intro m hm
    refine ⟨fun h => ?_, List.mem_of_mem_take⟩
    apply Classical.byContradiction
    intro out
    have := later _ h out
    exact (first _ h).2 m (by omega) rfl
  have moved : ∀ z ∈ p, T z ≤ T p[j] → First (start (p.take j)) z (T z) := by
    intro z hz le
    refine ⟨by rw [← walk _ le]; exact (first z hz).1, fun m hm => ?_⟩
    rw [← walk m (by omega)]
    exact (first z hz).2 m hm
  refine ⟨fun h => Nat.lt_irrefl _ (before _ h), moved _ (List.getElem_mem h) (Nat.le_refl _), ?_⟩
  exact fun z hz => ⟨moved z (List.mem_of_mem_take hz) (Nat.le_of_lt (before z hz)), before z hz⟩

end

/-- Finitely many squares can be put in the order of a number that tells them apart. -/
theorem sorted (t : Square → Nat) (V : List Square) (inj : ∀ y ∈ V, ∀ z ∈ V, t y = t z → y = z) :
    ∃ p : List Square, p.Pairwise (fun y z => t y < t z) ∧ (∀ z, z ∈ p ↔ z ∈ V) ∧ p.length ≤ V.length := by
  induction V with
  | nil => exact ⟨[], List.Pairwise.nil, fun _ => Iff.rfl, Nat.le_refl _⟩
  | cons v V ih =>
    obtain ⟨p, pair, mem, len⟩ := ih fun y hy z hz =>
      inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
    by_cases old : v ∈ V
    · refine ⟨p, pair, fun z => ?_, Nat.le_trans len (Nat.le_succ _)⟩
      rw [mem, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ old) id⟩
    · have differ : ∀ z ∈ V, t z ≠ t v := fun z hz e =>
        old (inj z (List.mem_cons_of_mem _ hz) v (List.mem_cons_self ..) e ▸ hz)
      refine ⟨p.filter (fun z => decide (t z < t v)) ++ v :: p.filter (fun z => decide (t v < t z)),
        ?_, ?_, ?_⟩
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨pair.filter _, ⟨fun z hz => ?_, pair.filter _⟩, fun y hy z hz => ?_⟩
        · exact of_decide_eq_true (List.mem_filter.mp hz).2
        · have hy := of_decide_eq_true (List.mem_filter.mp hy).2
          rcases List.mem_cons.mp hz with e | hz
          · rw [e]; exact hy
          · have := of_decide_eq_true (List.mem_filter.mp hz).2
            omega
      · intro z
        simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq, mem]
        constructor
        · rintro (h | h | h)
          · exact Or.inr h.1
          · exact Or.inl h
          · exact Or.inr h.1
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · rcases Nat.lt_or_gt_of_ne (differ z h) with l | l
            · exact Or.inl ⟨h, l⟩
            · exact Or.inr (Or.inr ⟨h, l⟩)
      · have : ∀ q : List Square, (q.filter fun z => decide (t z < t v)).length +
            (q.filter fun z => decide (t v < t z)).length ≤ q.length := by
          intro q
          induction q with
          | nil => exact Nat.le_refl _
          | cons z q ih =>
            simp only [List.filter_cons, List.length_cons]
            by_cases l : t z < t v
            · have g : ¬t v < t z := by omega
              simp only [l, g, decide_true, decide_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
              omega
            · simp only [l, decide_false, Bool.false_eq_true, ite_false]
              split
              · rw [List.length_cons]; omega
              · omega
        have := this p
        simp only [List.length_append, List.length_cons]
        omega

public section

/-- For every start there are squares of it, named in the order of the first visits, that give the
same walk; the other squares are never visited. -/
theorem visits (S : List Square) : ∃ (p : List Square) (T : Square → Nat),
    (∀ z ∈ p, z ∈ S) ∧ (∀ z ∈ S, z ∉ p → ∀ n, (run n (start S)).pos ≠ z) ∧ p.length ≤ S.length ∧
      (∀ z ∈ p, First (start p) z (T z)) ∧ p.Pairwise (fun y z => T y < T z) ∧
        ∀ n, (run n (start S)).pos = (run n (start p)).pos ∧
          (run n (start S)).dir = (run n (start p)).dir ∧ reads (start S) n = reads (start p) n := by
  classical
  have time : ∀ z, ∃ t, (∃ n, (run n (start S)).pos = z) → First (start S) z t := by
    intro z
    by_cases h : ∃ n, (run n (start S)).pos = z
    · obtain ⟨n, e⟩ := h
      obtain ⟨m, hm⟩ := first_exists e
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun g => absurd g h⟩
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice time
  let V := S.filter fun z => decide (∃ n, (run n (start S)).pos = z)
  have inV : ∀ z, z ∈ V ↔ z ∈ S ∧ ∃ n, (run n (start S)).pos = z := by
    intro z
    rw [List.mem_filter, decide_eq_true_eq]
  obtain ⟨p, pair, mem, len⟩ := sorted T V (by
    intro y hy z hz e
    rw [← (hT y ((inV y).mp hy).2).1, ← (hT z ((inV z).mp hz).2).1, e])
  have sub : ∀ z ∈ p, z ∈ S := fun z hz => ((inV z).mp ((mem z).mp hz)).1
  have never : ∀ z ∈ S, z ∉ p → ∀ n, (run n (start S)).pos ≠ z :=
    fun z hz out n e => out ((mem z).mpr ((inV z).mpr ⟨hz, n, e⟩))
  have same := unvisited S p sub never
  refine ⟨p, T, sub, never, Nat.le_trans len (List.length_filter_le _ _), ?_, pair, same⟩
  intro z hz
  have f := hT z ((inV z).mp ((mem z).mp hz)).2
  exact ⟨by rw [← (same _).1]; exact f.1, fun m hm => by rw [← (same m).1]; exact f.2 m hm⟩

/-- Going down the tree one finds, for every start, a start with at most as many squares and the same
walk. So a statement about all walks from at most `K` squares has to be shown for the starts of the
tree only. -/
theorem tree_all (S : List Square) : ∃ p, InTree p ∧ (∀ z ∈ p, z ∈ S) ∧ p.length ≤ S.length ∧
    ∀ n, reads (start S) n = reads (start p) n := by
  obtain ⟨p, T, sub, _, len, first, order, same⟩ := visits S
  refine ⟨p, ?_, sub, len, fun n => (same n).2.2⟩
  have down : ∀ j, j ≤ p.length → InTree (p.take j) := by
    intro j
    induction j with
    | zero => exact fun _ => by rw [List.take_zero]; exact InTree.root
    | succ j ih =>
      intro hj
      have h := tree p T first order j hj
      rw [List.take_succ_eq_append_getElem hj]
      refine (ih (by omega)).child ⟨h.1, _, h.2.1, fun z hz => ?_⟩
      exact ⟨T z, (h.2.2 z hz).2, (h.2.2 z hz).1⟩
  have := down p.length (Nat.le_refl _)
  rwa [List.take_length] at this

/-- If the ant ends on the highway from all starts of the tree with at most `K` squares, then it does so
from all starts with at most `K` squares. -/
theorem tree_highway (K : Nat) (known : ∀ p, InTree p → p.length ≤ K → Highway (start p)) (S : List Square)
    (small : S.length ≤ K) : Highway (start S) := by
  obtain ⟨p, tree, _, len, same⟩ := tree_all S
  obtain ⟨T, h⟩ := known p tree (Nat.le_trans len small)
  exact ⟨T, fun i => by rw [same]; exact h i⟩

end

end AntSurgery
