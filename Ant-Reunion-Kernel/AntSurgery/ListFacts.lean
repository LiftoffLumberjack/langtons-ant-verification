module

public import AntSurgery.Facts
import all AntSurgery.Facts
import all AntSurgery.Nodes
import all AntSurgery.Windows
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh

/-!
# Finitely many steps give the conditions of a node with lists

`Ready` (in `Nodes.lean`) speaks of whole crossing lists. Here are facts about finitely many steps of one walk, the one from `S`, and the
proof that they are enough. They are for a node whose gaps have equal lists or clean zones, in any number and on both axes, and none
without contact. As in `Facts.lean` there is no infinite quantifier: the walk is over in the sense of `Finish.Valid`, and after a waiting
time its last highway does not cross the lines that matter any more.
-/

namespace AntSurgery

open Walk Sides Trail

public section

/-- The four lines of a gap that matter: the ends of its part and the two lines of its strip. -/
@[expose] def Gap.lines (g : Gap) : List Int := [g.low, g.line, g.line + 4 * g.width, g.high]

/-- **The facts for a gap with equal lists.** No square of `S` lies on the part, the last highway does not cross the four lines any more,
and before the last step the two lines of the strip have the same crossings, in the same order. -/
structure ListFacts (S : List Square) (h : Halt) (g : Gap) : Prop where
  signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)
  below : 0 < g.low
  inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high
  free : ∀ y ∈ S, ¬g.On y
  clear : ∀ l ∈ g.lines, h.finish.Clear S h.wait g.s g.t l
  same : crossingsAlong (start S) g.s g.t g.line h.last = crossingsAlong (start S) g.s g.t (g.line + 4 * g.width) h.last

/-- Before the last step the crossings of the two lines have the same numbers of visits to the part. -/
@[expose] def VisitFacts (S : List Square) (h : Halt) (g : Gap) : Prop :=
  numbersAlong (start S) g.s g.t g.line (fun n => visitsBy (start S) g.s g.t g.low g.high (n + 1)) h.last =
    numbersAlong (start S) g.s g.t (g.line + 4 * g.width) (fun n => visitsBy (start S) g.s g.t g.low g.high (n + 1)) h.last

/-- The same with the numbers of the complete passages. -/
@[expose] def PassageFacts (S : List Square) (h : Halt) (g : Gap) : Prop :=
  numbersAlong (start S) g.s g.t g.line (passages (start S) g.s g.t g.low g.high) h.last =
    numbersAlong (start S) g.s g.t (g.line + 4 * g.width) (passages (start S) g.s g.t g.low g.high) h.last

/-- A clean zone in which the strip has the distance 9 from one end, and all visits to the zone have the turns of the highway. -/
structure WideFacts (S : List Square) (h : Halt) (g : Gap) : Prop where
  clean : CleanFacts S h g
  turns : ∀ n, n < h.last → g.On (run n (start S)).pos → ∃ d : Fin 4, ∃ p : Nat, p < 104 ∧
    (drift d = (2 * g.s, 2 * g.t) ∨ drift d = (-(2 * g.s), -(2 * g.t))) ∧
      ∀ e, e < 209 → (run (n - 104 + e + 1) (start S)).dir = (trail d (p + e + 1)).2
  inside : g.low < g.line ∧ g.line + 4 * g.width < g.high
  margin : g.low + 9 ≤ g.line ∨ g.line + 4 * g.width + 9 ≤ g.high

/-- What is asked of a gap `g` if a gap `k` along the other axis is changed later: the steps outside of the part of `g` keep their order,
for one of three reasons, and no step on the part of `g` crosses one of the four lines of `k`. -/
structure AcrossFacts (S : List Square) (h : Halt) (g k : Gap) : Prop where
  steady : VisitFacts S h g ∨ PassageFacts S h g ∨ WideFacts S h g
  clear : ∀ l ∈ k.lines, ∀ n, n < h.last → CrossesAlong (start S) k.s k.t l n → ¬g.On (run n (start S)).pos

/-- **The facts of a node** whose gaps have equal lists or clean zones, in the order in which they are changed. -/
structure NodeFacts (S : List Square) (h : Halt) (gs : List Gap) : Prop where
  ends : h.finish.Valid S
  gaps : ∀ g ∈ gs, ListFacts S h g ∨ CleanFacts S h g
  order : gs.Pairwise fun g k => g.Apart k ∧ (k.s * k.t = -(g.s * g.t) → AcrossFacts S h g k)

/-- The further facts for the new squares: the walk of `S` enters its last square of `S` at step `N`, and then the two lines of every strip
have been crossed equally often. -/
structure LastFacts (S : List Square) (N : Nat) (gs : List Gap) : Prop where
  all : Complete S N
  even : ∀ g ∈ gs, EvenAt (start S) g.s g.t g.line g.width N

/-! ## The facts can be decided -/

instance (S : List Square) (h : Halt) (g : Gap) : Decidable (ListFacts S h g) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ (∀ y ∈ S, ¬g.On y) ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (S : List Square) (h : Halt) (g : Gap) : Decidable (VisitFacts S h g) := by
  unfold VisitFacts
  infer_instance

instance (S : List Square) (h : Halt) (g : Gap) : Decidable (PassageFacts S h g) := by
  unfold PassageFacts
  infer_instance

instance (S : List Square) (h : Halt) (g : Gap) : Decidable (WideFacts S h g) :=
  decidable_of_iff (CleanFacts S h g ∧ (∀ n, n < h.last → g.On (run n (start S)).pos → _) ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance (S : List Square) (h : Halt) (g k : Gap) : Decidable (AcrossFacts S h g k) :=
  decidable_of_iff ((VisitFacts S h g ∨ PassageFacts S h g ∨ WideFacts S h g) ∧
      ∀ l ∈ k.lines, ∀ n, n < h.last → CrossesAlong (start S) k.s k.t l n → ¬g.On (run n (start S)).pos)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

instance (S : List Square) (h : Halt) (gs : List Gap) : Decidable (NodeFacts S h gs) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (S : List Square) (N : Nat) (gs : List Gap) : Decidable (LastFacts S N gs) :=
  decidable_of_iff (Complete S N ∧ ∀ g ∈ gs, (crossingsAlong (start S) g.s g.t g.line N).length =
    (crossingsAlong (start S) g.s g.t (g.line + 4 * g.width) N).length) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-! ## From the facts to the whole walk -/

/-- After the last step the line is not crossed. -/
theorem quiet_after {S : List Square} {h : Halt} (valid : h.finish.Valid S) {s t l : Int} (clear : h.finish.Clear S h.wait s t l)
    (n : Nat) (hn : h.last ≤ n) : ¬CrossesAlong (start S) s t l n := by
  have side := h.finish.side S valid clear
  have a := side n hn
  have b := side (n + 1) (Nat.le_succ_of_le hn)
  unfold CrossesAlong
  rw [a, b]
  exact fun no => no Iff.rfl

theorem list_after {S : List Square} {h : Halt} (valid : h.finish.Valid S) {s t l : Int} (clear : h.finish.Clear S h.wait s t l)
    (n : Nat) (hn : h.last ≤ n) : crossingsAlong (start S) s t l n = crossingsAlong (start S) s t l h.last :=
  h.finish.complete S valid clear n hn

theorem ListFacts.lists {S : List Square} {h : Halt} {g : Gap} (facts : ListFacts S h g) (valid : h.finish.Valid S) : g.Lists S := by
  have line := facts.clear g.line (by simp [Gap.lines])
  have top := facts.clear (g.line + 4 * g.width) (by simp [Gap.lines])
  exact ⟨facts.signs, facts.below, facts.inside, facts.free, h.last, fun n hn =>
    ⟨list_after valid line n hn, list_after valid top n hn, facts.same⟩⟩

/-- The four lines of a gap are not crossed after the last step. -/
theorem lines_after {S : List Square} {h : Halt} {g : Gap} (valid : h.finish.Valid S) (facts : ListFacts S h g ∨ CleanFacts S h g)
    (l : Int) (hl : l ∈ g.lines) (n : Nat) (hn : h.last ≤ n) : ¬CrossesAlong (start S) g.s g.t l n := by
  rcases facts with facts | facts
  · exact quiet_after valid (facts.clear l hl) n hn
  · have inside := facts.inside
    have range : g.low ≤ l ∧ l ≤ g.high := by
      simp only [Gap.lines, List.mem_cons, List.not_mem_nil, or_false] at hl
      omega
    intro cross
    unfold CrossesAlong at cross
    rcases facts.zone.away valid with far | far
    · have := far n hn
      have := far (n + 1) (by omega)
      omega
    · have := far n hn
      have := far (n + 1) (by omega)
      omega

theorem WideFacts.steady {S : List Square} {h : Halt} {g : Gap} (facts : WideFacts S h g) (valid : h.finish.Valid S) : g.Steady S := by
  refine g.steady_of_clean S facts.clean.signs (fun c hc hc' n on => ?_) facts.inside facts.margin
  have late := (facts.clean.zone.repeats valid c hc (by omega) n on).1
  by_cases early : n < h.last
  · obtain ⟨d, p, _, sign, turns⟩ := facts.turns n early ⟨by omega, by omega⟩
    exact ⟨late, d, p, sign, turns⟩
  · rcases facts.clean.zone.away valid with far | far
    · have := far n (by omega)
      omega
    · have := far n (by omega)
      omega

theorem AcrossFacts.keeps {S : List Square} {h : Halt} {g k : Gap} (facts : AcrossFacts S h g k) (valid : h.finish.Valid S)
    (own : ListFacts S h g ∨ CleanFacts S h g) (other : ListFacts S h k ∨ CleanFacts S h k) : g.Steady S ∧ Gap.Clear S g k := by
  have shape : ((g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)) ∧ 0 < g.low ∧ g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high := by
    rcases own with own | own
    · exact ⟨own.signs, own.below, own.inside⟩
    · exact ⟨own.signs, own.below, own.inside⟩
  constructor
  · -- The numbers do not change after the last step.
    have numbers : ∀ number : Nat → Nat, numbersAlong (start S) g.s g.t g.line number h.last =
        numbersAlong (start S) g.s g.t (g.line + 4 * g.width) number h.last →
          SameNumbers (start S) g.s g.t g.line (g.line + 4 * g.width) number := by
      intro number same
      have still : ∀ l ∈ g.lines, ∀ n, h.last ≤ n →
          numbersAlong (start S) g.s g.t l number n = numbersAlong (start S) g.s g.t l number h.last := by
        intro l hl n hn
        obtain ⟨d, rfl⟩ := Nat.le.dest hn
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [← ih (Nat.le_add_right _ _)]
          have quiet := lines_after valid own l hl (h.last + d) (Nat.le_add_right _ _)
          unfold numbersAlong
          rw [show h.last + (d + 1) = h.last + d + 1 from rfl, List.range_succ, List.filter_append]
          simp [quiet]
      refine ⟨h.last, fun n hn => ?_⟩
      rw [still g.line (by simp [Gap.lines]) n hn, still (g.line + 4 * g.width) (by simp [Gap.lines]) n hn]
      exact same
    rcases facts.steady with same | same | wide
    · exact g.steady_of_numbers S shape.1 shape.2.2 (numbers _ same)
    · exact g.steady_of_passages S shape.2.1 shape.2.2 (numbers _ same)
    · exact wide.steady valid
  · intro l four n cross
    have hl : l ∈ k.lines := by
      simp only [Gap.lines, List.mem_cons, List.not_mem_nil, or_false]
      exact four
    by_cases early : n < h.last
    · exact facts.clear l hl n early cross
    · exact absurd cross (lines_after valid other l hl n (by omega))

public section

/-- **Finitely many steps give the conditions of the node.** -/
theorem NodeFacts.ready {S : List Square} {h : Halt} {gs : List Gap} (facts : NodeFacts S h gs) : Ready S gs := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases facts.gaps g hg with list | clean
    · exact list.lists facts.ends
    · exact (clean.clean facts.ends).lists
  · refine facts.order.imp_of_mem fun {g k} hg hk pair => ⟨pair.1, fun other => ?_⟩
    exact (pair.2 other).keeps facts.ends (facts.gaps g hg) (facts.gaps k hk)

/-- **The end of the walk from finitely many steps**, for every start that arises from `S` by changes of the strips of these gaps. -/
theorem NodeFacts.highway {S : List Square} {h : Halt} {gs : List Gap} (facts : NodeFacts S h gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Highway (start (varied S L)) :=
  (highway_of_ready S gs facts.ready L which).mpr (h.finish.highway S facts.ends)

/-- **The new squares from finitely many steps.** -/
theorem NodeFacts.decides {S : List Square} {h : Halt} {gs : List Gap} {N : Nat} (facts : NodeFacts S h gs) (more : LastFacts S N gs)
    (L : List (Band × Nat)) (which : L.map Prod.fst = gs.map Gap.toBand) : Decides S L :=
  decides_of_ready S gs facts.ready (fun M all g hg => by rw [complete_one all more.all]; exact more.even g hg) L which

/-- **The next squares from finitely many steps.** A new square of a changed start gives the start `S` with a new square `z` of `S`,
changed by a list in which the strips that contain `z` are split. -/
theorem NodeFacts.children {S : List Square} {h : Halt} {gs : List Gap} {N : Nat} (facts : NodeFacts S h gs) (more : LastFacts S N gs)
    (L : List (Band × Nat)) (which : L.map Prod.fst = gs.map Gap.toBand) (z' : Square) (new : New (varied S L) z') :
    ∃ z L', New S z ∧ SplitAt z L L' ∧ varied S L ++ [z'] = varied (S ++ [z]) L' := by
  refine AntSurgery.children S L (facts.decides more L which) (fun c hc => ?_) z' new
  have : c.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hc
  obtain ⟨g, hg, e⟩ := List.mem_map.mp this
  rw [← e]
  exact (facts.ready.lists g hg).empty

end

end AntSurgery
