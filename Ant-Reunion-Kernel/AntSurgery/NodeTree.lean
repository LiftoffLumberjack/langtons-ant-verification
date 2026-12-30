module

public import AntSurgery.Facts
public import AntSurgery.ListFacts
public import AntSurgery.Reduction
import all AntSurgery.Reduction
import AntSurgery.Walk

/-!
# The tree of nodes

`Facts` and `NodeFacts` speak of one start `S` and of one strip for every gap. A node of the article is more: each of its gaps may lose
several numbers of periods and may win any number, so for one gap there are strips of different widths in the same zone.

* Part 1: the starts of a node are the starts `varied S L` for the lists `L` that belong to the allowed changes (`Node.at_strips`). So
  the facts for finitely many lists give the end of the walk and the next squares for the whole family (`Node.Settled.highway`,
  `Node.Settled.next`). Whether a node is settled can be decided.
* Part 2: a finite list of nodes in which every next start lies in a node again proves the theorem for all starts with at most `K`
  squares (`tree_highway_of`). This is the reduction of the article.

What has to be delivered for `K` squares stands in the structure `Tree`. Three of its fields, `parts`, `near` and `far`, say that
families of starts lie in other families. They speak of infinitely many starts and are hypotheses here. The lemma `box` reduces
such inclusions to finitely many points, but this step is not made in this file.

Each gap has one zone for all its changes, and it is changed without contact either always or never. A node in which a gap without contact stands next to a gap with equal lists is not
settled by any of the three kinds below. It has to be split.

A change is counted as a gain here: `d` periods more, or `-d` periods fewer. In the article `q = -d` is the loss.

The new squares on the last highway (`Finish.children`) are by the Codex agent.
-/

set_option autoImplicit false

namespace AntSurgery

open Trail

public section

/-! ## Gaps with several lengths -/

/-- A gap of a node: the zone `low, …, high - 1` along the axis with the signs `s, t`. It may lose up to `loss` periods and win any number,
both in steps of `unit` periods. `line k` is the lower line of the strip that is `k` periods wide. -/
structure Span where
  s : Int
  t : Int
  low : Int
  high : Int
  unit : Nat
  loss : Nat
  line : Nat → Int

namespace Span
variable (g : Span)

/-- The changes that the gap allows, in periods: negative numbers are losses. -/
@[expose] def Allows (d : Int) : Prop := (g.unit : Int) ∣ d ∧ -(g.loss : Int) ≤ d

/-- The kinds of changes: every loss is a kind of its own, and 0 stands for all gains. There are finitely many. -/
@[expose] def Kind (d : Int) : Prop := g.Allows d ∧ d ≤ 0

/-- The strip for a change: a loss takes out a strip of its own size, a gain repeats a strip of `unit` periods. -/
@[expose] def width (d : Int) : Nat := if d < 0 then (-d).toNat else g.unit

@[expose] def copies (d : Int) : Nat := if d < 0 then 0 else (d / g.unit).toNat + 1

@[expose] def gap (d : Int) : Gap :=
  { s := g.s, t := g.t, line := g.line (g.width d), width := g.width d, low := g.low, high := g.high }

/-- The gap contains no square of `S`, and all its strips lie in the zone. -/
structure Sound (S : List Square) : Prop where
  step : 0 < g.unit
  free : ∀ y ∈ S, ¬(g.low ≤ along g.s g.t y ∧ along g.s g.t y < g.high)
  inside : ∀ d, g.Kind d → g.low ≤ (g.gap d).line ∧ (g.gap d).line + 4 * (g.gap d).width ≤ g.high

end Span

/-- A gap that is changed without contact, see `FreeGap`. -/
structure FreeSpan extends Span where
  up : Bool
  before : Nat

@[expose] def FreeSpan.gap (c : FreeSpan) (d : Int) : FreeGap :=
  { c.toSpan.gap d with copies := c.copies d, up := c.up, before := c.before }

/-- The place of a square after the changes of some gaps: what lies beyond a gap moves by its change. -/
@[expose] def stretch : List (Span × Int) → Square → Square
  | [], y => y
  | (g, d) :: L, y => plus (stretch L y) (periods g.s g.t (if g.high ≤ along g.s g.t y then d else 0))

/-! ## Nodes -/

/-- A node: a start, its gaps without contact, its other gaps, and common limits. A common limit names some gaps by their numbers in
`free ++ rest` and says how many periods they may lose together. -/
structure Node where
  squares : List Square
  free : List FreeSpan
  rest : List Span
  limits : List (List Nat × Nat)

namespace Node
variable (N : Node)

/-- The changes `a` of the gaps without contact and `b` of the other gaps are allowed. -/
structure Allowed (a b : List Int) : Prop where
  sizes : a.length = N.free.length ∧ b.length = N.rest.length
  free : ∀ p ∈ N.free.zip a, p.1.Allows p.2
  rest : ∀ p ∈ N.rest.zip b, p.1.Allows p.2
  limits : ∀ l ∈ N.limits, -(l.2 : Int) ≤ (l.1.map fun i => (a ++ b).getD i 0).sum

/-- The kinds of changes. The common limits are not used here: a longer gap can make room for a loss. -/
structure Kinds (a b : List Int) : Prop where
  sizes : a.length = N.free.length ∧ b.length = N.rest.length
  free : ∀ p ∈ N.free.zip a, p.1.Kind p.2
  rest : ∀ p ∈ N.rest.zip b, p.1.Kind p.2

/-- The start of the node with these changes. -/
@[expose] def at_ (a b : List Int) : List Square :=
  N.squares.map (stretch ((N.free.map FreeSpan.toSpan ++ N.rest).zip (a ++ b)))

/-- The family of the node. The order of the squares does not matter. -/
@[expose] def Has (P : List Square) : Prop := ∃ a b, N.Allowed a b ∧ P.Perm (N.at_ a b)

@[expose] def frees (a : List Int) : List FreeGap := List.zipWith FreeSpan.gap N.free a
@[expose] def others (b : List Int) : List Gap := List.zipWith Span.gap N.rest b

/-- The strips of the changes, with the numbers of their copies. -/
@[expose] def cuts (a b : List Int) : List (Band × Nat) :=
  strips (N.frees a) ++ List.zipWith (fun g d => ((g.gap d).toBand, g.copies d)) N.rest b

structure Sound : Prop where
  free : ∀ g ∈ N.free, g.Sound N.squares
  rest : ∀ g ∈ N.rest, g.Sound N.squares

end Node

/-! ## Why a node is settled -/

/-- What is told about a node: its walk, if it has no gaps; the walks for the reasons (N) and (Z); the walk for the reasons (L) and
(Z); or that the node is split. The number `last` is the step on which the walk enters its last square. -/
inductive How where
  | walk (h : Halt)
  | reasons (halts : Nat → Halt) (seen : Nat → Nat) (last : Nat)
  | lists (h : Halt) (last : Nat)
  | split

/-- The end of the walk from the start of the node. -/
@[expose] def How.halt (N : Node) : How → Halt
  | .walk h => h
  | .reasons halts _ _ => halts N.squares.length
  | .lists h _ => h
  | .split => ⟨⟨0, 0, 0⟩, 0⟩

/-- **The node is settled**: finitely many facts, for every kind of change. -/
@[expose] def Node.Settled (N : Node) : How → Prop
  | .walk h => N.free = [] ∧ N.rest = [] ∧ h.finish.Valid N.squares
  | .reasons halts seen _ => N.Sound ∧ ∀ a b, N.Kinds a b → Facts N.squares halts seen (N.frees a) (N.others b)
  | .lists h _ => N.Sound ∧ N.free = [] ∧ ∀ b, N.Kinds [] b → NodeFacts N.squares h (N.others b)
  | .split => False

/-- The further facts for a node with fewer than `K` squares. -/
@[expose] def Node.Margins (N : Node) : How → Prop
  | .walk _ => True
  | .reasons halts _ last => ∀ a b, N.Kinds a b → MarginFacts N.squares (halts N.squares.length) last (N.others b)
  | .lists _ last => ∀ b, N.Kinds [] b → LastFacts N.squares last (N.others b)
  | .split => False

end

/-! ## Changes and strips -/

namespace Span
variable {g : Span}

theorem gap_gain {d : Int} (h : 0 ≤ d) : g.gap d = g.gap 0 := by
  have w : g.width d = g.width 0 := by
    unfold width
    rw [ite_eq_right_iff.mpr (fun no => absurd no (by omega)), ite_eq_right_iff.mpr (fun no => absurd no (by omega))]
  unfold gap
  rw [w]

theorem kind_zero : g.Kind 0 := ⟨⟨⟨0, by simp⟩, by omega⟩, Int.le_refl 0⟩

/-- The change `d` is made by `copies d` copies of a strip with `width d` periods. -/
theorem change {d : Int} (ok : g.Allows d) : ((g.copies d : Int) - 1) * (g.width d : Int) = d := by
  unfold copies width
  by_cases h : d < 0
  · simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    obtain ⟨⟨q, rfl⟩, _⟩ := ok
    by_cases zero : (g.unit : Int) = 0
    · simp [zero]
    · have pos : 0 < (g.unit : Int) := by omega
      rw [Int.mul_ediv_cancel_left _ zero]
      have : 0 ≤ q := Int.not_lt.mp fun neg => h (Int.mul_neg_of_pos_of_neg pos neg)
      rw [show ((q.toNat + 1 : Nat) : Int) - 1 = q by omega, Int.mul_comm]

/-- Every strip of an allowed change lies in the zone. -/
theorem Sound.within {S : List Square} (sound : g.Sound S) {d : Int} (ok : g.Allows d) :
    g.low ≤ (g.gap d).line ∧ (g.gap d).line + 4 * (g.gap d).width ≤ g.high := by
  by_cases h : d < 0
  · exact sound.inside d ⟨ok, by omega⟩
  · rw [gap_gain (by omega)]
    exact sound.inside 0 kind_zero

/-- The kind of a change: gains count as 0. -/
def kindOf (d : Int) : Int := if d < 0 then d else 0

theorem kindOf_kind {d : Int} (ok : g.Allows d) : g.Kind (kindOf d) := by
  unfold kindOf
  by_cases h : d < 0
  · simp only [h, ite_true]
    exact ⟨ok, by omega⟩
  · simp only [h, ite_false]
    exact kind_zero

theorem gap_kind (d : Int) : g.gap (kindOf d) = g.gap d := by
  unfold kindOf
  by_cases h : d < 0
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    exact (gap_gain (by omega)).symm

end Span

/-- The strip for a gap with its change. -/
def cutOf (p : Span × Int) : Band × Nat := ((p.1.gap p.2).toBand, p.1.copies p.2)

/-- Outside of the gaps the changes move a square as their strips do. -/
theorem stretch_place (S : List Square) (y : Square) (hy : y ∈ S) (L : List (Span × Int))
    (ok : ∀ p ∈ L, p.1.Sound S ∧ p.1.Allows p.2) : stretch L y = place (L.map cutOf) y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨g, d⟩ := p
    obtain ⟨sound, allows⟩ := ok (g, d) List.mem_cons_self
    have within : g.low ≤ (g.gap d).line ∧ (g.gap d).line + 4 * (g.gap d).width ≤ g.high := sound.within allows
    have out : ¬(g.low ≤ along g.s g.t y ∧ along g.s g.t y < g.high) := sound.free y hy
    show plus (stretch L y) (periods g.s g.t _) = plus (place (L.map cutOf) y) (periods g.s g.t _)
    rw [ih fun p hp => ok p (List.mem_cons_of_mem _ hp)]
    congr 2
    show (if g.high ≤ along g.s g.t y then d else 0) =
      if (g.gap d).line ≤ along g.s g.t y then ((g.copies d : Int) - 1) * (g.width d : Int) else 0
    rw [Span.change allows]
    by_cases h : g.high ≤ along g.s g.t y
    · rw [Walk.case_yes h, Walk.case_yes (by omega)]
    · rw [Walk.case_no h, Walk.case_no (by omega)]

theorem Node.cuts_eq (N : Node) (a b : List Int) (size : a.length = N.free.length) :
    N.cuts a b = ((N.free.map FreeSpan.toSpan ++ N.rest).zip (a ++ b)).map cutOf := by
  unfold Node.cuts Node.frees strips
  rw [List.zip_append (by rw [List.length_map, size]), List.map_append, List.map_zipWith]
  congr 1
  · rw [List.zip_map_left, List.map_map, List.zip, List.map_zipWith]
    rfl
  · rw [List.zip, List.map_zipWith]
    rfl

/-! ## Any number of copies -/

/-- One copy instead of several, so that all gains are one kind. -/
def FreeGap.norm (c : FreeGap) : FreeGap := { c with copies := if c.copies = 0 then 0 else 1 }

theorem oldLine_norm (w : Int) (k m : Nat) (up : Bool) : oldLine w k (if m = 0 then 0 else 1) up = oldLine w k m up := by
  unfold oldLine
  by_cases h : m = 0 <;> simp [h]

/-- The facts for a gap without contact depend only on whether the strip is taken out or repeated. -/
theorem FreeFacts.of_norm {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {c : FreeGap}
    (facts : FreeFacts S halts seen c.norm) : FreeFacts S halts seen c := by
  refine ⟨facts.signs, facts.below, facts.inside, facts.wide, facts.free, facts.zone, facts.square, fun l hl hl' => ?_⟩
  have := facts.stays l hl hl'
  rw [show oldLine c.norm.line c.norm.width c.norm.copies c.norm.up = oldLine c.line c.width c.copies c.up from
    oldLine_norm c.line c.width c.copies c.up] at this
  exact this

theorem Facts.of_norm {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {cs : List FreeGap} {gs : List Gap}
    (facts : Facts S halts seen (cs.map FreeGap.norm) gs) : Facts S halts seen cs gs := by
  refine ⟨fun l hl which => facts.ends l hl (which.imp_right ?_), fun c hc => ?_, ?_, fun c hc g hg => ?_, facts.zones, facts.apart⟩
  · rintro ⟨c, hc, le⟩
    exact ⟨c.norm, List.mem_map_of_mem hc, le⟩
  · exact (facts.free c.norm (List.mem_map_of_mem hc)).of_norm
  · exact (List.pairwise_map.mp facts.order).imp fun h => h
  · exact facts.beside c.norm (List.mem_map_of_mem hc) g hg

namespace Node
variable {N : Node} {a b : List Int}

theorem frees_kind (N : Node) (a : List Int) : N.frees (a.map Span.kindOf) = (N.frees a).map FreeGap.norm := by
  unfold frees
  rw [List.zipWith_map_right, List.map_zipWith]
  congr 1
  funext c d
  have copies : c.copies (Span.kindOf d) = if c.copies d = 0 then 0 else 1 := by
    unfold Span.kindOf Span.copies
    by_cases h : d < 0 <;> simp [h]
  show ({ c.toSpan.gap (Span.kindOf d) with copies := c.copies (Span.kindOf d), up := c.up, before := c.before } : FreeGap) = _
  rw [Span.gap_kind, copies]
  rfl

theorem others_kind (N : Node) (b : List Int) : N.others (b.map Span.kindOf) = N.others b := by
  unfold others
  rw [List.zipWith_map_right]
  congr 1
  funext g d
  exact Span.gap_kind d

theorem Allowed.kinds (ok : N.Allowed a b) : N.Kinds (a.map Span.kindOf) (b.map Span.kindOf) := by
  refine ⟨by simpa using ok.sizes, fun p hp => ?_, fun p hp => ?_⟩
  · rw [List.zip_map_right] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Span.kindOf_kind (ok.free q hq)
  · rw [List.zip_map_right] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Span.kindOf_kind (ok.rest q hq)

/-- The strips of the other gaps with their copies. -/
def tail (N : Node) (b : List Int) : List (Band × Nat) := List.zipWith (fun g d => ((g.gap d).toBand, g.copies d)) N.rest b

theorem tail_which (N : Node) (b : List Int) : (N.tail b).map Prod.fst = (N.others b).map Gap.toBand := by
  unfold tail others
  rw [List.map_zipWith, List.map_zipWith]

end Node

/-- The order of the squares does not matter. -/
theorem start_perm {P S : List Square} (same : P.Perm S) : start P = start S := by
  unfold start
  congr 1
  funext z
  exact decide_eq_decide.mpr same.mem_iff

theorem new_perm {P S : List Square} (same : P.Perm S) (z : Square) : New P z ↔ New S z := by
  unfold New
  rw [start_perm same]
  simp only [same.mem_iff]

public section

/-! ## Part 1: the starts of a node -/

/-- **The starts of a node are the starts `varied S L`** for the strips of the allowed changes. -/
theorem Node.at_strips (N : Node) (sound : N.Sound) (a b : List Int) (ok : N.Allowed a b) :
    N.at_ a b = varied N.squares (N.cuts a b) := by
  rw [N.cuts_eq a b ok.sizes.1]
  refine List.map_congr_left fun y hy => stretch_place N.squares y hy _ fun p hp => ?_
  rw [List.zip_append (by rw [List.length_map, ok.sizes.1])] at hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [List.zip_map_left] at hp
    obtain ⟨⟨g, d⟩, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨sound.free g (List.of_mem_zip hq).1, ok.free _ hq⟩
  · exact ⟨sound.rest p.1 (List.of_mem_zip hp).1, ok.rest p hp⟩

/-- **The end of the walk** for every start of a settled node. -/
theorem Node.Settled.highway {N : Node} {how : How} (settled : N.Settled how) (P : List Square) (has : N.Has P) :
    Highway (start P) := by
  obtain ⟨a, b, ok, same⟩ := has
  rw [start_perm same]
  cases how with
  | walk h =>
    obtain ⟨none, none', valid⟩ := settled
    have : N.at_ a b = N.squares := by
      unfold at_
      rw [none, none']
      exact List.map_id' N.squares
    rw [this]
    exact h.finish.highway _ valid
  | reasons halts seen last =>
    rw [N.at_strips settled.1 a b ok]
    have facts := settled.2 _ _ ok.kinds
    rw [N.frees_kind, N.others_kind] at facts
    exact facts.of_norm.highway (N.tail b) (N.tail_which b)
  | lists h last =>
    rw [N.at_strips settled.1 a b ok]
    obtain ⟨_, none, facts⟩ := settled
    have empty : a = [] := List.eq_nil_of_length_eq_zero (by rw [ok.sizes.1, none]; rfl)
    have kinds := ok.kinds
    rw [empty] at kinds ⊢
    have facts := facts _ kinds
    rw [N.others_kind] at facts
    have := facts.highway (N.tail b) (N.tail_which b)
    unfold cuts frees
    rw [none]
    exact this
  | split => exact settled.elim

/-- **The next squares** for every start of a settled node. -/
theorem Node.Settled.next {N : Node} {how : How} (settled : N.Settled how) (margins : N.Margins how) (a b : List Int)
    (ok : N.Allowed a b) (z' : Square) (new : New (N.at_ a b) z') :
    ∃ z L', New N.squares z ∧ SplitAt z (N.cuts a b) L' ∧ N.at_ a b ++ [z'] = varied (N.squares ++ [z]) L' := by
  cases how with
  | walk h =>
    obtain ⟨none, none', _⟩ := settled
    have same : N.at_ a b = N.squares := by
      unfold at_
      rw [none, none']
      exact List.map_id' N.squares
    have cuts : N.cuts a b = [] := by
      unfold cuts frees
      rw [none, none']
      rfl
    rw [same] at new ⊢
    rw [cuts]
    exact ⟨z', [], new, .nil, (List.map_id' _).symm⟩
  | reasons halts seen last =>
    rw [N.at_strips settled.1 a b ok] at new ⊢
    have facts := settled.2 _ _ ok.kinds
    have margins := margins _ _ ok.kinds
    rw [N.frees_kind, N.others_kind] at facts
    rw [N.others_kind] at margins
    exact facts.of_norm.children margins (N.tail b) (N.tail_which b) z' new
  | lists h last =>
    rw [N.at_strips settled.1 a b ok] at new ⊢
    obtain ⟨_, none, facts⟩ := settled
    have empty : a = [] := List.eq_nil_of_length_eq_zero (by rw [ok.sizes.1, none]; rfl)
    have kinds := ok.kinds
    rw [empty] at kinds
    have facts := facts _ kinds
    have margins := margins _ kinds
    rw [N.others_kind] at facts margins
    have cuts : N.cuts a b = N.tail b := by
      unfold cuts frees
      rw [none]
      rfl
    rw [cuts] at new ⊢
    exact facts.children margins (N.tail b) (N.tail_which b) z' new
  | split => exact settled.elim

/-! ## Part 2: the tree -/

/-- Every start of `N` with a copy of the new square `z` lies in the family of a node of the list. -/
@[expose] def Reaches (T : List (Node × How)) (N : Node) (z : Square) : Prop :=
  New N.squares z → ∀ a b, N.Allowed a b → ∀ L', SplitAt z (N.cuts a b) L' → ∃ e ∈ T, e.1.Has (varied (N.squares ++ [z]) L')

/-- **What has to be delivered for `K` squares.** The new squares of the start of a node are those of the first steps (`near`) and the
squares of one period of the last highway with all their translates (`far`). -/
structure Tree (K : Nat) (T : List (Node × How)) : Prop where
  root : ∃ e ∈ T, e.1.Has []
  settled : ∀ e ∈ T, e.2 ≠ .split → e.1.Settled e.2
  /-- Hypothesis on whole families: every start of a split node lies in a later node. -/
  parts : ∀ (i : Nat) (e : Node × How), T[i]? = some e → e.2 = .split →
    ∀ P, e.1.Has P → ∃ (j : Nat) (f : Node × How), i < j ∧ T[j]? = some f ∧ f.1.Has P
  margins : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → e.1.Margins e.2
  /-- Hypothesis on whole families: the nodes contain the starts with a next square of the first steps. -/
  near : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → ∀ n, n < (e.2.halt e.1).last →
    Reaches T e.1 (run n (start e.1.squares)).pos
  /-- Hypothesis on whole families: the nodes contain the starts with a next square on the last highway, however far out. -/
  far : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → ∀ i, i < 104 →
    (e.2.halt e.1).finish.Fresh e.1.squares (e.2.halt e.1).wait i →
      ∀ m, Reaches T e.1 (target ((e.2.halt e.1).finish.atStep e.1.squares ((e.2.halt e.1).wait + i))
        (drift (e.2.halt e.1).finish.heading) m)

end

theorem Node.Has.perm {N : Node} {P Q : List Square} (has : N.Has P) (same : Q.Perm P) : N.Has Q := by
  obtain ⟨a, b, ok, e⟩ := has
  exact ⟨a, b, ok, same.trans e⟩

/-- The walk of a settled node is over. -/
theorem Node.Settled.valid {N : Node} {how : How} (settled : N.Settled how) {a b : List Int} (ok : N.Allowed a b) :
    (how.halt N).finish.Valid N.squares := by
  cases how with
  | walk h => exact settled.2.2
  | reasons halts seen last =>
    have := (settled.2 _ _ ok.kinds).ends N.squares.length (Nat.le_refl _) (Or.inl rfl)
    rwa [List.take_length] at this
  | lists h last =>
    obtain ⟨_, none, facts⟩ := settled
    have empty : a = [] := List.eq_nil_of_length_eq_zero (by rw [ok.sizes.1, none]; rfl)
    have kinds := ok.kinds
    rw [empty] at kinds
    exact (facts _ kinds).ends
  | split => exact settled.elim

section tree

variable {K : Nat} {T : List (Node × How)} (tree : Tree K T)

include tree

/-- Going down through split nodes one finds a settled one. -/
theorem Tree.down (P : List Square) (k : Nat) : ∀ (i : Nat) (e : Node × How), T.length ≤ i + k → T[i]? = some e → e.1.Has P →
    ∃ f ∈ T, f.2 ≠ .split ∧ f.1.Has P := by
  induction k with
  | zero =>
    intro i e long at_ _
    rw [List.getElem?_eq_none (by omega)] at at_
    cases at_
  | succ k ih =>
    intro i e long at_ has
    by_cases h : e.2 = .split
    · obtain ⟨j, f, less, there, has⟩ := tree.parts i e at_ h P has
      exact ih j f (by omega) there has
    · exact ⟨e, List.mem_of_getElem? at_, h, has⟩

theorem Tree.find (P : List Square) (some : ∃ e ∈ T, e.1.Has P) : ∃ e ∈ T, e.2 ≠ .split ∧ e.1.Has P := by
  obtain ⟨e, he, has⟩ := some
  obtain ⟨i, at_⟩ := List.getElem?_of_mem he
  exact tree.down P T.length i e (by omega) at_ has

/-- Every start of the tree with at most `K` squares lies in a settled node. -/
theorem Tree.reaches {p : List Square} (down : InTree p) : p.length ≤ K → ∃ e ∈ T, e.2 ≠ .split ∧ e.1.Has p := by
  induction down with
  | root => exact fun _ => tree.find [] tree.root
  | @child S q _ new ih =>
    intro small
    rw [List.length_append, List.length_singleton] at small
    obtain ⟨e, he, whole, has⟩ := ih (by omega)
    obtain ⟨a, b, ok, same⟩ := has
    have settled := tree.settled e he whole
    have few : e.1.squares.length < K := by
      have := same.length_eq
      rw [show (e.1.at_ a b).length = e.1.squares.length from List.length_map _] at this
      omega
    obtain ⟨z, L', fresh, split, eq⟩ := settled.next (tree.margins e he whole few) a b ok q ((new_perm same q).mp new)
    have found : Reaches T e.1 z := by
      rcases (e.2.halt e.1).finish.children e.1.squares (settled.valid ok) (e.2.halt e.1).wait z fresh with
        ⟨n, hn, rfl⟩ | ⟨i, hi, first, m, row⟩
      · exact tree.near e he whole few n hn
      · have : z = target ((e.2.halt e.1).finish.atStep e.1.squares ((e.2.halt e.1).wait + i))
            (drift (e.2.halt e.1).finish.heading) m := by
          have := List.append_cancel_left row
          exact List.singleton_inj.mp this
        rw [this]
        exact tree.far e he whole few i hi first m
    obtain ⟨f, hf, has⟩ := found fresh a b ok L' split
    refine tree.find _ ⟨f, hf, has.perm ?_⟩
    rw [← eq]
    exact same.append_right [q]

end tree

public section

/-- **The reduction.** If a list of nodes delivers this, the ant ends on the highway from every start with at most `K` black squares. -/
theorem tree_highway_of (K : Nat) (T : List (Node × How)) (tree : Tree K T) (S : List Square) (few : S.length ≤ K) :
    Highway (start S) := by
  refine tree_highway K (fun p down small => ?_) S few
  obtain ⟨e, he, whole, has⟩ := tree.reaches down small
  exact (tree.settled e he whole).highway p has


/-! ## A settled node is a finite check -/

/-- All kinds of changes of a gap: 0 and the losses. -/
@[expose] def Span.kinds (g : Span) : List Int := (List.range (g.loss / g.unit + 1)).map fun j => -((g.unit * j : Nat) : Int)

/-- All choices of one kind for every gap of a list. -/
@[expose] def choices : List Span → List (List Int)
  | [] => [[]]
  | g :: L => g.kinds.flatMap fun d => (choices L).map (d :: ·)

theorem Span.mem_kinds (g : Span) (d : Int) : d ∈ g.kinds ↔ g.Kind d := by
  unfold kinds
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj := List.mem_range.mp hj
    have : g.unit * j ≤ g.loss := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hj)) (Nat.mul_div_le _ _)
    exact ⟨⟨⟨-(j : Int), by rw [Int.mul_neg, Int.natCast_mul]⟩, by omega⟩, by omega⟩
  · rintro ⟨⟨⟨q, rfl⟩, low⟩, high⟩
    by_cases zero : g.unit = 0
    · exact ⟨0, List.mem_range.mpr (Nat.succ_pos _), by simp [zero]⟩
    · have pos : 0 < (g.unit : Int) := by omega
      have neg : q ≤ 0 := Int.not_lt.mp fun h => absurd (Int.mul_pos pos h) (by omega)
      obtain ⟨j, rfl⟩ : ∃ j : Nat, q = -(j : Int) := ⟨(-q).toNat, by omega⟩
      rw [Int.mul_neg, ← Int.natCast_mul] at low ⊢
      refine ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      omega

theorem mem_choices (L : List Span) (a : List Int) : a ∈ choices L ↔ a.length = L.length ∧ ∀ p ∈ L.zip a, p.1.Kind p.2 := by
  induction L generalizing a with
  | nil =>
    show a ∈ [[]] ↔ _
    constructor
    · intro h
      obtain rfl : a = [] := by simpa using h
      exact ⟨rfl, fun p hp => by cases hp⟩
    · rintro ⟨h, _⟩
      rw [List.eq_nil_of_length_eq_zero h]
      exact List.mem_singleton_self _
  | cons g L ih =>
    show a ∈ g.kinds.flatMap _ ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, h⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      obtain ⟨size, all⟩ := (ih b).mp hb
      refine ⟨by simp [size], fun p hp => ?_⟩
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (g.mem_kinds d).mp hd
      · exact all p hp
    · rintro ⟨size, all⟩
      cases a with
      | nil => cases size
      | cons d b =>
        rw [List.zip_cons_cons] at all
        refine ⟨d, (g.mem_kinds d).mpr (all (g, d) List.mem_cons_self), List.mem_map_of_mem ((ih b).mpr ⟨?_, ?_⟩)⟩
        · simpa using size
        · exact fun p hp => all p (List.mem_cons_of_mem _ hp)

theorem Node.kinds_iff (N : Node) (a b : List Int) :
    N.Kinds a b ↔ a ∈ choices (N.free.map FreeSpan.toSpan) ∧ b ∈ choices N.rest := by
  rw [mem_choices, mem_choices, List.length_map]
  constructor
  · rintro ⟨size, one, two⟩
    refine ⟨⟨size.1, fun p hp => ?_⟩, size.2, two⟩
    rw [List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact one q hq
  · rintro ⟨⟨size, one⟩, size', two⟩
    refine ⟨⟨size, size'⟩, fun p hp => one (p.1.toSpan, p.2) ?_, two⟩
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem Node.all_kinds (N : Node) (Q : List Int → List Int → Prop) :
    (∀ a ∈ choices (N.free.map FreeSpan.toSpan), ∀ b ∈ choices N.rest, Q a b) ↔ ∀ a b, N.Kinds a b → Q a b :=
  ⟨fun h a b k => h a ((N.kinds_iff a b).mp k).1 b ((N.kinds_iff a b).mp k).2,
    fun h a ha b hb => h a b ((N.kinds_iff a b).mpr ⟨ha, hb⟩)⟩

theorem Node.all_kinds_rest (N : Node) (none : N.free = []) (Q : List Int → Prop) :
    (∀ b ∈ choices N.rest, Q b) ↔ ∀ b, N.Kinds [] b → Q b := by
  have : [] ∈ choices (N.free.map FreeSpan.toSpan) := by
    rw [none]
    exact List.mem_singleton_self _
  exact ⟨fun h b k => h b ((N.kinds_iff [] b).mp k).2, fun h b hb => h b ((N.kinds_iff [] b).mpr ⟨this, hb⟩)⟩

instance (g : Span) (S : List Square) : Decidable (g.Sound S) :=
  decidable_of_iff (0 < g.unit ∧ (∀ y ∈ S, ¬(g.low ≤ along g.s g.t y ∧ along g.s g.t y < g.high)) ∧
      ∀ d ∈ g.kinds, g.low ≤ (g.gap d).line ∧ (g.gap d).line + 4 * (g.gap d).width ≤ g.high)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun d hd => c d ((g.mem_kinds d).mpr hd)⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun d hd => c d ((g.mem_kinds d).mp hd)⟩⟩

instance (N : Node) : Decidable N.Sound :=
  decidable_of_iff ((∀ g ∈ N.free, g.Sound N.squares) ∧ ∀ g ∈ N.rest, g.Sound N.squares)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- Whether a node is settled can be decided from finitely many steps. -/
instance (N : Node) (how : How) : Decidable (N.Settled how) :=
  match how with
  | .walk h => decidable_of_iff (N.free.isEmpty = true ∧ N.rest.isEmpty = true ∧ h.finish.Valid N.squares) (by
      rw [List.isEmpty_iff, List.isEmpty_iff]
      rfl)
  | .reasons halts seen _ => decidable_of_iff (N.Sound ∧ ∀ a ∈ choices (N.free.map FreeSpan.toSpan), ∀ b ∈ choices N.rest,
      Facts N.squares halts seen (N.frees a) (N.others b)) (and_congr Iff.rfl (N.all_kinds _))
  | .lists h _ => decidable_of_iff (N.Sound ∧ N.free.isEmpty = true ∧ ∀ b ∈ choices N.rest, NodeFacts N.squares h (N.others b))
      (and_congr Iff.rfl (by
        rw [List.isEmpty_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨a, (N.all_kinds_rest a _).mp b⟩, fun ⟨a, b⟩ => ⟨a, (N.all_kinds_rest a _).mpr b⟩⟩))
  | .split => isFalse id

end

end AntSurgery
