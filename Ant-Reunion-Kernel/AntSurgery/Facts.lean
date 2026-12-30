module

public import AntSurgery.Reasons
public import AntSurgery.Certificate
import all AntSurgery.Reasons
import all AntSurgery.NoContact
import all AntSurgery.Windows
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import all AntSurgery.Contact
import AntSurgery.Walk

/-!
# Finitely many steps give the reasons

`Reasons` speaks of whole walks. Here are facts about finitely many steps of the walks from `S` and from the starts before it, and the
proof that they are enough. Each walk is over in the sense of `Finish.Valid`, and after a waiting time its last highway does not cross
the lines that matter any more. `Facts` has no infinite quantifier and can be decided. It is written for `run`, to be read and not to
be fast: a fast program has to show the same facts.

The end of a walk (`Finish`) and the lines that are not crossed after it (`Finish.Clear`) are by the Codex agent.
-/

namespace AntSurgery

open Walk Sides Trail

public section

/-- The end of a walk: from step `finish.time` on the ant is on the highway, and `wait` steps later it has left all zones and does not
cross the lines of the facts any more. -/
structure Halt where
  finish : Finish
  wait : Nat

/-- The first step that is not looked at. -/
@[expose] def Halt.last (h : Halt) : Nat := h.finish.time + h.wait

/-- The values `lo, …, hi` along the axis `s, t` are clean, by their visits before the last step: from 104 steps before a visit on, 106
steps in a row are made again 104 steps later, moved by one period. After the last step the ant stays on one side of the zone. -/
structure ZoneFacts (S : List Square) (h : Halt) (s t lo hi : Int) : Prop where
  visits : ∀ n, n < h.last → lo ≤ along s t (run n (start S)).pos → along s t (run n (start S)).pos ≤ hi →
    104 ≤ n ∧ ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧ ∀ j, j < 106 →
      (run (n + j) (start S)).pos = plus (run (n + j - 104) (start S)).pos (2 * s * σ, 2 * t * σ)
  below : h.finish.Clear S h.wait s t lo
  above : h.finish.Clear S h.wait s t (hi + 1)
  off : along s t (run h.last (start S)).pos < lo ∨ hi < along s t (run h.last (start S)).pos

/-- From step `T` on the ant stays on one side of the line `x`. -/
structure SideFacts (S : List Square) (h : Halt) (T : Nat) (s t x : Int) (up : Bool) : Prop where
  stays : ∀ n, n < h.last → T ≤ n → OnSide up s t x (run n (start S)).pos
  clear : h.finish.Clear S h.wait s t x
  last : OnSide up s t x (run h.last (start S)).pos

/-- The square `q` and the squares `R` after it: `q` is entered for the first time at step `T` of the walk of `P`, the others later, and
all of them lie on the side of `q`. -/
structure SquareFacts (P : List Square) (q : Square) (R : List Square) (T : Nat) (s t x : Int) (up : Bool) : Prop where
  new : q ∉ P
  first : First (start P) q T
  later : ∀ z ∈ R, ∀ n, n ≤ T → (run n (start P)).pos ≠ z
  near : ∀ z ∈ q :: R, OnSide up s t x z

/-- The facts for a gap without contact. `halts l` is the end of the walk from the first `l` squares of `S`, and the square number `i` of
`S`, counted from 0, is entered for the first time at step `seen i` of the walk from the squares before it. -/
structure FreeFacts (S : List Square) (halts : Nat → Halt) (seen : Nat → Nat) (c : FreeGap) : Prop where
  signs : (c.s = 1 ∨ c.s = -1) ∧ (c.t = 1 ∨ c.t = -1)
  below : 0 < c.line
  inside : c.low ≤ c.line ∧ c.line + 4 * c.width ≤ c.high
  wide : c.low + 5 ≤ c.high
  free : ∀ y ∈ S.take c.before, ¬(c.line ≤ along c.s c.t y ∧ along c.s c.t y < c.line + 4 * c.width)
  zone : ZoneFacts (S.take c.before) (halts c.before) c.s c.t c.low (c.high - 1)
  square : ∃ q ∈ (S.drop c.before).head?, SquareFacts (S.take c.before) q (S.drop (c.before + 1)) (seen c.before) c.s c.t
    (if c.up then c.line + 4 * c.width else c.line) c.up
  stays : ∀ l, l ≤ S.length → c.before < l →
    SideFacts (S.take l) (halts l) (seen c.before) c.s c.t (oldLine c.line c.width c.copies c.up) c.up

/-- The facts for a clean zone. -/
structure CleanFacts (S : List Square) (h : Halt) (g : Gap) : Prop where
  signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)
  below : 0 < g.low
  inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high
  some : 0 < g.width
  wide : g.low + 5 ≤ g.high
  free : ∀ y ∈ S, ¬g.On y
  zone : ZoneFacts S h g.s g.t g.low (g.high - 1)

/-- **The facts of a start**, for its gaps without contact `cs` and its clean zones `gs`. -/
structure Facts (S : List Square) (halts : Nat → Halt) (seen : Nat → Nat) (cs : List FreeGap) (gs : List Gap) : Prop where
  ends : ∀ l, l ≤ S.length → (l = S.length ∨ ∃ c ∈ cs, c.before ≤ l) → (halts l).finish.Valid (S.take l)
  free : ∀ c ∈ cs, FreeFacts S halts seen c
  order : cs.Pairwise fun c d => c.before ≤ d.before ∧ c.Beside d.toGap
  beside : ∀ c ∈ cs, ∀ g ∈ gs, c.Beside g
  zones : ∀ g ∈ gs, CleanFacts S (halts S.length) g
  apart : gs.Pairwise Gap.Apart

/-- The further facts for the new squares: the walk of `S` enters the last square of `S` at step `N`, all visits to the clean zones have the
turns of the highway, and the strips keep their distances. -/
structure MarginFacts (S : List Square) (h : Halt) (N : Nat) (gs : List Gap) : Prop where
  all : Complete S N
  some : S ≠ []
  turns : ∀ g ∈ gs, ∀ n, n < h.last → g.On (run n (start S)).pos → ∃ d : Fin 4, ∃ p : Nat, p < 104 ∧
    (drift d = (2 * g.s, 2 * g.t) ∨ drift d = (-(2 * g.s), -(2 * g.t))) ∧
      ∀ e, e < 209 → (run (n - 104 + e + 1) (start S)).dir = (trail d (p + e + 1)).2
  inside : ∀ g ∈ gs, g.low < g.line ∧ g.line + 4 * g.width < g.high
  margin : ∀ g ∈ gs, (along g.s g.t (run N (start S)).pos < g.low ∧ g.low + 9 ≤ g.line) ∨
    (g.high ≤ along g.s g.t (run N (start S)).pos ∧ g.line + 4 * g.width + 9 ≤ g.high)

/-! ## The facts can be decided -/

instance (S : List Square) (h : Halt) (s t lo hi : Int) : Decidable (ZoneFacts S h s t lo hi) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance (S : List Square) (h : Halt) (T : Nat) (s t x : Int) (up : Bool) : Decidable (SideFacts S h T s t x up) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (P : List Square) (q : Square) (R : List Square) (T : Nat) (s t x : Int) (up : Bool) :
    Decidable (SquareFacts P q R T s t x up) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance (S : List Square) (halts : Nat → Halt) (seen : Nat → Nat) (c : FreeGap) : Decidable (FreeFacts S halts seen c) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

instance (g : Gap) (z : Square) : Decidable (g.On z) := by
  unfold Gap.On
  infer_instance

instance (S : List Square) (h : Halt) (g : Gap) : Decidable (CleanFacts S h g) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (∀ y ∈ S, ¬g.On y) ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

instance (c : FreeGap) (g : Gap) : Decidable (c.Beside g) := by
  unfold FreeGap.Beside
  infer_instance

instance (g h : Gap) : Decidable (g.Apart h) := by
  unfold Gap.Apart
  infer_instance

instance (S : List Square) (halts : Nat → Halt) (seen : Nat → Nat) (cs : List FreeGap) (gs : List Gap) :
    Decidable (Facts S halts seen cs gs) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (S : List Square) (N : Nat) : Decidable (Complete S N) := by
  unfold Complete
  infer_instance

instance (S : List Square) (h : Halt) (N : Nat) (gs : List Gap) : Decidable (MarginFacts S h N gs) :=
  decidable_of_iff (Complete S N ∧ S ≠ [] ∧ (∀ g ∈ gs, ∀ n, n < h.last → g.On (run n (start S)).pos → _) ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

end

/-! ## From the facts to the whole walks -/

section zone

variable {S : List Square} {h : Halt} (valid : h.finish.Valid S) {s t lo hi : Int} (facts : ZoneFacts S h s t lo hi)

include valid facts

theorem ZoneFacts.away : (∀ m, h.last ≤ m → along s t (run m (start S)).pos < lo) ∨
    ∀ m, h.last ≤ m → hi < along s t (run m (start S)).pos := by
  have one := h.finish.side S valid facts.below
  have two := h.finish.side S valid facts.above
  have here : h.finish.atStep S h.wait = (run h.last (start S)).pos := rfl
  rw [here] at one two
  rcases facts.off with off | off
  · exact Or.inl fun m hm => (one m hm).mpr off
  · refine Or.inr fun m hm => ?_
    have := two m hm
    omega

theorem ZoneFacts.repeats (c : Int) (hc : lo ≤ c) (hc' : c ≤ hi) : RepeatsAlong (start S) s t c := by
  intro n on
  by_cases early : n < h.last
  · obtain ⟨late, σ, sign, move⟩ := facts.visits n early (by omega) (by omega)
    refine ⟨late, σ, sign, fun i lo hi => ?_⟩
    have := move (i + 104 - n) (by omega)
    rwa [show n + (i + 104 - n) = i + 104 by omega, Nat.add_sub_cancel] at this
  · rcases facts.away valid with far | far
    · have := far n (by omega)
      omega
    · have := far n (by omega)
      omega

theorem ZoneFacts.done (v : Int) (hv : lo ≤ v) (hv' : v ≤ hi + 1) : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) s t v n := by
  refine ⟨h.last, fun n hn cross => ?_⟩
  unfold CrossesAlong at cross
  rcases facts.away valid with far | far
  · have := far n hn
    have := far (n + 1) (by omega)
    omega
  · have := far n hn
    have := far (n + 1) (by omega)
    omega

end zone

theorem SideFacts.all {S : List Square} {h : Halt} (valid : h.finish.Valid S) {T : Nat} {s t x : Int} {up : Bool}
    (facts : SideFacts S h T s t x up) (n : Nat) (hn : T ≤ n) : OnSide up s t x (run n (start S)).pos := by
  by_cases early : n < h.last
  · exact facts.stays n early hn
  · have side := h.finish.side S valid facts.clear n (by unfold Halt.last at early; omega)
    have here : h.finish.atStep S h.wait = (run h.last (start S)).pos := rfl
    rw [here] at side
    have last := facts.last
    unfold OnSide at last ⊢
    cases up <;> simp only [Bool.false_eq_true, ite_true, ite_false] at last ⊢ <;> omega

theorem FreeFacts.holds {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {c : FreeGap} (facts : FreeFacts S halts seen c)
    (ends : ∀ l, l ≤ S.length → c.before ≤ l → (halts l).finish.Valid (S.take l)) : c.Holds S := by
  obtain ⟨q, hq, square⟩ := facts.square
  obtain ⟨R, rest⟩ : ∃ R, S.drop c.before = q :: R := by
    cases h : S.drop c.before with
    | nil => rw [h] at hq; exact absurd hq (by simp)
    | cons x R =>
      rw [h] at hq
      have : x = q := by simpa using hq
      exact ⟨R, by rw [this]⟩
  have tail : S.drop (c.before + 1) = R := by rw [← List.drop_drop, rest]; rfl
  rw [tail] at square
  have whole : S.take c.before ++ q :: R = S := by rw [← rest, List.take_append_drop]
  have long : c.before < S.length := by
    refine Nat.lt_of_not_le fun g => ?_
    rw [List.drop_eq_nil_of_le g] at rest
    exact absurd rest (by simp)
  have size : (S.take c.before).length = c.before := by rw [List.length_take]; omega
  have valid := ends c.before (by omega) (Nat.le_refl _)
  have inside := facts.inside
  have wide := facts.wide
  have zone := facts.zone.repeats valid
  have last := facts.zone.done valid
  refine ⟨S.take c.before, q, R, seen c.before, whole.symm, size, fun Q hQ => ?_⟩
  -- The start with the squares `Q`.
  have part : S.take c.before ++ q :: Q = S.take (c.before + 1 + Q.length) := by
    have : S.take (c.before + 1 + Q.length) = (S.take c.before ++ q :: R).take (c.before + 1 + Q.length) := by rw [whole]
    rw [this, List.take_append, size, List.take_of_length_le (l := S.take c.before) (by omega),
      show c.before + 1 + Q.length - c.before = Q.length + 1 by omega, List.take_succ_cons, ← List.prefix_iff_eq_take.mp hQ]
  have short : c.before + 1 + Q.length ≤ S.length := by
    have := hQ.length_le
    have := congrArg List.length whole
    rw [List.length_append, List.length_cons, size] at this
    omega
  refine ⟨⟨facts.signs, facts.below, facts.free, ?_, square.new, square.first, fun z hz => square.later z (hQ.subset hz), fun z hz => ?_,
    fun i => ?_⟩, by omega, zone, inside.1, by omega⟩
  · exact same_of_repeats _ c.s c.t facts.signs.1 facts.signs.2 c.low (c.high - 1) zone (by omega) c.line c.width inside.1 (by omega)
      (last c.line inside.1 (by omega))
  · refine square.near z ?_
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hQ.subset hz)
  · rw [part]
    exact (facts.stays _ short (by omega)).all (ends _ short (by omega)) _ (by omega)

theorem CleanFacts.clean {S : List Square} {h : Halt} {g : Gap} (facts : CleanFacts S h g) (valid : h.finish.Valid S) : g.Clean S := by
  have inside := facts.inside
  have wide := facts.wide
  exact ⟨facts.signs, facts.below, facts.inside, facts.some, facts.wide, facts.free,
    fun c hc hc' => facts.zone.repeats valid c hc (by omega), facts.zone.done valid g.line inside.1 (by omega)⟩

public section

/-- **Finitely many steps give the reasons.** -/
theorem Facts.reasons {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {cs : List FreeGap} {gs : List Gap}
    (facts : Facts S halts seen cs gs) : Reasons S cs gs := by
  have whole : (halts S.length).finish.Valid S := by
    have := facts.ends S.length (Nat.le_refl _) (Or.inl rfl)
    rwa [List.take_length] at this
  exact ⟨fun c hc => (facts.free c hc).holds fun l hl hl' => facts.ends l hl (Or.inr ⟨c, hc, hl'⟩), facts.order, facts.beside,
    fun g hg => (facts.zones g hg).clean whole, facts.apart⟩

/-- **The end of the walk from finitely many steps.** Every start that arises from `S` by changes of these gaps ends on the highway: the
strips of the gaps without contact get the numbers of copies that belong to their facts, and the strips of the clean zones any
numbers. -/
theorem Facts.highway {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {cs : List FreeGap} {gs : List Gap}
    (facts : Facts S halts seen cs gs) (L : List (Band × Nat)) (which : L.map Prod.fst = gs.map Gap.toBand) :
    Highway (start (varied S (strips cs ++ L))) := by
  have whole : (halts S.length).finish.Valid S := by
    have := facts.ends S.length (Nat.le_refl _) (Or.inl rfl)
    rwa [List.take_length] at this
  exact (highway_of_reasons S cs gs facts.reasons L which).mpr ((halts S.length).finish.highway S whole)

/-- The margins of the clean zones from finitely many steps. -/
theorem Facts.margins {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {cs : List FreeGap} {gs : List Gap} {N : Nat}
    (facts : Facts S halts seen cs gs) (more : MarginFacts S (halts S.length) N gs) : ∀ g ∈ gs, g.Margins S N := by
  have whole : (halts S.length).finish.Valid S := by
    have := facts.ends S.length (Nat.le_refl _) (Or.inl rfl)
    rwa [List.take_length] at this
  intro g hg
  have clean := (facts.zones g hg)
  refine ⟨fun c hc hc' n on => ?_, more.inside g hg, more.margin g hg⟩
  have late := (clean.zone.repeats whole c hc (by omega) n on).1
  by_cases early : n < (halts S.length).last
  · obtain ⟨d, p, _, sign, turns⟩ := more.turns g hg n early ⟨by omega, by omega⟩
    exact ⟨late, d, p, sign, turns⟩
  · rcases clean.zone.away whole with far | far
    · have := far n (by omega)
      omega
    · have := far n (by omega)
      omega

/-- **The next squares from finitely many steps.** A new square of a changed start gives the start `S` with a new square `z` of `S`,
changed by a list in which the strips that contain `z` are split. -/
theorem Facts.children {S : List Square} {halts : Nat → Halt} {seen : Nat → Nat} {cs : List FreeGap} {gs : List Gap} {N : Nat}
    (facts : Facts S halts seen cs gs) (more : MarginFacts S (halts S.length) N gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) (z' : Square) (new : New (varied S (strips cs ++ L)) z') :
    ∃ z L', New S z ∧ SplitAt z (strips cs ++ L) L' ∧ varied S (strips cs ++ L) ++ [z'] = varied (S ++ [z]) L' :=
  children_of_reasons S cs gs facts.reasons L which N more.all (facts.margins more) more.some z' new

end

end AntSurgery
