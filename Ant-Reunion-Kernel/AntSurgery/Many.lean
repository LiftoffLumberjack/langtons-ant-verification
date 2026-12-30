module

public import AntSurgery.Cross
import all AntSurgery.Cross
import all AntSurgery.Fresh
import all AntSurgery.Tree
import all AntSurgery.Contact
import AntSurgery.Walk
import AntSurgery.Records

/-!
# Any number of strips

A start with a finite list of strips on both axes. If every strip meets the conditions of `Plan`, which speak only of the
walk from this one start, then this walk decides all starts that arise when every strip is taken out or repeated any
number of times: whether the ant ends on the highway, and which squares are new.
-/

namespace AntSurgery

open Walk CutProof Sides

public section

/-! ## Strips and the starts of a family -/

/-- A strip: the values `line, …, line + 4 width - 1` along the axis with the signs `s, t`. -/
structure Band where
  s : Int
  t : Int
  line : Int
  width : Nat
  deriving DecidableEq, Repr

namespace Band

/-- The signs are signs, and the ant starts below the strip. -/
@[expose] def Fits (b : Band) : Prop := (b.s = 1 ∨ b.s = -1) ∧ (b.t = 1 ∨ b.t = -1) ∧ 0 < b.line

/-- The square `z` lies in the strip. -/
@[expose] def In (b : Band) (z : Square) : Prop := InStrip b.s b.t b.line b.width z

/-- Two strips with the same signs are disjoint. Strips with opposite signs lie on different sides of `(0, 0)`, and strips
of different axes may cross. -/
@[expose] def Disjoint (b c : Band) : Prop :=
  c.s = b.s → c.t = b.t → b.line + 4 * b.width ≤ c.line ∨ c.line + 4 * c.width ≤ b.line

/-- The move of a square with the value of `z` when there are `m` copies of the strip instead of one, in periods: 0 below
the strip, `(m - 1) width` above it, and in the strip `j width` for the copy number `j < m`. -/
@[expose] def Moves (b : Band) (m : Nat) (z : Square) (J : Int) : Prop :=
  (along b.s b.t z < b.line ∧ J = 0) ∨ (b.In z ∧ ∃ j : Nat, j < m ∧ J = (j : Int) * b.width) ∨
    (b.line + 4 * b.width ≤ along b.s b.t z ∧ J = ((m : Int) - 1) * b.width)

/-- Where the strip `c` lies after `b` has got `m` copies. -/
@[expose] def after (b : Band) (m : Nat) (c : Band) : Band :=
  if c.s = b.s ∧ c.t = b.t ∧ b.line + 4 * b.width ≤ c.line then
    { c with line := c.line + 4 * (((m : Int) - 1) * b.width) }
  else c

end Band

/-- `J` periods along the axis with the signs `s, t`. -/
@[expose] def periods (s t J : Int) : Square := (2 * s * J, 2 * t * J)

/-- The place of a square that lies in no strip, when each strip of the list has the given number of copies. -/
@[expose] def place : List (Band × Nat) → Square → Square
  | [], y => y
  | (b, m) :: L, y =>
    plus (place L y) (periods b.s b.t (if b.line ≤ along b.s b.t y then ((m : Int) - 1) * b.width else 0))

/-- The start `S` with the given number of copies of each strip. All strips are read off from `S` itself. No copy means that
the strip is taken out, and with one copy of each strip this is `S`. -/
@[expose] def varied (S : List Square) (L : List (Band × Nat)) : List Square := S.map (place L)

/-- `z'` is a copy of `z`: for each strip `z` moves as `Band.Moves` says. A square in a strip with `m` copies has `m` copies. -/
@[expose] def CopyIn : List (Band × Nat) → Square → Square → Prop
  | [], z, z' => z' = z
  | (b, m) :: L, z, z' => ∃ y J, CopyIn L z y ∧ b.Moves m z J ∧ z' = plus y (periods b.s b.t J)

/-- **The walk from `S` decides the changed start:** it ends on the highway exactly if the walk from `S` does, and its new
squares are exactly the copies of the new squares of `S`. -/
@[expose] def Decides (S : List Square) (L : List (Band × Nat)) : Prop :=
  (Highway (start (varied S L)) ↔ Highway (start S)) ∧
    ∀ z', New (varied S L) z' ↔ ∃ z, New S z ∧ CopyIn L z z'

/-! ## The conditions -/

/-- A strip together with a part `low, …, high - 1` of the gap that contains it. -/
structure Gap extends Band where
  low : Int
  high : Int
  deriving DecidableEq, Repr

namespace Gap

/-- The square `z` lies in the part. -/
@[expose] def On (g : Gap) (z : Square) : Prop := g.low ≤ along g.s g.t z ∧ along g.s g.t z < g.high

instance (g : Gap) (z : Square) : Decidable (g.On z) := inferInstanceAs (Decidable (_ ∧ _))

/-- Step `n` crosses one of the two lines of the strip. -/
@[expose] def Crossed (g : Gap) (a : World) (n : Nat) : Prop :=
  CrossesAlong a g.s g.t g.line n ∨ CrossesAlong a g.s g.t (g.line + 4 * g.width) n

/-- The conditions on one strip. The part contains the strip and no square of the start, the two lines have equal finite
lists, and they have been crossed equally often whenever the ant stands outside of the part. The last condition
follows if the lists agree together with the numbers of the visits to the part (`Gap.good_of_numbers`). -/
structure Good (g : Gap) (S : List Square) : Prop where
  signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)
  below : 0 < g.low
  inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high
  free : ∀ y ∈ S, ¬g.On y
  same : SameListAlong (start S) g.s g.t g.line (g.line + 4 * g.width)
  even : ∀ n, ¬g.On (run n (start S)).pos → EvenAt (start S) g.s g.t g.line g.width n

/-- The conditions on one strip without the last one. -/
structure Lists (g : Gap) (S : List Square) : Prop where
  signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)
  below : 0 < g.low
  inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high
  free : ∀ y ∈ S, ¬g.On y
  same : SameListAlong (start S) g.s g.t g.line (g.line + 4 * g.width)

/-- The order of the steps outside of the part. Between two such steps on different sides of the strip there is a moment at
which the two lines have been crossed equally often. -/
@[expose] def Steady (g : Gap) (S : List Square) : Prop :=
  ∀ n n', n < n' → ¬g.On (run n (start S)).pos → ¬g.On (run n' (start S)).pos →
    ¬(along g.s g.t (run n (start S)).pos < g.line ↔ along g.s g.t (run n' (start S)).pos < g.line) →
      ∃ i, n < i ∧ i ≤ n' ∧ EvenAt (start S) g.s g.t g.line g.width i

/-- The conditions on two strips, where `g` stands before `h` in the list. On the same side of the same axis at least one
value lies between the two parts; if the parts belong to different gaps, this is so. On different axes no step that begins
on the part of `g` crosses one of the two lines of `h`. -/
@[expose] def Before (S : List Square) (g h : Gap) : Prop :=
  (h.s = g.s → h.t = g.t → g.high < h.low ∨ h.high < g.low) ∧
    (h.s * h.t = -(g.s * g.t) → ∀ n, h.Crossed (start S) n → ¬g.On (run n (start S)).pos)

/-- Where the strip and the part of `h` lie after `g` has got `m` copies. -/
@[expose] def after (g : Gap) (m : Nat) (h : Gap) : Gap :=
  if h.s = g.s ∧ h.t = g.t ∧ g.line + 4 * g.width ≤ h.line then
    { h with line := h.line + 4 * (((m : Int) - 1) * g.width), low := h.low + 4 * (((m : Int) - 1) * g.width),
             high := h.high + 4 * (((m : Int) - 1) * g.width) }
  else h

end Gap

/-- The conditions on a list of strips. They speak of the walk from `S` only. The order of the list matters only for strips
on different axes. -/
structure Plan (S : List Square) (gs : List Gap) : Prop where
  good : ∀ g ∈ gs, g.Good S
  order : gs.Pairwise (Gap.Before S)

end

/-! ## Places after a change -/

theorem periods_jump (s t J : Int) : periods s t J = jump s t J := rfl

theorem periods_none (s t : Int) (y : Square) : plus y (periods s t 0) = y := by
  rw [periods_jump, plus_turn, still]

/-- How a line `l` of an axis lies to the strip `b`, with `e` values between them, and by how much it moves. -/
def Lies (b : Band) (m : Nat) (e s t l D : Int) : Prop :=
  (s = b.s ∧ t = b.t ∧ b.line + 4 * b.width + e ≤ l ∧ D = 4 * (((m : Int) - 1) * b.width)) ∨
    (s = b.s ∧ t = b.t ∧ l + e ≤ b.line ∧ D = 0) ∨ (s = -b.s ∧ t = -b.t ∧ D = 0) ∨ (s * t = -(b.s * b.t) ∧ D = 0)

/-- A square `y` that moves with the square `z`, which has the same value or the next one, stays on its side of the line. -/
theorem sees {b : Band} {m : Nat} {z y : Square} {J e s t l D : Int} (fits : b.Fits) (move : b.Moves m z J)
    (small : 0 ≤ e ∧ e ≤ 1) (near : along b.s b.t z - e ≤ along b.s b.t y ∧ along b.s b.t y ≤ along b.s b.t z + e)
    (signs : (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1)) (pos : 0 < l) (lies : Lies b m e s t l D) :
    l + D ≤ along s t (plus y (periods b.s b.t J)) ↔ l ≤ along s t y := by
  obtain ⟨hs, ht, below⟩ := fits
  have value := along_moved hs ht J y
  rw [← periods_jump, plus_turn] at value
  have wide : ((m : Int) - 1) * b.width = (m : Int) * b.width - b.width := by rw [Int.sub_mul, Int.one_mul]
  have top : 0 ≤ (m : Int) * b.width := Int.mul_nonneg (by omega) (by omega)
  have less : ∀ j : Nat, j < m → 0 ≤ (j : Int) * b.width ∧ (j : Int) * b.width + b.width ≤ (m : Int) * b.width := by
    intro j hj
    refine ⟨Int.mul_nonneg (by omega) (by omega), ?_⟩
    have := Nat.mul_le_mul_right b.width (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    exact_mod_cast this
  -- The values of `y` before and after the move, along the axis of the strip.
  have cases : (along b.s b.t z < b.line ∧ J = 0) ∨
      (b.line ≤ along b.s b.t z ∧ along b.s b.t z < b.line + 4 * b.width ∧ 0 ≤ J ∧ J + b.width ≤ (m : Int) * b.width) ∨
        (b.line + 4 * b.width ≤ along b.s b.t z ∧ J = (m : Int) * b.width - b.width) := by
    rcases move with h | ⟨ins, j, hj, rfl⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨ins.1, ins.2, less j hj⟩)
    · rw [wide] at h
      exact Or.inr (Or.inr h)
  clear move less
  unfold Lies at lies
  rw [wide] at lies
  generalize (m : Int) * b.width = M at *
  rcases lies with ⟨rfl, rfl, side, rfl⟩ | ⟨rfl, rfl, side, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨other, rfl⟩
  · rw [value]
    omega
  · rw [value]
    omega
  · have turn : ∀ y, along (-b.s) (-b.t) y = -along b.s b.t y := by
      intro y
      unfold along
      rw [Int.neg_mul, Int.neg_mul]
      omega
    rw [turn, turn, value]
    omega
  · rw [plus_turn, periods_jump, still_value hs ht signs.1 signs.2 other]
    omega

theorem lies_near {b : Band} {m : Nat} {s t l D : Int} (lies : Lies b m 1 s t l D) : Lies b m 0 s t l D := by
  unfold Lies at lies ⊢
  omega

/-- The four ways in which two axes with signs can lie to each other. -/
theorem four_ways {s t s' t' : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hs' : s' = 1 ∨ s' = -1)
    (ht' : t' = 1 ∨ t' = -1) : (s' = s ∧ t' = t) ∨ (s' = -s ∧ t' = -t) ∨ s' * t' = -(s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    rcases ht' with rfl | rfl <;> simp

/-- The two lines of another strip after the change. -/
theorem band_moves {b c : Band} {m : Nat} {z : Square} {J : Int} (fits : b.Fits) (fits' : c.Fits)
    (apart : b.Disjoint c) (move : b.Moves m z J) :
    ((b.after m c).line ≤ along c.s c.t (plus z (periods b.s b.t J)) ↔ c.line ≤ along c.s c.t z) ∧
      ((b.after m c).line + 4 * c.width ≤ along c.s c.t (plus z (periods b.s b.t J)) ↔
        c.line + 4 * c.width ≤ along c.s c.t z) := by
  obtain ⟨hs, ht, below⟩ := fits'
  have both : ∃ D, (b.after m c).line = c.line + D ∧ Lies b m 0 c.s c.t c.line D ∧
      Lies b m 0 c.s c.t (c.line + 4 * c.width) D := by
    unfold Band.after Lies
    by_cases h : c.s = b.s ∧ c.t = b.t ∧ b.line + 4 * b.width ≤ c.line
    · rw [case_yes h]
      exact ⟨_, rfl, Or.inl ⟨h.1, h.2.1, by omega, rfl⟩, Or.inl ⟨h.1, h.2.1, by omega, rfl⟩⟩
    · rw [case_no h]
      refine ⟨0, (Int.add_zero _).symm, ?_⟩
      rcases four_ways fits.1 fits.2.1 hs ht with g | g | g
      · have := apart g.1 g.2
        have : c.line + 4 * c.width ≤ b.line := by
          rcases this with a | a
          · exact absurd ⟨g.1, g.2, a⟩ h
          · exact a
        exact ⟨Or.inr (Or.inl ⟨g.1, g.2, by omega, rfl⟩), Or.inr (Or.inl ⟨g.1, g.2, by omega, rfl⟩)⟩
      · exact ⟨Or.inr (Or.inr (Or.inl ⟨g.1, g.2, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨g.1, g.2, rfl⟩))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr ⟨g, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨g, rfl⟩))⟩
  obtain ⟨D, e, one, two⟩ := both
  rw [e, show c.line + D + 4 * (c.width : Int) = c.line + 4 * c.width + D by omega]
  exact ⟨sees fits move ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨hs, ht⟩ below one,
    sees fits move ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨hs, ht⟩ (by omega) two⟩

theorem after_same (b : Band) (m : Nat) (c : Band) :
    (b.after m c).s = c.s ∧ (b.after m c).t = c.t ∧ (b.after m c).width = c.width := by
  unfold Band.after
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem place_after {b : Band} {m : Nat} {z : Square} {J : Int} (fits : b.Fits) (move : b.Moves m z J)
    (L : List (Band × Nat)) (others : ∀ c ∈ L, c.1.Fits ∧ b.Disjoint c.1) :
    place (L.map fun c => (b.after m c.1, c.2)) (plus z (periods b.s b.t J)) =
      plus (place L z) (periods b.s b.t J) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨c, i⟩ := c
    obtain ⟨fits', apart⟩ := others (c, i) List.mem_cons_self
    obtain ⟨es, et, ew⟩ := after_same b m c
    have line := (band_moves fits fits' apart move).1
    rw [List.map_cons]
    unfold place
    rw [ih fun d hd => others d (List.mem_cons_of_mem _ hd), es, et, ew, plus_assoc, plus_assoc,
      plus_turn (periods b.s b.t J)]
    simp only [line]

theorem copy_after {b : Band} {m : Nat} {z : Square} {J : Int} (fits : b.Fits) (move : b.Moves m z J)
    (L : List (Band × Nat)) (others : ∀ c ∈ L, c.1.Fits ∧ b.Disjoint c.1) (z' : Square) :
    CopyIn (L.map fun c => (b.after m c.1, c.2)) (plus z (periods b.s b.t J)) z' ↔
      ∃ y, CopyIn L z y ∧ z' = plus y (periods b.s b.t J) := by
  induction L generalizing z' with
  | nil => exact ⟨fun h => ⟨z, rfl, h⟩, fun ⟨y, e, h⟩ => by rw [h, show y = z from e]; rfl⟩
  | cons c L ih =>
    obtain ⟨c, i⟩ := c
    obtain ⟨fits', apart⟩ := others (c, i) List.mem_cons_self
    obtain ⟨es, et, ew⟩ := after_same b m c
    obtain ⟨line, top⟩ := band_moves fits fits' apart move
    simp only at es et ew line top
    have moves : ∀ I, (b.after m c).Moves i (plus z (periods b.s b.t J)) I ↔ c.Moves i z I := by
      intro I
      unfold Band.Moves Band.In InStrip
      rw [es, et, ew, line, top]
      have one : along c.s c.t (plus z (periods b.s b.t J)) < (b.after m c).line ↔ along c.s c.t z < c.line := by omega
      have two : along c.s c.t (plus z (periods b.s b.t J)) < (b.after m c).line + 4 * c.width ↔
          along c.s c.t z < c.line + 4 * c.width := by omega
      rw [one, two]
    rw [List.map_cons]
    unfold CopyIn
    simp only [ih fun d hd => others d (List.mem_cons_of_mem _ hd), moves, es, et]
    constructor
    · rintro ⟨y, I, ⟨x, hx, rfl⟩, hI, rfl⟩
      exact ⟨_, ⟨x, I, hx, hI, rfl⟩, by rw [plus_assoc, plus_assoc, plus_turn (periods b.s b.t J)]⟩
    · rintro ⟨y, ⟨x, I, hx, hI, rfl⟩, rfl⟩
      exact ⟨_, I, ⟨x, hx, rfl⟩, hI, by rw [plus_assoc, plus_assoc, plus_turn (periods b.s b.t J)]⟩

theorem varied_one (S : List Square) (b : Band) (m : Nat) :
    varied S [(b, m)] = copiesAlong S b.s b.t b.line b.width m := by
  unfold varied copiesAlong
  refine List.map_congr_left fun y _ => ?_
  unfold place place shiftAlong
  by_cases h : b.line ≤ along b.s b.t y
  · rw [case_yes h, case_yes h]
    rfl
  · rw [case_no h, case_no h, periods_none]

/-- A square of the start moves as it should. -/
theorem place_move {S : List Square} {b : Band} (free : EmptyAlong S b.s b.t b.line b.width) (m : Nat) {y : Square}
    (hy : y ∈ S) : b.Moves m y (if b.line ≤ along b.s b.t y then ((m : Int) - 1) * b.width else 0) := by
  have := free y hy
  unfold Band.Moves Band.In InStrip
  by_cases h : b.line ≤ along b.s b.t y
  · rw [case_yes h]
    exact Or.inr (Or.inr ⟨by omega, rfl⟩)
  · rw [case_no h]
    exact Or.inl ⟨by omega, rfl⟩

theorem varied_cons {S : List Square} {b : Band} (fits : b.Fits) (free : EmptyAlong S b.s b.t b.line b.width) (m : Nat)
    {L : List (Band × Nat)} (others : ∀ c ∈ L, c.1.Fits ∧ b.Disjoint c.1) :
    varied S ((b, m) :: L) =
      varied (copiesAlong S b.s b.t b.line b.width m) (L.map fun c => (b.after m c.1, c.2)) := by
  rw [← varied_one]
  unfold varied
  rw [List.map_map]
  refine List.map_congr_left fun y hy => ?_
  exact (place_after fits (place_move free m hy) L others).symm

/-! ## Times of the two walks -/

theorem first_one {P : Nat → Prop} {i : Nat} (h : P i) : ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases early : ∃ j, j < i ∧ P j
    · obtain ⟨j, hj, p⟩ := early
      exact ih j hj p
    · exact ⟨i, h, fun j hj p => early ⟨j, hj, p⟩⟩

/-- If all squares of the start are visited, there is a moment when the last one is visited for the first time. -/
theorem complete_exists {S : List Square} (all : ∀ y ∈ S, ∃ n, (run n (start S)).pos = y) : ∃ N, Complete S N := by
  unfold Complete
  generalize start S = a at all ⊢
  induction S with
  | nil => exact ⟨0, fun y hy => absurd hy List.not_mem_nil, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | cons y S ih =>
    obtain ⟨N, seen, early⟩ := ih fun z hz => all z (List.mem_cons_of_mem _ hz)
    obtain ⟨n, e⟩ := all y List.mem_cons_self
    obtain ⟨k, first⟩ := first_exists e
    by_cases h : k ≤ N
    · refine ⟨N, fun z hz => ?_, fun n hn => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨k, h, first.1⟩
        · exact seen z hz
      · obtain ⟨z, hz, never⟩ := early n hn
        exact ⟨z, List.mem_cons_of_mem _ hz, never⟩
    · refine ⟨k, fun z hz => ?_, fun n hn => ⟨y, List.mem_cons_self, fun i hi => first.2 i (by omega)⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨k, Nat.le_refl k, first.1⟩
      · obtain ⟨i, hi, e⟩ := seen z hz
        exact ⟨i, by omega, e⟩

theorem step_near (a : World) (n : Nat) {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    along s t (run n a).pos - 1 ≤ along s t (run (n + 1) a).pos ∧
      along s t (run (n + 1) a).pos ≤ along s t (run n a).pos + 1 := by
  rw [pos_succ, along_plus]
  generalize (run (n + 1) a).dir = e
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    match e with
    | 0 | 1 | 2 | 3 => simp [along, unit] <;> omega

theorem list_quiet {a : World} {s t v : Int} {n : Nat} (d : Nat)
    (none : ∀ i, n ≤ i → i < n + d → ¬CrossesAlong a s t v i) :
    crossingsAlong a s t v (n + d) = crossingsAlong a s t v n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, list_succ, case_no (none (n + d) (by omega) (by omega)), List.append_nil,
      ih fun i hi hd => none i hi (by omega)]

theorem list_length_mono (a : World) (s t v : Int) {m n : Nat} (h : m ≤ n) :
    (crossingsAlong a s t v m).length ≤ (crossingsAlong a s t v n).length := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  obtain ⟨R, e⟩ := list_front a s t v m d
  rw [e, List.length_append]
  omega

theorem tally_zero {f : Square → Square → Nat} {a : World} {n : Nat} (d : Nat)
    (h : tally f a (n + d) = tally f a n) : ∀ i, n ≤ i → i < n + d → f (run i a).pos (run (i + 1) a).pos = 0 := by
  induction d with
  | zero => intro i hi hd; omega
  | succ d ih =>
    have less := tally_mono f a n d
    rw [← Nat.add_assoc, tally] at h
    intro i hi hd
    by_cases e : i = n + d
    · rw [e]
      omega
    · exact ih (by omega) i hi (by omega)

theorem tally_still {f : Square → Square → Nat} {a : World} {n : Nat} (d : Nat)
    (h : ∀ i, n ≤ i → i < n + d → f (run i a).pos (run (i + 1) a).pos = 0) : tally f a (n + d) = tally f a n := by
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, tally, ih fun i hi hd => h i hi (by omega), h (n + d) (by omega) (by omega),
    Nat.add_zero]

/-- For late moments the two walks belong to each other step by step. -/
theorem late_matches {S : List Square} {s t w : Int} {k : Nat} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (below : 0 < w)
    (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m N : Nat) : ∃ n u, N ≤ n ∧ ∀ d,
    Match s t w k m (start S) (start (copiesAlong S s t w k m)) (n + d) (u + d) := by
  obtain ⟨n₀, even⟩ := even_late same
  obtain ⟨n, hn, _, last⟩ := late hs ht below same (N + n₀)
  obtain ⟨u, known⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same (even n (by omega)))) m
  refine ⟨n, u, by omega, fun d => ?_⟩
  obtain ⟨u', known'⟩ := match_copies hs ht below free (fixed_of_list hs ht (lists_now same (even (n + d) (by omega)))) m
  have clock := fun {i j : Nat} (h : Match s t w k m (start S)
      (start (copiesAlong S s t w k m)) i j) =>
    (tally_one _ j).symm.trans (h.count fun _ _ => 1)
  have more : ∀ d, tally (spread s t w k m fun _ _ => 1) (start S) (n + d) =
      tally (spread s t w k m fun _ _ => 1) (start S) n + d := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, tally, ih, Nat.add_assoc]
      congr 2
      unfold spread
      rcases last with h | h
      · rw [case_yes (h d)]
      · have := h d
        rw [case_no (by omega), case_no (by omega)]
  have : u' = u + d := by rw [clock known', more d, ← clock known]
  exact this ▸ known'

/-- Every step of the new walk is a copy of a step of the old one. -/
theorem copy_step {S : List Square} {s t w : Int} {k : Nat} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (below : 0 < w)
    (free : EmptyAlong S s t w k) (same : SameListAlong (start S) s t w (w + 4 * k)) (m x : Nat) : ∃ i J, Band.Moves ⟨s, t, w, k⟩ m (run i (start S)).pos J ∧
    (run x (start (copiesAlong S s t w k m))).pos =
      plus (run i (start S)).pos (periods s t J) ∧
    (run (x + 1) (start (copiesAlong S s t w k m))).pos =
      plus (run (i + 1) (start S)).pos (periods s t J) := by
  obtain ⟨n, u, _, known⟩ := late_matches hs ht below free same m 0
  have known := known (x + 1)
  generalize start (copiesAlong S s t w k m) = b at known ⊢
  let f : Square → Square → Nat := fun p q => if p = (run x b).pos ∧ q = (run (x + 1) b).pos then 1 else 0
  have some : tally f b (u + (x + 1)) ≠ 0 := by
    intro zero
    have := tally_zero (n := 0) (u + (x + 1)) (by rw [Nat.zero_add, zero]; rfl) x (by omega) (by omega)
    rw [show f (run x b).pos (run (x + 1) b).pos = 1 from case_yes ⟨rfl, rfl⟩] at this
    omega
  rw [known.count] at some
  have step : ∃ i, spread s t w k m f (run i (start S)).pos (run (i + 1) (start S)).pos ≠ 0 := by
    refine Classical.byContradiction fun none => some ?_
    have := tally_still (a := start S) (n := 0) (n + (x + 1)) fun i _ _ =>
      Classical.byContradiction fun h => none ⟨i, h⟩
    rw [Nat.zero_add] at this
    exact this
  obtain ⟨i, h⟩ := step
  have back : ∀ J, f (plus (jump s t J) (run i (start S)).pos) (plus (jump s t J) (run (i + 1) (start S)).pos) ≠ 0 →
      (run x b).pos = plus (run i (start S)).pos (periods s t J) ∧
        (run (x + 1) b).pos = plus (run (i + 1) (start S)).pos (periods s t J) := by
    intro J h
    by_cases e : plus (jump s t J) (run i (start S)).pos = (run x b).pos ∧
        plus (jump s t J) (run (i + 1) (start S)).pos = (run (x + 1) b).pos
    · rw [← e.1, ← e.2, plus_turn, plus_turn (jump _ _ _)]
      exact ⟨rfl, rfl⟩
    · exact absurd (case_no e) h
  unfold spread at h
  by_cases low : along s t (run i (start S)).pos < w
  · rw [case_yes low] at h
    refine ⟨i, 0, Or.inl ⟨low, rfl⟩, back 0 ?_⟩
    rw [still, still]
    exact h
  · rw [case_no low] at h
    by_cases mid : along s t (run i (start S)).pos < w + 4 * k
    · rw [case_yes mid] at h
      have : ∃ j, j < m ∧ f (plus (jump s t ((j : Int) * k)) (run i (start S)).pos)
          (plus (jump s t ((j : Int) * k)) (run (i + 1) (start S)).pos) ≠ 0 := by
        refine Classical.byContradiction fun none => h ?_
        have : ((List.range m).map fun j : Nat => f (plus (jump s t ((j : Int) * k)) (run i (start S)).pos)
            (plus (jump s t ((j : Int) * k)) (run (i + 1) (start S)).pos)) =
              (List.range m).map fun _ => 0 :=
          List.map_congr_left fun j hj => Classical.byContradiction fun h => none ⟨j, List.mem_range.mp hj, h⟩
        rw [this]
        exact zeros _
      obtain ⟨j, hj, h⟩ := this
      exact ⟨i, _, Or.inr (Or.inl ⟨⟨Int.not_lt.mp low, mid⟩, j, hj, rfl⟩), back _ h⟩
    · rw [case_no mid] at h
      exact ⟨i, _, Or.inr (Or.inr ⟨Int.not_lt.mp mid, rfl⟩), back _ h⟩

namespace Gap.Lists

variable {S : List Square} {g : Gap} (good : g.Lists S)

include good

theorem fits : g.toBand.Fits := ⟨good.signs.1, good.signs.2, by have := good.below; have := good.inside; omega⟩

theorem empty : EmptyAlong S g.s g.t g.line g.width := fun y hy ins => good.free y hy (by
  have := good.inside
  unfold Gap.On
  omega)

theorem strip_on {z : Square} (ins : InStrip g.s g.t g.line g.width z) : g.On z := by
  have := good.inside
  unfold InStrip at ins
  unfold Gap.On
  omega

theorem matches_at (m : Nat) {n : Nat} (even : EvenAt (start S) g.s g.t g.line g.width n) :
    ∃ u, Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u :=
  match_copies good.signs.1 good.signs.2 good.fits.2.2 good.empty
    (fixed_of_list good.signs.1 good.signs.2 (lists_now good.same even)) m

theorem late_matches (m N : Nat) : ∃ n u, N ≤ n ∧ ∀ d,
    Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) (n + d) (u + d) :=
  AntSurgery.late_matches good.signs.1 good.signs.2 good.fits.2.2 good.empty good.same m N

/-- Every step of the new walk is a copy of a step of the old one. -/
theorem copy_step (m x : Nat) : ∃ i J, g.Moves m (run i (start S)).pos J ∧
    (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos =
      plus (run i (start S)).pos (periods g.s g.t J) ∧
    (run (x + 1) (start (copiesAlong S g.s g.t g.line g.width m))).pos =
      plus (run (i + 1) (start S)).pos (periods g.s g.t J) :=
  AntSurgery.copy_step good.signs.1 good.signs.2 good.fits.2.2 good.empty good.same m x

/-- At a moment that belongs to a moment outside of the strip, the new walk makes the copy of the old step. -/
theorem next_step {m n u n' u' : Nat}
    (known : Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u)
    (known' : Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n' u')
    (hn : n < n') (hu : u < u') (out : ¬InStrip g.s g.t g.line g.width (run n (start S)).pos) :
    ∃ J, g.Moves m (run n (start S)).pos J ∧
      (run u (start (copiesAlong S g.s g.t g.line g.width m))).pos =
        plus (run n (start S)).pos (periods g.s g.t J) ∧
      (run (u + 1) (start (copiesAlong S g.s g.t g.line g.width m))).pos =
        plus (run (n + 1) (start S)).pos (periods g.s g.t J) := by
  obtain ⟨J, move, here⟩ := copy_move.mp (known.here out)
  obtain ⟨x, rfl⟩ : ∃ x, n' = n + (x + 1) := ⟨n' - n - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, u' = u + (y + 1) := ⟨u' - u - 1, by omega⟩
  refine ⟨J, move, by rw [here, plus_turn]; rfl, ?_⟩
  generalize start (copiesAlong S g.s g.t g.line g.width m) = b at *
  have first : ∀ (w : World) (n x : Nat) (read : Edge → Bool), read (nextEdge (run n w)) = true →
      (path (n + (x + 1)) w).filter read =
        (path n w).filter read ++ nextEdge (run n w) :: (path x (step (run n w))).filter read := by
    intro w n x read yes
    rw [path_add, List.filter_append]
    show _ ++ (nextEdge (run n w) :: path x (step (run n w))).filter read = _
    rw [List.filter_cons, yes]
    rfl
  have value := along_moved good.signs.1 good.signs.2 J (run n (start S)).pos
  rw [← here] at value
  rcases move with ⟨h, rfl⟩ | ⟨h, _⟩ | ⟨h, rfl⟩
  · have quiet : ∀ e : Edge, g.line ≤ along g.s g.t e.src → decide (along g.s g.t e.src < g.line) = false :=
      fun e h => decide_eq_false (by omega)
    have one := known.low (fun e => decide (along g.s g.t e.src < g.line)) quiet
    have two := known'.low (fun e => decide (along g.s g.t e.src < g.line)) quiet
    rw [first _ _ _ _ (decide_eq_true (show along g.s g.t (run u b).pos < g.line by omega)),
      first _ _ _ _ (decide_eq_true (show along g.s g.t (run n (start S)).pos < g.line from h)), one] at two
    have same := (List.cons.inj (List.append_cancel_left two)).1
    have := congrArg (fun e => e.dst.pos) same
    rw [periods_none, run_succ, run_succ]
    exact this
  · exact absurd h out
  · have quiet : ∀ e : Edge, along g.s g.t e.src < g.line + 4 * g.width + 4 * (((m : Int) - 1) * g.width) →
        decide (g.line + 4 * g.width + 4 * (((m : Int) - 1) * g.width) ≤ along g.s g.t e.src) = false :=
      fun e h => decide_eq_false (by omega)
    have one := known.high (fun e => decide (g.line + 4 * g.width + 4 * (((m : Int) - 1) * g.width) ≤
      along g.s g.t e.src)) quiet
    have two := known'.high (fun e => decide (g.line + 4 * g.width + 4 * (((m : Int) - 1) * g.width) ≤
      along g.s g.t e.src)) quiet
    rw [first _ _ _ _ (decide_eq_true (show _ ≤ along g.s g.t (run u b).pos by omega)),
      first _ _ _ _ (decide_eq_true (show _ ≤ along g.s g.t (plus _ (run n (start S)).pos) by
        rw [along_moved good.signs.1 good.signs.2]; omega)), List.map_append, one] at two
    have same := (List.cons.inj (List.append_cancel_left two)).1
    have := congrArg (fun e => e.dst.pos) same
    rw [plus_turn, run_succ, run_succ]
    exact this

end Gap.Lists

theorem Gap.Good.lists {S : List Square} {g : Gap} (good : g.Good S) : g.Lists S :=
  ⟨good.signs, good.below, good.inside, good.free, good.same⟩

theorem Gap.Good.steady {S : List Square} {g : Gap} (good : g.Good S) : g.Steady S :=
  fun _ n' less _ out _ => ⟨n', less, Nat.le_refl n', good.even n' out⟩

/-! ## The other strips in the new walk -/

/-- How another strip and its part move, and that no line of the part comes near to the first strip. -/
theorem Gap.after_moves {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) (order : Gap.Before S g h)
    (m : Nat) : ∃ D, g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D } ∧
      0 < h.low + D ∧ ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D := by
  have i₁ := good.inside
  have i₂ := good'.inside
  have b₁ := good.below
  have b₂ := good'.below
  have wide : ((m : Int) - 1) * g.width = (m : Int) * g.width - g.width := by rw [Int.sub_mul, Int.one_mul]
  have top : 0 ≤ (m : Int) * g.width := Int.mul_nonneg (by omega) (by omega)
  unfold Gap.after Lies
  by_cases c : h.s = g.s ∧ h.t = g.t ∧ g.line + 4 * g.width ≤ h.line
  · rw [case_yes c]
    have := order.1 c.1 c.2.1
    refine ⟨_, rfl, by omega, fun l _ _ => Or.inl ⟨c.1, c.2.1, by omega, rfl⟩⟩
  · rw [case_no c]
    refine ⟨0, by simp only [Int.add_zero], by omega, fun l _ _ => ?_⟩
    rcases four_ways good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 with e | e | e
    · have := order.1 e.1 e.2
      have : ¬g.line + 4 * g.width ≤ h.line := fun a => c ⟨e.1, e.2, a⟩
      exact Or.inr (Or.inl ⟨e.1, e.2, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e.1, e.2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))

theorem over_same {s t l l' : Int} {p q p' q' : Square} (hp : l' ≤ along s t p' ↔ l ≤ along s t p)
    (hq : l' ≤ along s t q' ↔ l ≤ along s t q) : over s t l' p' q' = over s t l p q := by
  have one : (along s t p' < l') = (along s t p < l) := propext (by omega)
  have two : (along s t q' < l') = (along s t q < l) := propext (by omega)
  unfold over side
  simp only [one, two]

section change

variable {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) (order : Gap.Before S g h) {m : Nat}
  {D : Int} (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D)

include good good' lies

/-- Both ends of a step stay on their sides of the lines of the part. -/
theorem ends_stay {i : Nat} {J : Int} (move : g.Moves m (run i (start S)).pos J) {l : Int} (low : h.low ≤ l)
    (high : l ≤ h.high) :
    (l + D ≤ along h.s h.t (plus (run i (start S)).pos (periods g.s g.t J)) ↔
        l ≤ along h.s h.t (run i (start S)).pos) ∧
      (l + D ≤ along h.s h.t (plus (run (i + 1) (start S)).pos (periods g.s g.t J)) ↔
        l ≤ along h.s h.t (run (i + 1) (start S)).pos) := by
  have pos : 0 < l := by have := good'.below; omega
  have near := step_near (start S) i good.signs.1 good.signs.2
  exact ⟨sees good.fits move ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ good'.signs pos (lies l low high),
    sees good.fits move ⟨by omega, by omega⟩ near good'.signs pos (lies l low high)⟩

theorem part_stays {i : Nat} {J : Int} (move : g.Moves m (run i (start S)).pos J) :
    ((h.low + D ≤ along h.s h.t (plus (run i (start S)).pos (periods g.s g.t J)) ∧
        along h.s h.t (plus (run i (start S)).pos (periods g.s g.t J)) < h.high + D) ↔ h.On (run i (start S)).pos) ∧
      ((h.low + D ≤ along h.s h.t (plus (run (i + 1) (start S)).pos (periods g.s g.t J)) ∧
        along h.s h.t (plus (run (i + 1) (start S)).pos (periods g.s g.t J)) < h.high + D) ↔
          h.On (run (i + 1) (start S)).pos) := by
  have wide := good'.inside
  have one := ends_stay good good' lies move (Int.le_refl _) (by omega)
  have two := ends_stay good good' lies move (l := h.high) (by omega) (Int.le_refl _)
  unfold Gap.On
  omega

/-- Such a step crosses a line exactly if the old one does. -/
theorem over_stays {i : Nat} {J : Int} (move : g.Moves m (run i (start S)).pos J) {l : Int} (low : h.low ≤ l)
    (high : l ≤ h.high) :
    over h.s h.t (l + D) (plus (run i (start S)).pos (periods g.s g.t J))
        (plus (run (i + 1) (start S)).pos (periods g.s g.t J)) =
      over h.s h.t l (run i (start S)).pos (run (i + 1) (start S)).pos :=
  have both := ends_stay good good' lies move low high
  over_same both.1 both.2

include order

omit lies in
/-- No step on the first part crosses one of the two lines of the other strip. -/
theorem off_part {l : Int} (which : l = h.line ∨ l = h.line + 4 * h.width) (n : Nat)
    (cross : CrossesAlong (start S) h.s h.t l n) : ¬g.On (run n (start S)).pos := by
  rcases four_ways good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 with e | e | e
  · have := order.1 e.1 e.2
    have near := step_near (start S) n good'.signs.1 good'.signs.2
    have := good'.inside
    unfold CrossesAlong at cross
    unfold Gap.On
    rw [← e.1, ← e.2]
    omega
  · have near := step_near (start S) n good'.signs.1 good'.signs.2
    have := good'.inside
    have := good'.below
    have := good.below
    have turn : along h.s h.t (run n (start S)).pos = -along g.s g.t (run n (start S)).pos := by
      unfold along
      rw [e.1, e.2, Int.neg_mul, Int.neg_mul]
      omega
    unfold CrossesAlong at cross
    unfold Gap.On
    omega
  · refine order.2 e n ?_
    unfold Gap.Crossed
    rcases which with rfl | rfl
    · exact Or.inl cross
    · exact Or.inr cross

omit lies in
/-- Two crossings of such a line begin on the same side of the first strip if it belongs to the same axis. -/
theorem one_side (axis : ¬h.s * h.t = -(g.s * g.t)) {l : Int} (which : l = h.line ∨ l = h.line + 4 * h.width) (n n' : Nat)
    (cross : CrossesAlong (start S) h.s h.t l n) (cross' : CrossesAlong (start S) h.s h.t l n') :
    along g.s g.t (run n (start S)).pos < g.line ↔ along g.s g.t (run n' (start S)).pos < g.line := by
  have near := step_near (start S) n good'.signs.1 good'.signs.2
  have near' := step_near (start S) n' good'.signs.1 good'.signs.2
  have wide := good'.inside
  have wide' := good.inside
  unfold CrossesAlong at cross cross'
  rcases four_ways good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 with e | e | e
  · have := order.1 e.1 e.2
    rw [← e.1, ← e.2]
    omega
  · have := good'.below
    have := good.below
    have turn : ∀ y, along g.s g.t y = -along h.s h.t y := by
      intro y
      unfold along
      rw [e.1, e.2, Int.neg_mul, Int.neg_mul]
      omega
    rw [turn, turn]
    omega
  · exact absurd e axis

variable (steady : h.s * h.t = -(g.s * g.t) → g.Steady S)

include steady in
/-- The entries of the lists of the other strip after the change. -/
theorem lists_kept : ∃ turned : Fin 4 × Int → Fin 4 × Int, ∀ l, (l = h.line ∨ l = h.line + 4 * h.width) → ∀ n u,
    Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u →
      crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) u =
        (crossingsAlong (start S) h.s h.t l n).map turned := by
  have entries : ∃ turned : Fin 4 × Int → Fin 4 × Int, ∀ e : Edge,
      ((carry g.s g.t g.line g.width m e).dst.dir, along h.s (-h.t) (carry g.s g.t g.line g.width m e).src) =
        turned (e.dst.dir, along h.s (-h.t) e.src) := by
    by_cases other : h.s * h.t = -(g.s * g.t)
    · refine ⟨carried g.s g.t g.line g.width m h.s h.t, fun e => ?_⟩
      unfold carry carried
      simp only [value_back good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 other]
      by_cases c : along g.s g.t e.src < g.line
      · rw [case_yes c, case_yes c]
      · rw [case_no c, case_no c]
        show (e.dst.dir, along h.s (-h.t) (plus _ e.src)) = _
        rw [plus_turn, along_plus, Int.add_comm]
    · refine ⟨id, fun e => ?_⟩
      have back : h.s * -h.t = -(g.s * g.t) := by
        rcases four_ways good.signs.1 good.signs.2 good'.signs.1 good'.signs.2 with c | c | c
        · rw [c.1, c.2, Int.mul_neg]
        · rw [c.1, c.2, Int.neg_neg, Int.neg_mul]
        · exact absurd c other
      have turn : -h.t = 1 ∨ -h.t = -1 := by have := good'.signs.2; omega
      unfold carry
      by_cases c : along g.s g.t e.src < g.line
      · rw [case_yes c]
        rfl
      · rw [case_no c]
        show (e.dst.dir, along h.s (-h.t) (plus _ e.src)) = _
        rw [still_value good.signs.1 good.signs.2 good'.signs.1 turn back]
        rfl
  obtain ⟨turned, entries⟩ := entries
  refine ⟨turned, fun l which n u known => ?_⟩
  have wide := good'.inside
  have low : h.low ≤ l := by omega
  have high : l ≤ h.high := by omega
  have moved : ∀ {i J}, g.Moves m (run i (start S)).pos J →
      over h.s h.t (l + D) (plus (jump g.s g.t J) (run i (start S)).pos)
        (plus (jump g.s g.t J) (run (i + 1) (start S)).pos) =
      over h.s h.t l (run i (start S)).pos (run (i + 1) (start S)).pos := by
    intro i J move
    rw [plus_turn, plus_turn (jump _ _ _)]
    exact over_stays good good' lies move low high
  have kept := order_kept (Q := over h.s h.t l) (Q' := over h.s h.t (l + D)) good.signs.1 good.signs.2 good.fits.2.2
    good.empty good.same
    (fun i c => by
      have := moved (i := i) (J := 0) (Or.inl ⟨c, rfl⟩)
      rwa [still, still] at this)
    (fun i c => moved (Or.inr (Or.inr ⟨c, rfl⟩)))
    (fun i ins => by
      have none : over h.s h.t l (run i (start S)).pos (run (i + 1) (start S)).pos = false :=
        Bool.eq_false_iff.mpr fun c =>
          off_part good good' order which i ((over_step _ _ _ _ _).mp c) (good.strip_on ins)
      exact ⟨none, fun j hj => (moved (Or.inr (Or.inl ⟨ins, j, hj, rfl⟩))).trans none⟩)
    (fun i i' less c c' sides => by
      have c := (over_step _ _ _ _ _).mp c
      have c' := (over_step _ _ _ _ _).mp c'
      by_cases axis : h.s * h.t = -(g.s * g.t)
      · exact steady axis i i' less (off_part good good' order which i c) (off_part good good' order which i' c') sides
      · exact absurd (one_side good good' order axis which i i' c c') sides) n u known
  rw [list_word, list_word]
  have words : ∀ (a : World) (l : Int) (n : Nat),
      word (side h.s h.t l) n a = (path n a).filter (marked (over h.s h.t l)) := fun _ _ _ => rfl
  rw [words, words, kept, List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => entries e

include steady in
/-- The two lines of the other strip have equal finite lists again. -/
theorem same_again : SameListAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (h.line + D)
    (h.line + 4 * h.width + D) := by
  obtain ⟨turned, lists⟩ := lists_kept good good' order lies steady
  obtain ⟨n₀, all⟩ := good'.same
  obtain ⟨n, u, hn, known⟩ := good.late_matches m n₀
  have at_ : ∀ i, u ≤ i →
      crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (h.line + D) i =
          (crossingsAlong (start S) h.s h.t h.line n₀).map turned ∧
        crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (h.line + 4 * h.width + D) i =
          (crossingsAlong (start S) h.s h.t h.line n₀).map turned := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.le.dest hi
    have here := all (n + d) (by omega)
    rw [lists _ (Or.inl rfl) _ _ (known d), lists _ (Or.inr rfl) _ _ (known d), here.1, here.2.1, here.2.2]
    exact ⟨rfl, rfl⟩
  refine ⟨u, fun i hi => ?_⟩
  have one := at_ i hi
  have two := at_ u (Nat.le_refl u)
  exact ⟨one.1.trans two.1.symm, one.2.trans two.2.symm, two.1.trans two.2.symm⟩

omit good good' steady in
/-- They have been crossed equally often whenever the ant stands outside of the part. -/
theorem even_again (full : g.Good S) (full' : h.Good S) (x : Nat)
    (out : ¬(h.low + D ≤ along h.s h.t (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos ∧
      along h.s h.t (run x (start (copiesAlong S g.s g.t g.line g.width m))).pos < h.high + D)) :
    (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (h.line + D) x).length =
      (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (h.line + 4 * h.width + D) x).length := by
  have good := full.lists
  have good' := full'.lists
  obtain ⟨turned, lists⟩ := lists_kept good good' order lies fun _ => full.steady
  have count : ∀ l, (l = h.line ∨ l = h.line + 4 * h.width) → ∀ n u,
      Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u →
        (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) u).length =
          (crossingsAlong (start S) h.s h.t l n).length := by
    intro l which n u known
    rw [lists l which n u known, List.length_map]
  have even := full'.even
  unfold EvenAt at even
  obtain ⟨n₀, late⟩ := even_late good'.same
  obtain ⟨n₁, u₁, hn₁, all⟩ := good.late_matches m n₀
  have final := all (x + 1)
  -- The last moment `n` outside of the first part whose moment `u` in the new walk is not later than `x`.
  have zero : ∃ u, u ≤ x ∧
      Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) 0 u := by
    obtain ⟨u, known⟩ := good.matches_at m (n := 0) rfl
    have clock := (tally_one _ u).symm.trans (known.count fun _ _ => 1)
    exact ⟨u, by rw [clock]; exact Nat.zero_le x, known⟩
  have off : ¬g.On (run 0 (start S)).pos := by
    have := good.below
    show ¬(g.low ≤ g.s * 0 + g.t * 0 ∧ _)
    omega
  obtain ⟨n, hn, ⟨outside, u, hu, known⟩, later⟩ := last_one (P := fun n => ¬g.On (run n (start S)).pos ∧ ∃ u, u ≤ x ∧
    Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n u)
      (n₁ + (x + 1)) ⟨0, by omega, off, zero⟩
  -- The next moment outside of the first part, or a very late one.
  obtain ⟨n', ⟨less, kind⟩, first⟩ := first_one
    (P := fun i => n < i ∧ (¬g.On (run i (start S)).pos ∨ i = n₁ + (x + 1))) (i := n₁ + (x + 1)) ⟨hn, Or.inr rfl⟩
  have most : n' ≤ n₁ + (x + 1) := Nat.le_of_not_lt fun a => first _ a ⟨hn, Or.inr rfl⟩
  have next : ∃ u', x < u' ∧
      Match g.s g.t g.line g.width m (start S) (start (copiesAlong S g.s g.t g.line g.width m)) n' u' := by
    by_cases e : n' = n₁ + (x + 1)
    · rw [e]
      exact ⟨_, by omega, final⟩
    · have off : ¬g.On (run n' (start S)).pos := kind.resolve_right e
      obtain ⟨u', known'⟩ := good.matches_at m (full.even n' off)
      exact ⟨u', Nat.lt_of_not_le fun a => later n' less (by omega) ⟨off, u', a, known'⟩, known'⟩
  obtain ⟨u', hu', known'⟩ := next
  obtain ⟨J, move, here, there⟩ := good.next_step known known' less (by omega) fun ins => outside (good.strip_on ins)
  -- Between these moments the two lines are not crossed, except perhaps by the first step.
  have quiet : ∀ l, (l = h.line ∨ l = h.line + 4 * h.width) → ∀ i, n + 1 ≤ i → i ≤ n' →
      crossingsAlong (start S) h.s h.t l i = crossingsAlong (start S) h.s h.t l (n + 1) := by
    intro l which i low high
    obtain ⟨d, rfl⟩ := Nat.le.dest low
    refine list_quiet d fun j hj hd cross => ?_
    exact first j (by omega) ⟨by omega, Or.inl (off_part good good' order which j cross)⟩
  by_cases e : x = u
  · subst e
    rw [count _ (Or.inl rfl) _ _ known, count _ (Or.inr rfl) _ _ known]
    refine even n fun on => out ?_
    rw [here]
    exact (part_stays good good' lies move).1.mpr on
  have now : ∀ l, (l = h.line ∨ l = h.line + 4 * h.width) →
      (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) x).length =
        (crossingsAlong (start S) h.s h.t l (n + 1)).length := by
    intro l which
    have wide := good'.inside
    have start_ : (crossingsAlong (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D) (u + 1)).length =
        (crossingsAlong (start S) h.s h.t l (n + 1)).length := by
      have same := over_stays good good' lies move (l := l) (by omega) (by omega)
      rw [← here, ← there] at same
      rw [list_succ, list_succ, List.length_append, List.length_append, count l which n u known]
      congr 1
      by_cases c : CrossesAlong (start S) h.s h.t l n
      · rw [case_yes c, case_yes ((over_step _ _ _ _ _).mp (same.trans ((over_step _ _ _ _ _).mpr c)))]
        rfl
      · rw [case_no c, case_no fun c' => c ((over_step _ _ _ _ _).mp (same.symm.trans ((over_step _ _ _ _ _).mpr c')))]
    have one := list_length_mono (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D)
      (show u + 1 ≤ x by omega)
    have two := list_length_mono (start (copiesAlong S g.s g.t g.line g.width m)) h.s h.t (l + D)
      (show x ≤ u' by omega)
    rw [count l which n' u' known', quiet l which n' (by omega) (Nat.le_refl _)] at two
    omega
  rw [now _ (Or.inl rfl), now _ (Or.inr rfl)]
  by_cases some : ∃ i, n + 1 ≤ i ∧ i ≤ n' ∧ ¬h.On (run i (start S)).pos
  · obtain ⟨i, low, high, away⟩ := some
    rw [← quiet _ (Or.inl rfl) i low high, ← quiet _ (Or.inr rfl) i low high]
    exact even i away
  · -- The ant stays on the part of the other strip, in both walks.
    refine absurd ?_ out
    let f : Square → Square → Nat := fun _ q => if h.low + D ≤ along h.s h.t q ∧ along h.s h.t q < h.high + D then 0 else 1
    have old : tally (spread g.s g.t g.line g.width m f) (start S) n' =
        tally (spread g.s g.t g.line g.width m f) (start S) n := by
      obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt less)
      refine tally_still d fun i low high => ?_
      have on : h.On (run (i + 1) (start S)).pos :=
        Decidable.byContradiction fun a => some ⟨i + 1, by omega, by omega, a⟩
      have none : ∀ I, g.Moves m (run i (start S)).pos I →
          f (plus (jump g.s g.t I) (run i (start S)).pos) (plus (jump g.s g.t I) (run (i + 1) (start S)).pos) = 0 := by
        intro I move
        rw [plus_turn (jump _ _ _) (run (i + 1) (start S)).pos]
        exact case_yes ((part_stays good good' lies move).2.mpr on)
      unfold spread
      by_cases c : along g.s g.t (run i (start S)).pos < g.line
      · rw [case_yes c]
        have := none 0 (Or.inl ⟨c, rfl⟩)
        rwa [still, still] at this
      · rw [case_no c]
        by_cases c' : along g.s g.t (run i (start S)).pos < g.line + 4 * g.width
        · rw [case_yes c']
          refine (congrArg List.sum (List.map_congr_left (g := fun _ => 0) fun j hj => ?_)).trans (zeros _)
          exact none _ (Or.inr (Or.inl ⟨⟨by omega, c'⟩, j, List.mem_range.mp hj, rfl⟩))
        · rw [case_no c']
          exact none _ (Or.inr (Or.inr ⟨by omega, rfl⟩))
    rw [← known.count, ← known'.count] at old
    obtain ⟨d, rfl⟩ := Nat.le.dest (show u ≤ u' by omega)
    have := tally_zero d old (x - 1) (by omega) (by omega)
    rw [show x - 1 + 1 = x by omega] at this
    exact Decidable.byContradiction fun a => absurd (this.symm.trans (case_no a)) (by decide)

include steady in
/-- The other strip meets its conditions with equal lists again. -/
theorem lists_again (eq : g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D })
    (pos : 0 < h.low + D) : (g.after m h).Lists (copiesAlong S g.s g.t g.line g.width m) := by
  rw [eq]
  have wide := good'.inside
  have turn : h.line + D + 4 * (h.width : Int) = h.line + 4 * h.width + D := by omega
  refine ⟨good'.signs, pos, ?_, fun y' hy' on => ?_, ?_⟩
  · show h.low + D ≤ h.line + D ∧ h.line + D + 4 * (h.width : Int) ≤ h.high + D
    omega
  · rw [← varied_one S g.toBand m] at hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    have move := place_move good.empty m hy
    have away := good'.free y hy
    have pos := good'.below
    have one := sees good.fits move ⟨Int.le_refl 0, by omega⟩ (y := y) ⟨by omega, by omega⟩ good'.signs pos
      (lies_near (lies _ (Int.le_refl _) (by omega)))
    have two := sees good.fits move ⟨Int.le_refl 0, by omega⟩ (y := y) ⟨by omega, by omega⟩ good'.signs
      (show 0 < h.high by omega) (lies_near (lies _ (by omega) (Int.le_refl _)))
    unfold Gap.On at on away
    unfold place place at on
    simp only at on
    omega
  · show SameListAlong _ h.s h.t (h.line + D) (h.line + D + 4 * (h.width : Int))
    rw [turn]
    exact same_again good good' order lies steady

omit good good' steady in
/-- And all its conditions. -/
theorem good_again (full : g.Good S) (full' : h.Good S)
    (eq : g.after m h = { h with line := h.line + D, low := h.low + D, high := h.high + D })
    (pos : 0 < h.low + D) : (g.after m h).Good (copiesAlong S g.s g.t g.line g.width m) := by
  have some := lists_again full.lists full'.lists order lies (fun _ => full.steady) eq pos
  refine ⟨some.signs, some.below, some.inside, some.free, some.same, fun x out => ?_⟩
  rw [eq] at out ⊢
  show (crossingsAlong _ h.s h.t (h.line + D) x).length = (crossingsAlong _ h.s h.t (h.line + D + 4 * (h.width : Int)) x).length
  rw [show h.line + D + 4 * (h.width : Int) = h.line + 4 * h.width + D by omega]
  exact even_again order lies full full' x out

end change

/-- By how much another part moves. -/
theorem Gap.shift_of {S : List Square} {g h : Gap} (good : g.Lists S) (good' : h.Lists S) (order : Gap.Before S g h)
    {m : Nat} {D : Int} (lies : ∀ l, h.low ≤ l → l ≤ h.high → Lies g.toBand m 1 h.s h.t l D) :
    ((h.s = g.s ∧ h.t = g.t) ∧
        ((g.high < h.low ∧ D = 4 * (((m : Int) - 1) * g.width)) ∨ (h.high < g.low ∧ D = 0))) ∨
      (¬(h.s = g.s ∧ h.t = g.t) ∧ D = 0) := by
  have wide := good'.inside
  have wideg := good.inside
  have here := lies h.low (Int.le_refl _) (by omega)
  have signs := good.signs
  unfold Lies at here
  by_cases c : h.s = g.s ∧ h.t = g.t
  · refine Or.inl ⟨c, ?_⟩
    have side := order.1 c.1 c.2
    rcases here with ⟨_, _, a, d⟩ | ⟨_, _, a, d⟩ | ⟨a, _, _⟩ | ⟨a, _⟩
    · exact Or.inl ⟨by omega, d⟩
    · exact Or.inr ⟨by omega, d⟩
    · omega
    · rw [c.1, c.2] at a
      rcases signs.1 with x | x <;> rcases signs.2 with y | y <;> rw [x, y] at a <;> exact absurd a (by decide)
  · refine Or.inr ⟨c, ?_⟩
    rcases here with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, _, d⟩ | ⟨_, d⟩
    · exact absurd ⟨a, b⟩ c
    · exact absurd ⟨a, b⟩ c
    · exact d
    · exact d

/-- The conditions on two later strips survive the change of the first one. -/
theorem before_again {S : List Square} {g h k : Gap} (good : g.Lists S) (goodh : h.Lists S) (goodk : k.Lists S)
    (gh : Gap.Before S g h) (gk : Gap.Before S g k) (hk : Gap.Before S h k) (m : Nat) :
    Gap.Before (copiesAlong S g.s g.t g.line g.width m) (g.after m h) (g.after m k) := by
  obtain ⟨D, eq, _, lies⟩ := Gap.after_moves good goodh gh m
  obtain ⟨E, eq', _, lies'⟩ := Gap.after_moves good goodk gk m
  have wideh := goodh.inside
  have widek := goodk.inside
  rw [eq, eq']
  refine ⟨fun es et => ?_, fun other x cross on => ?_⟩
  · simp only at es et ⊢
    have apart := hk.1 es et
    have wideg := good.inside
    have wide : ((m : Int) - 1) * g.width = (m : Int) * g.width - g.width := by rw [Int.sub_mul, Int.one_mul]
    have top : 0 ≤ (m : Int) * g.width := Int.mul_nonneg (by omega) (by omega)
    have one := Gap.shift_of good goodh gh lies
    have two := Gap.shift_of good goodk gk lies'
    rw [es, et] at two
    rw [wide] at one two
    clear lies lies' eq eq' wide
    generalize (m : Int) * g.width = M at *
    rcases one with ⟨same, one⟩ | ⟨other, rfl⟩
    · rcases two with ⟨_, two⟩ | ⟨other, _⟩
      · clear hk gh gk
        omega
      · exact absurd same other
    · rcases two with ⟨same, _⟩ | ⟨_, rfl⟩
      · exact absurd same other
      · omega
  · simp only at other
    obtain ⟨i, J, move, here, there⟩ := good.copy_step m x
    unfold Gap.On at on
    simp only at on
    rw [here] at on
    have onh := (part_stays good goodh lies move).1.mp on
    have back : ∀ l, k.low ≤ l → l ≤ k.high →
        CrossesAlong (start (copiesAlong S g.s g.t g.line g.width m)) k.s k.t (l + E) x →
          CrossesAlong (start S) k.s k.t l i := by
      intro l low high c
      have same := over_stays good goodk lies' move low high
      rw [← here, ← there] at same
      exact (over_step _ _ _ _ _).mp (same.symm.trans ((over_step _ _ _ _ _).mpr c))
    refine hk.2 other i ?_ onh
    unfold Gap.Crossed at cross ⊢
    simp only at cross
    rcases cross with c | c
    · exact Or.inl (back _ (by omega) (by omega) c)
    · refine Or.inr (back _ (by omega) (by omega) ?_)
      rwa [show k.line + 4 * (k.width : Int) + E = k.line + E + 4 * k.width by omega]

theorem band_after (g : Gap) (m : Nat) (h : Gap) : (g.after m h).toBand = g.toBand.after m h.toBand := by
  unfold Gap.after Band.after
  split <;> rfl

/-! ## The theorems -/

public section

theorem Gap.good_of_numbers (g : Gap) (S : List Square) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (below : 0 < g.low) (inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high) (free : ∀ y ∈ S, ¬g.On y)
    (same : SameListAlong (start S) g.s g.t g.line (g.line + 4 * g.width))
    (numbers : SameNumbers (start S) g.s g.t g.line (g.line + 4 * g.width) fun n =>
      visitsBy (start S) g.s g.t g.low g.high (n + 1)) : g.Good S :=
  ⟨signs, below, inside, free, same, fun n out =>
    even_of_visit_numbers _ g.s g.t signs.1 signs.2 g.line g.width g.low g.high inside.1 inside.2 numbers n out⟩

/-- **One strip is split off.** If the walk from `S` decides the start with `m` copies of the first strip, and the walk from
that start decides the remaining strips, at the places where they are then, the walk from `S` decides the whole list.
Nothing is asked about the reasons. -/
theorem decides_cons (S : List Square) (b : Band) (m : Nat) (L : List (Band × Nat)) (fits : b.Fits)
    (free : EmptyAlong S b.s b.t b.line b.width) (others : ∀ c ∈ L, c.1.Fits ∧ b.Disjoint c.1)
    (first : Decides S [(b, m)])
    (rest : Decides (copiesAlong S b.s b.t b.line b.width m) (L.map fun c => (b.after m c.1, c.2))) :
    Decides S ((b, m) :: L) := by
  unfold Decides at first rest ⊢
  rw [varied_one] at first
  rw [varied_cons fits free m others]
  refine ⟨rest.1.trans first.1, fun z' => ?_⟩
  rw [rest.2]
  constructor
  · rintro ⟨y, new', copy'⟩
    obtain ⟨z, new, _, J, e, move, rfl⟩ := (first.2 y).mp new'
    cases e
    obtain ⟨x, copy, rfl⟩ := (copy_after fits move L others z').mp copy'
    exact ⟨z, new, x, J, copy, move, rfl⟩
  · rintro ⟨z, new, x, J, copy, move, rfl⟩
    exact ⟨_, (first.2 _).mpr ⟨z, new, z, J, rfl, move, rfl⟩, (copy_after fits move L others _).mpr ⟨x, copy, rfl⟩⟩

/-- One strip with equal lists. For the new squares its two lines must have been crossed equally often at the first visit
to the square of `S` that is visited last. -/
theorem decides_lists (S : List Square) (g : Gap) (good : g.Lists S)
    (last : ∀ N, Complete S N → EvenAt (start S) g.s g.t g.line g.width N) (m : Nat) : Decides S [(g.toBand, m)] := by
  have empty := good.empty
  obtain ⟨hs, ht, below⟩ := good.fits
  unfold Decides
  rw [varied_one]
  refine ⟨strip_along S g.s g.t hs ht g.line g.width below empty good.same m, fun z' => ?_⟩
  have copies : ∀ z, CopyIn [(g.toBand, m)] z z' ↔ CopyOf g.s g.t g.line g.width m z z' := by
    intro z
    rw [copy_move]
    constructor
    · rintro ⟨_, J, e, move, rfl⟩
      cases e
      exact ⟨J, move, plus_turn _ _⟩
    · rintro ⟨J, move, rfl⟩
      exact ⟨z, J, rfl, move, plus_turn _ _⟩
  simp only [copies]
  by_cases all : ∀ y ∈ S, ∃ n, (run n (start S)).pos = y
  · obtain ⟨N, all⟩ := complete_exists all
    exact (fresh S g.s g.t hs ht g.line g.width below empty good.same N all
      (last N all) m).2 z'
  · -- If a square of the start is not visited, there are no new squares in both walks.
    obtain ⟨y, hy, never⟩ : ∃ y ∈ S, ¬∃ n, (run n (start S)).pos = y :=
      Classical.byContradiction fun h => all fun y hy => Classical.byContradiction fun g => h ⟨y, hy, g⟩
    constructor
    · rintro ⟨_, n, _, old⟩
      have copy : CopyOf g.s g.t g.line g.width m y (shiftAlong g.s g.t g.line (((m : Int) - 1) * g.width) y) :=
        Or.inl ⟨empty y hy, rfl⟩
      obtain ⟨i, _, first⟩ := old _ ((mem_copies empty m _).mpr ⟨y, hy, copy⟩)
      obtain ⟨z, copy', seen⟩ := (visited_copies hs ht below empty good.same m _).mp ⟨i, first.1⟩
      exact absurd (CopyOf.unique hs ht copy copy' ▸ seen) never
    · rintro ⟨z, ⟨_, n, _, old⟩, _⟩
      obtain ⟨i, _, first⟩ := old y hy
      exact absurd ⟨i, first.1⟩ never

/-- At the first visit to the square that is visited last the ant is not on the part. -/
theorem Gap.Lists.off_last {S : List Square} {g : Gap} (good : g.Lists S) {N : Nat} (all : Complete S N) :
    ¬g.On (run N (start S)).pos := by
  intro on
  cases N with
  | zero =>
    have := good.below
    have zero : along g.s g.t (run 0 (start S)).pos = 0 := by show g.s * 0 + g.t * 0 = 0; omega
    unfold Gap.On at on
    omega
  | succ N =>
    obtain ⟨y, hy, never⟩ := all.2 N (Nat.lt_succ_self N)
    obtain ⟨i, hi, e⟩ := all.1 y hy
    have : i = N + 1 := by
      have : ¬i ≤ N := fun h => never i h e
      omega
    rw [← this, e] at on
    exact good.free y hy on

/-- One strip with its conditions. -/
theorem decides_one (S : List Square) (g : Gap) (good : g.Good S) (m : Nat) : Decides S [(g.toBand, m)] :=
  decides_lists S g good.lists (fun N all => good.even N (good.lists.off_last all)) m

/-- **The conditions survive a change.** After the first strip has got `m` copies, the remaining strips meet them again,
in the new walk and at their new places. -/
theorem Plan.next (S : List Square) (g : Gap) (gs : List Gap) (plan : Plan S (g :: gs)) (m : Nat) :
    Plan (copiesAlong S g.s g.t g.line g.width m) (gs.map (g.after m)) := by
  have good := plan.good g List.mem_cons_self
  have rest : ∀ h ∈ gs, h.Good S := fun h hh => plan.good h (List.mem_cons_of_mem _ hh)
  have rest' : ∀ h ∈ gs, h.Lists S := fun h hh => (rest h hh).lists
  obtain ⟨before, order⟩ := List.pairwise_cons.mp plan.order
  refine ⟨fun h' hh' => ?_, ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
    obtain ⟨D, eq, pos, lies⟩ := Gap.after_moves good.lists (rest' h hh) (before h hh) m
    exact good_again (before h hh) lies good (rest h hh) eq pos
  · rw [List.pairwise_map]
    exact order.imp_of_mem fun ha hb hab =>
      before_again good.lists (rest' _ ha) (rest' _ hb) (before _ ha) (before _ hb) hab m

/-- **Any number of strips.** One walk decides all numbers of copies of all strips. -/
theorem many (S : List Square) (gs : List Gap) (plan : Plan S gs) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Decides S L := by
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
    exact ⟨Iff.rfl, fun z' => ⟨fun h => ⟨z', h, rfl⟩, fun ⟨z, h, e⟩ => by rw [show z' = z from e]; exact h⟩⟩
  | succ r ih =>
    match L, gs, size, which with
    | (b, m) :: L, [], _, which => exact absurd which (by simp)
    | (b, m) :: L, g :: gs, size, which =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at which
      obtain ⟨e, which⟩ := which
      simp only at e
      subst e
      have good := plan.good g List.mem_cons_self
      obtain ⟨before, _⟩ := List.pairwise_cons.mp plan.order
      refine decides_cons S g.toBand m L good.lists.fits good.lists.empty (fun c hc => ?_) (decides_one S g good m) ?_
      · have : c.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hc
        obtain ⟨h, hh, e⟩ := List.mem_map.mp this
        have good' := plan.good h (List.mem_cons_of_mem _ hh)
        rw [← e]
        refine ⟨good'.lists.fits, fun es et => ?_⟩
        have := (before h hh).1 es et
        have := good.inside
        have := good'.inside
        omega
      · refine ih _ _ (Plan.next S g gs plan m) _ ?_ (by rw [List.length_map]; exact Nat.succ.inj size)
        rw [List.map_map, List.map_map]
        have one : L.map (Prod.fst ∘ fun c : Band × Nat => (g.toBand.after m c.1, c.2)) =
            (L.map Prod.fst).map (g.toBand.after m) := by
          rw [List.map_map]
          rfl
        rw [one, which, List.map_map]
        exact List.map_congr_left fun h _ => (band_after g m h).symm

/-! ## The children of a family -/

/-- `L'` is `L` after a new square `z`: each strip that contains `z` is replaced by two, one that ends below `z` and one that
begins above it. For the start with `z` only the place of the line among the squares matters, so the two lines are put
next to `z`; `i + l + 1` copies of the strip become `i + 1` and `l + 1` copies. -/
inductive SplitAt (z : Square) : List (Band × Nat) → List (Band × Nat) → Prop where
  | nil : SplitAt z [] []
  | keep {b : Band} {m : Nat} {L L' : List (Band × Nat)} (out : ¬b.In z) (rest : SplitAt z L L') :
      SplitAt z ((b, m) :: L) ((b, m) :: L')
  | cut {b : Band} {i l : Nat} {L L' : List (Band × Nat)} (ins : b.In z) (rest : SplitAt z L L') :
      SplitAt z ((b, i + l + 1) :: L)
        (({ b with line := along b.s b.t z }, i + 1) :: ({ b with line := along b.s b.t z + 1 }, l + 1) :: L')

/-- **The children.** A changed start with a copy `z'` of `z` is the start `S` with `z`, changed by the split list. -/
theorem split_child (S : List Square) (z z' : Square) (L : List (Band × Nat))
    (free : ∀ c ∈ L, EmptyAlong S c.1.s c.1.t c.1.line c.1.width) (copy : CopyIn L z z') :
    ∃ L', SplitAt z L L' ∧ varied S L ++ [z'] = varied (S ++ [z]) L' := by
  suffices ∃ L', SplitAt z L L' ∧ (∀ y ∈ S, place L' y = place L y) ∧ place L' z = z' by
    obtain ⟨L', split, old, new⟩ := this
    refine ⟨L', split, ?_⟩
    unfold varied
    rw [List.map_append, List.map_cons, List.map_nil, new, List.map_congr_left old]
  induction L generalizing z' with
  | nil => exact ⟨[], .nil, fun _ _ => rfl, Eq.symm copy⟩
  | cons c L ih =>
    obtain ⟨b, m⟩ := c
    obtain ⟨x, J, copy, move, rfl⟩ := copy
    obtain ⟨L', split, old, new⟩ := ih x (fun d hd => free d (List.mem_cons_of_mem _ hd)) copy
    have empty := free (b, m) List.mem_cons_self
    simp only at empty
    rcases move with ⟨h, rfl⟩ | ⟨ins, j, hj, rfl⟩ | ⟨h, rfl⟩
    · refine ⟨(b, m) :: L', .keep (fun g => by unfold Band.In InStrip at g; omega) split, fun y hy => ?_, ?_⟩
      · rw [place, place, old y hy]
      · rw [place, new, case_no (by omega)]
    · obtain ⟨l, rfl⟩ : ∃ l, m = j + l + 1 := ⟨m - j - 1, by omega⟩
      refine ⟨_, .cut ins split, fun y hy => ?_, ?_⟩
      · have out := empty y hy
        unfold Band.In InStrip at ins
        rw [place, place, place, old y hy]
        simp only
        by_cases h : b.line ≤ along b.s b.t y
        · rw [case_yes (by omega), case_yes (by omega), case_yes h, plus_assoc]
          congr 1
          rw [periods_jump, periods_jump, periods_jump]
          have : ∀ I K, plus (jump b.s b.t I) (jump b.s b.t K) = jump b.s b.t (I + K) := by
            intro I K
            unfold plus jump
            simp only [Int.mul_add]
          rw [this, ← Int.add_mul]
          congr 2
          omega
        · rw [case_no (by omega), case_no (by omega), case_no h, periods_none]
      · rw [place, place, new]
        simp only
        rw [case_no (by omega), case_yes (Int.le_refl _), periods_none]
        congr 3
        omega
    · refine ⟨(b, m) :: L', .keep (fun g => by unfold Band.In InStrip at g; omega) split, fun y hy => ?_, ?_⟩
      · rw [place, place, old y hy]
      · rw [place, new, case_yes (by omega)]

/-- Only the place of the lines among the squares of the start matters. So a strip may be put at any other place of
the same gap. -/
theorem varied_lines (S : List Square) (L : List (Band × Nat)) (f : Band → Band)
    (same : ∀ c ∈ L, (f c.1).s = c.1.s ∧ (f c.1).t = c.1.t ∧ (f c.1).width = c.1.width ∧
      ∀ y ∈ S, (f c.1).line ≤ along c.1.s c.1.t y ↔ c.1.line ≤ along c.1.s c.1.t y) :
    varied S (L.map fun c => (f c.1, c.2)) = varied S L := by
  unfold varied
  refine List.map_congr_left fun y hy => ?_
  induction L with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨es, et, ew, line⟩ := same c List.mem_cons_self
    have line := line y hy
    rw [List.map_cons]
    unfold place
    rw [ih fun d hd => same d (List.mem_cons_of_mem _ hd), es, et, ew]
    simp only [line]

/-- **The rule for the next squares.** If the walk from `S` decides the changed start, each new square of it gives the start
`S` with one new square `z` of `S`, changed by the split list. -/
theorem children (S : List Square) (L : List (Band × Nat)) (decides : Decides S L)
    (free : ∀ c ∈ L, EmptyAlong S c.1.s c.1.t c.1.line c.1.width) (z' : Square) (new : New (varied S L) z') :
    ∃ z L', New S z ∧ SplitAt z L L' ∧ varied S L ++ [z'] = varied (S ++ [z]) L' := by
  obtain ⟨z, new, copy⟩ := (decides.2 z').mp new
  obtain ⟨L', split, e⟩ := split_child S z z' L free copy
  exact ⟨z, L', new, split, e⟩

end

end AntSurgery
