module

public import AntSurgery.Defs
public import AntSurgery.Walk

/-!
# One period of the highway

The 104 turns of the highway, and the two facts on them that the end of a walk needs: the ant never
falls back by more than 9 values along the axis of its shift, and a square that is read again was read
at most 116 steps before. Both are checked on one period, for each of the four headings.
-/

@[expose] public section

namespace AntSurgery.Trail

open Walk

/-- The 104 colours of one period, the first one in the lowest binary digit; 1 is black. -/
def word : Nat := 8650975488601554609242556996365

/-- The colour that the ant reads in step `i` of the highway. -/
def colour (i : Nat) : Bool := word.testBit (i % 104)

/-- One step along the word: a square and a heading become the next ones. -/
def next (c : Square × Fin 4) (b : Bool) : Square × Fin 4 :=
  (plus c.1 (unit (turn b c.2)), turn b c.2)

/-- The trail of the highway, from the square `(0, 0)` and with the heading `h` at the beginning of a
period. -/
def trail (h : Fin 4) : Nat → Square × Fin 4
  | 0 => ((0, 0), h)
  | n + 1 => next (trail h n) (colour n)

/-- The way of one period. -/
def drift : Fin 4 → Square
  | 0 => (-2, 2)
  | 1 => (2, 2)
  | 2 => (2, -2)
  | 3 => (-2, -2)

/-- Twice the value along the axis of the shift. It grows by 8 in every period. -/
def level (h : Fin 4) (z : Square) : Int := (drift h).1 * z.1 + (drift h).2 * z.2

/-! ## The check -/

/-- Looks for the square `z`, which is read with the colour `b`, in the list of the earlier squares, the
last one first. It must be found after at most 116 entries and with the other colour, or not at all,
and then it must be white. -/
def look (z : Square) (b : Bool) : Nat → List (Square × Bool) → Bool
  | _, [] => !b
  | age, e :: L => if e.1 = z then decide (age ≤ 116) && (b == !e.2) else look z b (age + 1) L

/-- Walks along the word, writes the list and looks up every square from step 312 on. -/
def colours : Nat → Nat → Square × Fin 4 → List (Square × Bool) → Bool
  | 0, _, _, _ => true
  | n + 1, i, c, L => (decide (i < 312) || look c.1 (colour i) 1 L) &&
      colours n (i + 1) (next c (colour i)) ((c.1, colour i) :: L)

/-- Walks along the word; the level must never be more than 18 below the highest one so far, `m`. -/
def levels (h : Fin 4) : Nat → Nat → Square × Fin 4 → Int → Bool
  | 0, _, _, _ => true
  | n + 1, i, c, m => decide (m ≤ level h c.1 + 18) &&
      levels h n (i + 1) (next c (colour i)) (max m (level h c.1))

theorem colours_checked : ∀ h : Fin 4, colours 416 0 ((0, 0), h) [] = true := by decide +kernel

theorem levels_checked : ∀ h : Fin 4, levels h 208 0 ((0, 0), h) 0 = true := by decide +kernel

theorem drift_checked : ∀ h : Fin 4, trail h 104 = (drift h, h) := by decide +kernel

/-! ## What the check says -/

/-- The list that the check has written before step `n`. -/
def past (h : Fin 4) : Nat → List (Square × Bool)
  | 0 => []
  | n + 1 => ((trail h n).1, colour n) :: past h n

theorem look_past (h : Fin 4) (z : Square) (b : Bool) (n age : Nat) (ok : look z b age (past h n) = true) :
    (∃ k, k < n ∧ n + age ≤ k + 117 ∧ (trail h k).1 = z ∧ (∀ l, k < l → l < n → (trail h l).1 ≠ z) ∧
        b = !colour k) ∨
      ((∀ l, l < n → (trail h l).1 ≠ z) ∧ b = false) := by
  induction n generalizing age with
  | zero =>
    refine Or.inr ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simpa [past, look] using ok
  | succ n ih =>
    by_cases here : (trail h n).1 = z
    · simp only [past, look, here, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      exact Or.inl ⟨n, Nat.lt_succ_self n, by omega, here, fun l h1 h2 => by omega, ok.2⟩
    · simp only [past, look, here, ite_false] at ok
      rcases ih (age + 1) ok with ⟨k, hk, near, same, none, col⟩ | ⟨none, col⟩
      · refine Or.inl ⟨k, by omega, by omega, same, fun l h1 h2 => ?_, col⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with g | g
        · exact none l h1 g
        · rw [g]; exact here
      · refine Or.inr ⟨fun l h2 => ?_, col⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with g | g
        · exact none l g
        · rw [g]; exact here

theorem colours_past (h : Fin 4) (n i : Nat) (ok : colours n i (trail h i) (past h i) = true) (m : Nat)
    (hi : i ≤ m) (hm : m < i + n) (late : 312 ≤ m) :
    look (trail h m).1 (colour m) 1 (past h m) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [colours, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases Nat.lt_or_eq_of_le hi with g | g
    · exact ih (i + 1) ok.2 g (by omega)
    · subst g
      exact ok.1.resolve_left (by omega)

theorem levels_past (h : Fin 4) (n i : Nat) (m : Int) (ok : levels h n i (trail h i) m = true) :
    (∀ j, i ≤ j → j < i + n → m ≤ level h (trail h j).1 + 18) ∧
      ∀ k j, i ≤ k → k ≤ j → j < i + n → level h (trail h k).1 ≤ level h (trail h j).1 + 18 := by
  induction n generalizing i m with
  | zero => exact ⟨fun j h1 h2 => by omega, fun k j h1 h2 h3 => by omega⟩
  | succ n ih =>
    simp only [levels, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨high, all⟩ := ih (i + 1) _ ok.2
    constructor
    · intro j h1 h2
      rcases Nat.lt_or_eq_of_le h1 with g | g
      · have := high j g (by omega)
        omega
      · rw [← g]; exact ok.1
    · intro k j h1 h2 h3
      rcases Nat.lt_or_eq_of_le h1 with g | g
      · exact all k j g h2 (by omega)
      · subst g
        rcases Nat.lt_or_eq_of_le h2 with g | g
        · have := high j g (by omega)
          omega
        · rw [g]; omega

/-! ## All periods -/

theorem colour_add (n : Nat) : colour (n + 104) = colour n := by
  unfold colour
  rw [Nat.add_mod_right]

theorem trail_succ (h : Fin 4) (n : Nat) : trail h (n + 1) = next (trail h n) (colour n) := rfl

theorem trail_add (h : Fin 4) (n : Nat) :
    trail h (n + 104) = (plus (trail h n).1 (drift h), (trail h n).2) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, drift_checked]
    simp only [trail, plus, Int.zero_add]
  | succ n ih =>
    have : n + 1 + 104 = (n + 104) + 1 := by omega
    rw [this, trail_succ h (n + 104), trail_succ h n, ih, colour_add]
    unfold next plus
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> omega

theorem level_plus (h : Fin 4) (z v : Square) : level h (plus z v) = level h z + level h v := by
  unfold level plus
  simp only [Int.mul_add]
  omega

theorem level_drift : ∀ h : Fin 4, level h (drift h) = 8 := by decide

theorem level_add (h : Fin 4) (n : Nat) : level h (trail h (n + 104)).1 = level h (trail h n).1 + 8 := by
  rw [trail_add, level_plus, level_drift]

/-- **The first fact.** The ant never falls back by more than 9 values, which are 18 levels. -/
theorem falls (h : Fin 4) (j i : Nat) (le : i ≤ j) : level h (trail h i).1 ≤ level h (trail h j).1 + 18 := by
  induction j using Nat.strongRecOn generalizing i with
  | _ j ih =>
    by_cases far : 104 ≤ i
    · have := ih (j - 104) (by omega) (i - 104) (by omega)
      have a := level_add h (j - 104)
      have b := level_add h (i - 104)
      rw [show j - 104 + 104 = j by omega] at a
      rw [show i - 104 + 104 = i by omega] at b
      omega
    · by_cases wide : i + 104 ≤ j
      · have := ih (j - 104) (by omega) i (by omega)
        have a := level_add h (j - 104)
        rw [show j - 104 + 104 = j by omega] at a
        omega
      · exact (levels_past h 208 0 0 (levels_checked h)).2 i j (Nat.zero_le _) le (by omega)

/-- **The second fact.** From step 312 on, a square that the ant reads was read before at most 116
steps ago and then had the other colour, or it was not read in the last 312 steps and is white. -/
theorem again (h : Fin 4) (m : Nat) (late : 312 ≤ m) :
    (∃ k, k < m ∧ m ≤ k + 116 ∧ (trail h k).1 = (trail h m).1 ∧
        (∀ l, k < l → l < m → (trail h l).1 ≠ (trail h m).1) ∧ colour m = !colour k) ∨
      ((∀ l, l < m → m ≤ l + 312 → (trail h l).1 ≠ (trail h m).1) ∧ colour m = false) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases first : m < 416
    · have ok := colours_past h 416 0 (colours_checked h) m (Nat.zero_le _) (by omega) late
      rcases look_past h _ _ m 1 ok with ⟨k, hk, near, same, none, col⟩ | ⟨none, col⟩
      · exact Or.inl ⟨k, hk, by omega, same, none, col⟩
      · exact Or.inr ⟨fun l hl _ => none l hl, col⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 104 := ⟨m - 104, by omega⟩
      have move : ∀ l, (trail h (l + 104)).1 = (trail h (n + 104)).1 ↔ (trail h l).1 = (trail h n).1 := by
        intro l
        rw [trail_add, trail_add]
        unfold plus
        constructor
        · intro e
          have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          exact Prod.ext (by omega) (by omega)
        · intro e
          simp only [e]
      rcases ih n (by omega) (by omega) with ⟨k, hk, near, same, none, col⟩ | ⟨none, col⟩
      · refine Or.inl ⟨k + 104, by omega, by omega, (move k).mpr same, fun l h1 h2 => ?_, ?_⟩
        · have := none (l - 104) (by omega) (by omega)
          rwa [Ne, ← move, show l - 104 + 104 = l by omega] at this
        · rw [colour_add, colour_add, col]
      · refine Or.inr ⟨fun l h1 h2 => ?_, by rw [colour_add, col]⟩
        have := none (l - 104) (by omega) (by omega)
        rwa [Ne, ← move, show l - 104 + 104 = l by omega] at this

/-- Squares that the ant reads at least 312 steps apart are different. -/
theorem apart (h : Fin 4) (l m : Nat) (far : l + 312 ≤ m) : (trail h l).1 ≠ (trail h m).1 := by
  intro same
  have := falls h (m - 312) l (by omega)
  have a := level_add h (m - 312)
  have b := level_add h (m - 312 + 104)
  have c := level_add h (m - 312 + 104 + 104)
  rw [show m - 312 + 104 + 104 + 104 = m by omega] at c
  rw [same] at this
  omega

/-- For every phase and every heading there is a trail that has this heading at this phase. -/
theorem trail_dir (p : Nat) (d : Fin 4) : ∃ h, (trail h p).2 = d := by
  induction p generalizing d with
  | zero => exact ⟨d, rfl⟩
  | succ p ih =>
    have back : ∀ (b : Bool) (d : Fin 4), ∃ c, turn b c = d := by decide
    obtain ⟨c, hc⟩ := back (colour p) d
    obtain ⟨h, hh⟩ := ih c
    exact ⟨h, by rw [trail_succ, next, hh]; exact hc⟩

end AntSurgery.Trail
