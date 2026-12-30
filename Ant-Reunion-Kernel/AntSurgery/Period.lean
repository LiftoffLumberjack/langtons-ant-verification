module

public import AntSurgery.Defs
public import AntSurgery.Trail
import AntSurgery.Walk

/-!
# The empty grid

From step 9,977 on the ant on the empty grid repeats 104 turns for ever, moved by `(-2, -2)`. The kernel
computes the first 10,705 steps once, with the grid in one natural number. After these steps the ant is
more than 9 values further out than everything that it had visited before step 9,977, and the facts on
one period do the rest.
-/

namespace AntSurgery

open Walk Trail

/-! ## A walk that has the turns of the highway -/

public section

/-- As long as the colours are those of the highway, the ant goes along the trail. -/
theorem follow (a : World) (T p n : Nat) (h : Fin 4) (head : (trail h p).2 = (run T a).dir)
    (turns : ∀ i, i < n → reads a (T + i) = colour (p + i)) (i : Nat) (le : i ≤ n) :
    (run (T + i) a).pos.1 = (run T a).pos.1 + ((trail h (p + i)).1.1 - (trail h p).1.1) ∧
      (run (T + i) a).pos.2 = (run T a).pos.2 + ((trail h (p + i)).1.2 - (trail h p).1.2) ∧
        (run (T + i) a).dir = (trail h (p + i)).2 := by
  induction i with
  | zero => exact ⟨by rw [Nat.add_zero, Nat.add_zero]; omega, by rw [Nat.add_zero, Nat.add_zero]; omega, head.symm⟩
  | succ i ih =>
    obtain ⟨x, y, d⟩ := ih (Nat.le_of_succ_le le)
    have dirs : (run (T + (i + 1)) a).dir = (trail h (p + (i + 1))).2 := by
      rw [← Nat.add_assoc, ← Nat.add_assoc, dir_succ, trail_succ, turns i le, d]
      rfl
    have move : (trail h (p + (i + 1))).1 = plus (trail h (p + i)).1 (unit (trail h (p + (i + 1))).2) := rfl
    refine ⟨?_, ?_, dirs⟩
    · rw [move, ← dirs, ← Nat.add_assoc T, pos_succ]
      unfold plus
      simp only
      omega
    · rw [move, ← dirs, ← Nat.add_assoc T, pos_succ]
      unfold plus
      simp only
      omega

/-- If the ant has the turns of the highway in the steps `T, …, T + L - 1`, for at least three periods,
and is then more than 9 values (18 levels) ahead of each square visited before `T` and each initial
black square not visited before `T + L`, the turns continue for ever. -/
theorem stays_unseen (S : List Square) (T p L : Nat) (h : Fin 4) (long : 312 ≤ L)
    (head : (trail h p).2 = (run T (start S)).dir)
    (turns : ∀ i, i < L → reads (start S) (T + i) = colour (p + i))
    (old : ∀ z ∈ S, (∀ n, n < T + L → (run n (start S)).pos ≠ z) →
      level h z + 18 < level h (run (T + L) (start S)).pos)
    (seen : ∀ n, n < T → level h (run n (start S)).pos + 18 < level h (run (T + L) (start S)).pos) (i : Nat) :
    reads (start S) (T + i) = colour (p + i) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases early : i < L
    · exact turns i early
    have way := follow (start S) T p i h head ih
    -- The same differences of squares and of levels, in the walk and on the trail.
    have same : ∀ j k, j ≤ i → k ≤ i → ((run (T + j) (start S)).pos = (run (T + k) (start S)).pos ↔
        (trail h (p + j)).1 = (trail h (p + k)).1) := by
      intro j k hj hk
      have a := way j hj
      have b := way k hk
      rw [Prod.ext_iff, Prod.ext_iff]
      omega
    have height : ∀ j, j ≤ i → level h (run (T + j) (start S)).pos =
        level h (run T (start S)).pos + (level h (trail h (p + j)).1 - level h (trail h p).1) := by
      intro j hj
      have a := way j hj
      unfold level
      rw [a.1, a.2.1]
      simp only [Int.mul_add, Int.mul_sub]
      omega
    have out : level h (run (T + L) (start S)).pos ≤ level h (run (T + i) (start S)).pos + 18 := by
      have := falls h (p + i) (p + L) (by omega)
      rw [height L (by omega), height i (Nat.le_refl _)]
      omega
    rcases again h (p + i) (by omega) with ⟨k, hk, near, sq, none, col⟩ | ⟨none, col⟩
    · -- The square was read at most 116 steps ago.
      obtain ⟨j, rfl⟩ : ∃ j, k = p + j := ⟨k - p, by omega⟩
      rw [col, ← ih j (by omega)]
      refine read_again _ _ _ (by omega) ((same j i (by omega) (Nat.le_refl _)).mpr sq) fun m h1 h2 => ?_
      obtain ⟨l, rfl⟩ : ∃ l, m = T + l := ⟨m - T, by omega⟩
      rw [Ne, same l i (by omega) (Nat.le_refl _)]
      exact none _ (by omega) (by omega)
    · -- The square is new and white.
      have fresh : ∀ m, m < T + i →
          (run m (start S)).pos ≠ (run (T + i) (start S)).pos := by
        intro m hm e
        by_cases before : m < T
        · have := seen m before
          rw [e] at this
          omega
        · obtain ⟨l, rfl⟩ : ∃ l, m = T + l := ⟨m - T, by omega⟩
          rw [same l i (by omega) (Nat.le_refl _)] at e
          by_cases window : p + i ≤ p + l + 312
          · exact none _ (by omega) window e
          · exact apart h _ _ (by omega) e
      rw [col, read_new _ _ fresh]
      apply decide_eq_false
      intro black
      have low := old _ black (fun n hn => fresh n (by omega))
      omega

/-- Compatibility for callers whose bound already includes all initial marks. -/
theorem stays (S : List Square) (T p L : Nat) (h : Fin 4) (long : 312 ≤ L)
    (head : (trail h p).2 = (run T (start S)).dir)
    (turns : ∀ i, i < L → reads (start S) (T + i) = colour (p + i))
    (old : ∀ z ∈ S, level h z + 18 < level h (run (T + L) (start S)).pos)
    (seen : ∀ n, n < T → level h (run n (start S)).pos + 18 < level h (run (T + L) (start S)).pos) (i : Nat) :
    reads (start S) (T + i) = colour (p + i) :=
  stays_unseen S T p L h long head turns (fun z hz _ => old z hz) seen i

end

/-! ## The first steps on the empty grid

The grid is one number: the square `(x - 64, y - 32)` is the binary digit `128 y + x`. -/

/-- The digit of a square. -/
def digit (x y : Nat) : Nat := Nat.add (Nat.mul 128 y) x

/-- The colour of a digit. -/
def dark (g k : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight g k)) 1

/-- The grid with the other colour at one digit. -/
def flipped (g k : Nat) : Nat := Nat.xor g (Nat.shiftLeft 1 k)

def goX (d x : Nat) : Nat := cond (Nat.beq d 1) (Nat.add x 1) (cond (Nat.beq d 3) (Nat.sub x 1) x)

def goY (d y : Nat) : Nat := cond (Nat.beq d 0) (Nat.add y 1) (cond (Nat.beq d 2) (Nat.sub y 1) y)

/-- The square is well inside of the picture, and `x + y` is at least `c`. -/
def within (c x y : Nat) : Bool :=
  cond (Nat.ble 1 x) (cond (Nat.ble 1 y) (cond (Nat.ble x 126) (Nat.ble c (Nat.add x y)) false) false) false

/-- Walks `n` steps on squares with `x + y ≥ c` and goes on with the check `k`. -/
def far (c n : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec k (fun _ ih x y d g => cond (within c x y)
    (cond (dark g (digit x y))
      (ih (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y) (Nat.mod (Nat.add d 3) 4)
        (flipped g (digit x y)))
      (ih (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y) (Nat.mod (Nat.add d 1) 4)
        (flipped g (digit x y)))) false) n

/-- Walks `n` steps, compares the colours with those of the highway from step `i` on, and goes on with
the check `k`. -/
def near (n : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ => k) (fun _ ih i x y d g => cond (within 0 x y)
    (cond (dark g (digit x y))
      (cond (dark word (Nat.mod i 104))
        (ih (Nat.add i 1) (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y)
          (Nat.mod (Nat.add d 3) 4) (flipped g (digit x y))) false)
      (cond (dark word (Nat.mod i 104)) false
        (ih (Nat.add i 1) (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y)
          (Nat.mod (Nat.add d 1) 4) (flipped g (digit x y))))) false) n

/-- In the first 9,977 steps `x + y` is at least 75, that is -21 for the square. Then the ant faces west and
has the colours of the highway for seven periods, and then `x + y` is less than 66. -/
theorem computed : far 75 9977 (fun x y d g => cond (Nat.beq d 3)
    (near 728 (fun x y _ _ => Nat.ble (Nat.add x y) 65) 0 x y d g) false) 64 32 0 0 = true := by
  decide +kernel

/-! ## The numbers and the grid -/

/-- The numbers `x, y, d, g` describe the ant and its grid. -/
structure Shows (x y d g : Nat) (a : World) : Prop where
  posx : a.pos.1 = (x : Int) - 64
  posy : a.pos.2 = (y : Int) - 32
  dir : a.dir.val = d
  black : ∀ i j : Nat, i < 128 → a.black ((i : Int) - 64, (j : Int) - 32) = g.testBit (128 * j + i)

theorem dark_eq (g k : Nat) : dark g k = g.testBit k := by
  unfold dark Nat.testBit
  show Nat.beq (1 &&& (g >>> k)) 1 = (1 &&& (g >>> k) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (g >>> k) with h | h <;> rw [h] <;> rfl

theorem flipped_eq (g k i : Nat) : (flipped g k).testBit i = if i = k then !g.testBit i else g.testBit i := by
  show (g ^^^ (1 <<< k)).testBit i = _
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : k = i
  · simp [h]
  · have : ¬i = k := fun e => h e.symm
    simp [h, this]

theorem Shows.read {x y d g : Nat} {a : World} (s : Shows x y d g a) (hx : x ≤ 126) :
    a.black a.pos = dark g (digit x y) := by
  have := s.black x y (by omega)
  rw [dark_eq]
  show _ = g.testBit (128 * y + x)
  rw [← this, ← s.posx, ← s.posy]

theorem goX_unit (x : Nat) (hx : 1 ≤ x) : ∀ f : Fin 4, ((goX f.val x : Nat) : Int) = x + (unit f).1
  | 0 => by show (x : Int) = x + 0; omega
  | 1 => by show ((x + 1 : Nat) : Int) = x + 1; omega
  | 2 => by show (x : Int) = x + 0; omega
  | 3 => by show ((x - 1 : Nat) : Int) = x + -1; omega

theorem goY_unit (y : Nat) (hy : 1 ≤ y) : ∀ f : Fin 4, ((goY f.val y : Nat) : Int) = y + (unit f).2
  | 0 => by show ((y + 1 : Nat) : Int) = y + 1; omega
  | 1 => by show (y : Int) = y + 0; omega
  | 2 => by show ((y - 1 : Nat) : Int) = y + -1; omega
  | 3 => by show (y : Int) = y + 0; omega

/-- One step: `t` is 3 for the turn to the left and 1 for the turn to the right. -/
theorem Shows.step {x y d g t : Nat} {a : World} (s : Shows x y d g a) (hx : 1 ≤ x ∧ x ≤ 126) (hy : 1 ≤ y)
    (ht : t = if dark g (digit x y) then 3 else 1) :
    Shows (goX (Nat.mod (Nat.add d t) 4) x) (goY (Nat.mod (Nat.add d t) 4) y) (Nat.mod (Nat.add d t) 4)
      (flipped g (digit x y)) (AntSurgery.step a) := by
  have dir : (AntSurgery.step a).dir.val = Nat.mod (Nat.add d t) 4 := by
    show (if a.black a.pos then a.dir + 3 else a.dir + 1 : Fin 4).val = (d + t) % 4
    rw [s.read hx.2, ht, ← s.dir]
    cases dark g (digit x y) <;> rfl
  have pos : (AntSurgery.step a).pos = plus a.pos (unit (AntSurgery.step a).dir) := rfl
  have px := s.posx
  have py := s.posy
  rw [← dir]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [pos, goX_unit x hx.1]
    show a.pos.1 + _ = _
    omega
  · rw [pos, goY_unit y hy]
    show a.pos.2 + _ = _
    omega
  · intro i j hi
    show (if ((i : Int) - 64, (j : Int) - 32) = a.pos then _ else _) = _
    rw [flipped_eq, s.black i j hi]
    have : ((i : Int) - 64, (j : Int) - 32) = a.pos ↔ 128 * j + i = digit x y := by
      show _ ↔ 128 * j + i = 128 * y + x
      rw [Prod.ext_iff, px, py]
      simp only
      omega
    simp only [this]

theorem within_true {c x y : Nat} (h : within c x y = true) : (1 ≤ x ∧ x ≤ 126) ∧ 1 ≤ y ∧ c ≤ x + y := by
  unfold within at h
  simp only [Bool.cond_false_right, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩

/-- What `far` says about the walk. -/
theorem far_walk (c : Nat) (k : Nat → Nat → Nat → Nat → Bool) (n x y d g : Nat) (a : World)
    (s : Shows x y d g a) (ok : far c n k x y d g = true) :
    (∀ m, m < n → (c : Int) - 96 ≤ val (run m a).pos) ∧
      ∃ x' y' d' g', Shows x' y' d' g' (run n a) ∧ k x' y' d' g' = true := by
  induction n generalizing x y d g a with
  | zero => exact ⟨fun m hm => absurd hm (Nat.not_lt_zero m), x, y, d, g, s, ok⟩
  | succ n ih =>
    have ok : cond (within c x y) (cond (dark g (digit x y))
        (far c n k (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y) (Nat.mod (Nat.add d 3) 4)
          (flipped g (digit x y)))
        (far c n k (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y) (Nat.mod (Nat.add d 1) 4)
          (flipped g (digit x y)))) false = true := ok
    cases hin : within c x y with
    | false => rw [hin] at ok; exact absurd ok Bool.false_ne_true
    | true =>
      rw [hin] at ok
      obtain ⟨hx, hy, hc⟩ := within_true hin
      have rest : (∀ m, m < n → (c : Int) - 96 ≤ val (run m (step a)).pos) ∧
          ∃ x' y' d' g', Shows x' y' d' g' (run n (step a)) ∧ k x' y' d' g' = true := by
        cases hd : dark g (digit x y) with
        | true => rw [hd] at ok; exact ih _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok
        | false => rw [hd] at ok; exact ih _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok
      refine ⟨fun m hm => ?_, rest.2⟩
      cases m with
      | zero =>
        show (c : Int) - 96 ≤ a.pos.1 + a.pos.2
        rw [s.posx, s.posy]
        omega
      | succ m => exact rest.1 m (by omega)

/-- What `near` says about the walk. -/
theorem near_walk (k : Nat → Nat → Nat → Nat → Bool) (n i x y d g : Nat) (a : World)
    (s : Shows x y d g a) (ok : near n k i x y d g = true) :
    (∀ m, m < n → reads a m = colour (i + m)) ∧
      ∃ x' y' d' g', Shows x' y' d' g' (run n a) ∧ k x' y' d' g' = true := by
  induction n generalizing i x y d g a with
  | zero => exact ⟨fun m hm => absurd hm (Nat.not_lt_zero m), x, y, d, g, s, ok⟩
  | succ n ih =>
    have ok : cond (within 0 x y) (cond (dark g (digit x y))
        (cond (dark word (Nat.mod i 104))
          (near n k (Nat.add i 1) (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y)
            (Nat.mod (Nat.add d 3) 4) (flipped g (digit x y))) false)
        (cond (dark word (Nat.mod i 104)) false
          (near n k (Nat.add i 1) (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y)
            (Nat.mod (Nat.add d 1) 4) (flipped g (digit x y))))) false = true := ok
    have want : dark word (Nat.mod i 104) = colour i := dark_eq word _
    cases hin : within 0 x y with
    | false => rw [hin] at ok; exact absurd ok Bool.false_ne_true
    | true =>
      rw [hin, want] at ok
      obtain ⟨hx, hy, _⟩ := within_true hin
      have now : reads a 0 = dark g (digit x y) := s.read hx.2
      have rest : reads a 0 = colour i ∧ (∀ m, m < n → reads (step a) m = colour (i + 1 + m)) ∧
          ∃ x' y' d' g', Shows x' y' d' g' (run n (step a)) ∧ k x' y' d' g' = true := by
        cases hd : dark g (digit x y) with
        | true =>
          rw [hd] at ok
          cases hw : colour i with
          | false => rw [hw] at ok; exact absurd ok Bool.false_ne_true
          | true => rw [hw] at ok; exact ⟨by rw [now, hd], ih _ _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok⟩
        | false =>
          rw [hd] at ok
          cases hw : colour i with
          | true => rw [hw] at ok; exact absurd ok Bool.false_ne_true
          | false => rw [hw] at ok; exact ⟨by rw [now, hd], ih _ _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok⟩
      refine ⟨fun m hm => ?_, rest.2.2⟩
      cases m with
      | zero => exact rest.1
      | succ m =>
        have := rest.2.1 m (by omega)
        rw [show i + (m + 1) = i + 1 + m by omega]
        exact this

theorem shows_start : Shows 64 32 0 0 (start []) :=
  ⟨rfl, rfl, rfl, fun i j _ => by rw [Nat.zero_testBit]; rfl⟩

/-! ## The highway on the empty grid -/

public section

/-- What the computation has shown: the ant faces west after 9,977 steps, reads 728 colours of the highway,
and is then more than 9 values further out than everything visited before step 9,977. -/
theorem empty_begin : (run 9977 (start [])).dir = 3 ∧
    (∀ i, i < 728 → reads (start []) (9977 + i) = colour i) ∧
    (∀ n, n < 9977 → -21 ≤ val (run n (start [])).pos) ∧ val (run (9977 + 728) (start [])).pos ≤ -31 := by
  obtain ⟨low, x, y, d, g, s, ok⟩ := far_walk 75 _ 9977 64 32 0 0 (start []) shows_start computed
  cases west : Nat.beq d 3 with
  | false => rw [west] at ok; exact absurd ok Bool.false_ne_true
  | true =>
    simp only [west, Bool.cond_true] at ok
    obtain ⟨cols, x', y', d', g', s', ok'⟩ := near_walk _ 728 0 x y d g _ s ok
    refine ⟨Fin.ext (s.dir.trans (Nat.eq_of_beq_eq_true west)), ?_, ?_, ?_⟩
    · intro i hi
      rw [reads_add, cols i hi, Nat.zero_add]
    · intro n hn
      have := low n hn
      omega
    · rw [run_add]
      have := Nat.le_of_ble_eq_true ok'
      have : x' + y' ≤ 65 := this
      show (run 728 (run 9977 (start []))).pos.1 + (run 728 (run 9977 (start []))).pos.2 ≤ -31
      rw [s'.posx, s'.posy]
      omega

/-- From step 9,977 on the ant on the empty grid reads the word of the highway for ever. -/
theorem empty_colours (i : Nat) : reads (start []) (9977 + i) = colour i := by
  obtain ⟨west, cols, low, high⟩ := empty_begin
  have three : ∀ z, level 3 z = -2 * val z := by
    intro z
    show -2 * z.1 + -2 * z.2 = -2 * (z.1 + z.2)
    omega
  have head : (trail 3 0).2 = (run 9977 (start [])).dir := by rw [west]; rfl
  have := stays [] 9977 0 728 3 (by omega) head (fun i hi => by rw [Nat.zero_add]; exact cols i hi)
    (fun z hz => absurd hz List.not_mem_nil)
    (fun n hn => by
      rw [three, three]
      have := low n hn
      omega) i
  rwa [Nat.zero_add] at this

/-- **The highway of the empty grid.** From step 9,977 on the colours repeat after 104 steps. -/
theorem reference_period (i : Nat) :
    reads (start []) (9977 + 104 + i) = reads (start []) (9977 + i) := by
  rw [Nat.add_assoc, Nat.add_comm 104 i, empty_colours, empty_colours, colour_add]

/-- And 104 steps later the ant has the same heading and stands two squares further west and south. -/
theorem reference_moves (i : Nat) :
    (run (9977 + 104 + i) (start [])).pos = plus (run (9977 + i) (start [])).pos (-2, -2) ∧
      (run (9977 + 104 + i) (start [])).dir = (run (9977 + i) (start [])).dir := by
  have head : (trail 3 0).2 = (run 9977 (start [])).dir := by rw [empty_begin.1]; rfl
  have way := fun j => follow (start []) 9977 0 j 3 head
    (fun i _ => by rw [Nat.zero_add]; exact empty_colours i) j (Nat.le_refl j)
  have a := way i
  have b := way (i + 104)
  rw [← Nat.add_assoc 0 i 104, trail_add] at b
  rw [Nat.add_assoc, Nat.add_comm 104 i]
  refine ⟨?_, by rw [a.2.2, b.2.2]⟩
  have drift : drift 3 = (-2, -2) := rfl
  rw [drift] at b
  unfold plus at *
  refine Prod.ext ?_ ?_
  · rw [b.1]; simp only; omega
  · rw [b.2.1]; simp only; omega

end

end AntSurgery
