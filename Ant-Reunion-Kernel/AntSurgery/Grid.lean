module

public import AntSurgery.Finish

/-!
This file is by the Codex agent.

# An executable proof of the conditions at the last node
The finite grid uses a movable origin. The test stops as soon as the ant would
go out of its checked picture. The invariant relates the finite computation
to all of the original walk up to and including the last pose. Based on
the period calculation in this package.
-/

@[expose] public section
namespace AntSurgery.Grid
open AntSurgery.Walk AntSurgery.Trail
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1500

def digit (x y : Nat) : Nat := Nat.add (Nat.mul 192 y) x

/-- The colour of a digit. -/
def dark (g k : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight g k)) 1

/-- The grid with the other colour at one digit. -/
def flipped (g k : Nat) : Nat := Nat.xor g (Nat.shiftLeft 1 k)

def goX (d x : Nat) : Nat := cond (Nat.beq d 1) (Nat.add x 1) (cond (Nat.beq d 3) (Nat.sub x 1) x)

def goY (d y : Nat) : Nat := cond (Nat.beq d 0) (Nat.add y 1) (cond (Nat.beq d 2) (Nat.sub y 1) y)

/-- Test the old paint in one of four orientations, with a nonnegative ceiling c. -/
def low (h : Fin 4) (ox oy c : Nat) : Nat → Nat → Bool :=
  match h with
  | 0 => fun x y => Nat.ble (y+ox) (x+oy+c)
  | 1 => fun x y => Nat.ble (x+y) (ox+oy+c)
  | 2 => fun x y => Nat.ble (x+oy) (y+ox+c)
  | 3 => fun x y => Nat.ble (ox+oy) (x+y+c)

def inside (x y : Nat) : Bool :=
  cond (Nat.ble 1 x) (cond (Nat.ble 1 y) (Nat.ble x 190) false) false

def within (check : Nat → Nat → Bool) (x y : Nat) : Bool := cond (inside x y) (check x y) false

def far (c : Nat → Nat → Bool) (n : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec k (fun _ ih x y d g => cond (within c x y)
    (cond (dark g (digit x y))
      (ih (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y) (Nat.mod (Nat.add d 3) 4)
        (flipped g (digit x y)))
      (ih (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y) (Nat.mod (Nat.add d 1) 4)
        (flipped g (digit x y)))) false) n

def near (n : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ => k) (fun _ ih i x y d g => cond (inside x y)
    (cond (dark g (digit x y))
      (cond (dark word (Nat.mod i 104))
        (ih (Nat.add i 1) (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y)
          (Nat.mod (Nat.add d 3) 4) (flipped g (digit x y))) false)
      (cond (dark word (Nat.mod i 104)) false
        (ih (Nat.add i 1) (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y)
          (Nat.mod (Nat.add d 1) 4) (flipped g (digit x y))))) false) n


variable {ox oy : Nat}

structure Shows (ox oy x y d g : Nat) (a : World) : Prop where
  posx : a.pos.1 = (x : Int) - ox
  posy : a.pos.2 = (y : Int) - oy
  dir : a.dir.val = d
  black : ∀ i j : Nat, i < 192 → a.black ((i : Int) - ox, (j : Int) - oy) = g.testBit (192 * j + i)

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

theorem Shows.read {x y d g : Nat} {a : World} (s : Shows ox oy x y d g a) (hx : x ≤ 190) :
    a.black a.pos = dark g (digit x y) := by
  have := s.black x y (by omega)
  rw [dark_eq]
  show _ = g.testBit (192 * y + x)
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
theorem Shows.step {x y d g t : Nat} {a : World} (s : Shows ox oy x y d g a) (hx : 1 ≤ x ∧ x ≤ 190) (hy : 1 ≤ y)
    (ht : t = if dark g (digit x y) then 3 else 1) :
    Shows ox oy (goX (Nat.mod (Nat.add d t) 4) x) (goY (Nat.mod (Nat.add d t) 4) y) (Nat.mod (Nat.add d t) 4)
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
    show (if ((i : Int) - ox, (j : Int) - oy) = a.pos then _ else _) = _
    rw [flipped_eq, s.black i j hi]
    have : ((i : Int) - ox, (j : Int) - oy) = a.pos ↔ 192 * j + i = digit x y := by
      show _ ↔ 192 * j + i = 192 * y + x
      rw [Prod.ext_iff, px, py]
      simp only
      omega
    simp only [this]


theorem inside_true {x y : Nat} (h : inside x y = true) : (1 ≤ x ∧ x ≤ 190) ∧ 1 ≤ y := by
  unfold inside at h
  simp only [Bool.cond_false_right,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨⟨h.1,h.2.2⟩,h.2.1⟩

theorem within_true {c : Nat → Nat → Bool} {x y : Nat} (h : within c x y = true) :
    (1 ≤ x ∧ x ≤ 190) ∧ 1 ≤ y ∧ c x y = true := by
  unfold within at h
  simp only [Bool.cond_false_right,Bool.and_eq_true] at h
  exact ⟨(inside_true h.1).1,(inside_true h.1).2,h.2⟩
theorem far_walk (c : Nat → Nat → Bool) (P : Square → Prop)
    (sound : ∀ x y, c x y=true → P ((x:Int)-ox,(y:Int)-oy)) (k : Nat → Nat → Nat → Nat → Bool) (n x y d g : Nat) (a : World)
    (s : Shows ox oy x y d g a) (ok : far c n k x y d g = true) :
    (∀ m, m < n → P (run m a).pos) ∧
      ∃ x' y' d' g', Shows ox oy x' y' d' g' (run n a) ∧ k x' y' d' g' = true := by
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
      have rest : (∀ m, m < n → P (run m (step a)).pos) ∧
          ∃ x' y' d' g', Shows ox oy x' y' d' g' (run n (step a)) ∧ k x' y' d' g' = true := by
        cases hd : dark g (digit x y) with
        | true => rw [hd] at ok; exact ih _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok
        | false => rw [hd] at ok; exact ih _ _ _ _ _ (s.step hx hy (by rw [hd]; rfl)) ok
      refine ⟨fun m hm => ?_, rest.2⟩
      cases m with
      | zero =>
        change P a.pos
        rw [show a.pos=((x:Int)-ox,(y:Int)-oy) from Prod.ext s.posx s.posy]
        exact sound x y hc
      | succ m => exact rest.1 m (by omega)

theorem near_walk (k : Nat → Nat → Nat → Nat → Bool) (n i x y d g : Nat) (a : World)
    (s : Shows ox oy x y d g a) (ok : near n k i x y d g = true) :
    (∀ m, m < n → reads a m = colour (i + m)) ∧
      ∃ x' y' d' g', Shows ox oy x' y' d' g' (run n a) ∧ k x' y' d' g' = true := by
  induction n generalizing i x y d g a with
  | zero => exact ⟨fun m hm => absurd hm (Nat.not_lt_zero m), x, y, d, g, s, ok⟩
  | succ n ih =>
    have ok : cond (inside x y) (cond (dark g (digit x y))
        (cond (dark word (Nat.mod i 104))
          (near n k (Nat.add i 1) (goX (Nat.mod (Nat.add d 3) 4) x) (goY (Nat.mod (Nat.add d 3) 4) y)
            (Nat.mod (Nat.add d 3) 4) (flipped g (digit x y))) false)
        (cond (dark word (Nat.mod i 104)) false
          (near n k (Nat.add i 1) (goX (Nat.mod (Nat.add d 1) 4) x) (goY (Nat.mod (Nat.add d 1) 4) y)
            (Nat.mod (Nat.add d 1) 4) (flipped g (digit x y))))) false = true := ok
    have want : dark word (Nat.mod i 104) = colour i := dark_eq word _
    cases hin : inside x y with
    | false => rw [hin] at ok; exact absurd ok Bool.false_ne_true
    | true =>
      rw [hin, want] at ok
      obtain ⟨hx, hy⟩ := inside_true hin
      have now : reads a 0 = dark g (digit x y) := s.read hx.2
      have rest : reads a 0 = colour i ∧ (∀ m, m < n → reads (step a) m = colour (i + 1 + m)) ∧
          ∃ x' y' d' g', Shows ox oy x' y' d' g' (run n (step a)) ∧ k x' y' d' g' = true := by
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


theorem low_ok (h : Fin 4) (ox oy c x y : Nat) :
    low h ox oy c x y = true ↔ level h ((x : Int)-ox,(y : Int)-oy) ≤ 2*(c:Int) := by
  match h with
  | 0 | 1 | 2 | 3 => simp only [low, Nat.ble_eq, level, drift]; omega

structure Record where
  x0 : Nat
  y0 : Nat
  bound : Nat
  finish : Finish

namespace Record

def block (j : Nat) (R : Record) (g : Nat) : Bool :=
  let f := R.finish
  let less := low f.heading R.x0 R.y0
  far (less R.bound) f.time
    (fun x y d g =>
      cond (Nat.beq d (trail f.heading f.phase).2.val)
        (near j (fun x' y' _ _ => !(less (R.bound+9) x' y')) f.phase x y d g) false)
    R.x0 R.y0 0 g

def test := block 312

theorem over {x y : Int} {n : Nat} (old : x ≤ 2*n) (bound : 2*(n:Int)+18 < y) :
    x + 18 < y := by omega

theorem sound (j : Nat) {R : Record} {g : Nat} {S : List Square}
    (init : Shows R.x0 R.y0 R.x0 R.y0 0 g (start S))
    (old : ∀ z ∈ S, level R.finish.heading z ≤ 2 * R.bound)
    (test : block j R g = true) :
     (trail R.finish.heading R.finish.phase).2 = (run R.finish.time (start S)).dir ∧
     (∀ i, i<j → reads (start S) (R.finish.time+i) = colour (R.finish.phase+i)) ∧
     (∀ z∈S,level R.finish.heading z + 18 < level R.finish.heading (R.finish.atStep S j)) ∧
     (∀ i, i<R.finish.time → level R.finish.heading (run i (start S)).pos + 18 <
        level R.finish.heading (R.finish.atStep S j)) := by
  unfold block at test
  obtain ⟨seen,x,y,d,b,last,pass⟩ :=
    far_walk (low R.finish.heading R.x0 R.y0 R.bound) (fun z=>level R.finish.heading z ≤ 2 * R.bound)
      (fun x y => (low_ok _ _ _ _ x y).mp) _ R.finish.time _ _ _ _ _ init test
  cases h : Nat.beq d (trail R.finish.heading R.finish.phase).2.val with
  | false => rw [h] at pass; exact False.elim (Bool.false_ne_true pass)
  | true =>
    rw [h] at pass
    simp only [Bool.cond_true] at pass
    let final := fun x y (_ _ : Nat) => !(low R.finish.heading R.x0 R.y0 (R.bound+9) x y)
    obtain ⟨turns,x',y',d',b',tail,away⟩ :=
      near_walk final j R.finish.phase _ _ _ _ _ last pass
    have right : (trail R.finish.heading R.finish.phase).2 = (run R.finish.time (start S)).dir :=
      Fin.ext (last.dir.trans (Nat.eq_of_beq_eq_true h)).symm
    have endPos : R.finish.atStep S j = ((x':Int)-R.x0,(y':Int)-R.y0) := by
      unfold Finish.atStep
      rw [run_add]
      exact (show (run j (run R.finish.time (start S))).pos = _ from Prod.ext tail.posx tail.posy)
    have escapes : 2 * (R.bound:Int) + 18 < level R.finish.heading (R.finish.atStep S j) := by
      rw [endPos]
      have ends := low_ok R.finish.heading R.x0 R.y0 (R.bound+9) x' y'
      unfold final at away
      change (! low R.finish.heading R.x0 R.y0 (R.bound+9) x' y') = true at away
      have stop : ¬ low R.finish.heading R.x0 R.y0 (R.bound+9) x' y' = true := fun h=>by rw[h] at away; cases away
      have outside := mt ends.mpr stop
      omega
    refine ⟨right,?_,fun z hz => over (old z hz) escapes,
      fun n hn => over (seen n hn) escapes⟩
    intro i hi
    rw [reads_add]
    exact turns i hi

theorem ok {R : Record} {g : Nat} {S : List Square}
    (init : Shows R.x0 R.y0 R.x0 R.y0 0 g (start S))
    (old : ∀ z ∈ S, level R.finish.heading z ≤ 2 * R.bound)
    (test : R.test g = true) : R.finish.Valid S := sound 312 init old test

end Record

@[expose] def placed (R : Record) (x y : Nat) := ((x:Int)-R.x0,(y:Int)-R.y0)

theorem one_mark (R : Record) (x y : Nat) (hx : x < 192) :
    Shows R.x0 R.y0 R.x0 R.y0 0 (flipped 0 (digit x y)) (start [placed R x y]) := by
  refine ⟨by simp [start],by simp [start],rfl,?_⟩
  intro i j hi
  have same :
       ((i:Int)-R.x0,(j:Int)-R.y0) = placed R x y ↔
       192 * j + i = digit x y := by
    change _ ↔ 192 * j + i = 192 * y + x
    unfold placed
    rw [Prod.ext_iff]
    simp only
    omega
  rw [flipped_eq, Nat.zero_testBit]
  simp [start,same]

@[expose] def one (R : Record) (x y : Nat) : Bool :=
  x < 192 && decide (level R.finish.heading (placed R x y) ≤ 2 * R.bound) &&
    R.test (flipped 0 (digit x y))

theorem one_sound (R : Record) (x y : Nat) (ok : one R x y=true) :
    R.finish.Valid [placed R x y] := by
  simp only [one,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Record.ok (one_mark R x y ok.1.1) (by simpa using ok.1.2) ok.2
end AntSurgery.Grid
end
