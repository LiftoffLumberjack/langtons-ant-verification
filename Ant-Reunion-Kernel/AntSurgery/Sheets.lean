module

public import AntSurgery.NodeTree
public import AntSurgery.Books
import all AntSurgery.NodeTree
import AntSurgery.Walk

/-!
# Finitely many points decide which starts the nodes contain

Three fields of `Tree` say that families of starts lie in the nodes of a list: `parts`, `near` and `far`. Here they are reduced to
finitely many checks by the lemma `box`.

A *sheet* is a family of starts in finitely many numbers `x a`: some squares and some gaps, and the change of every gap is a constant
plus a sum of numbers. All families in question are sheets (`Node.family`):

* the family of a node,
* the starts of a node with a next square `z`. For every gap there are finitely many ways in which `z` lies to its strips
  (`Span.slices`): it moves with the squares above, or it does not, or it lies in a strip that is repeated, and then it cuts the gap
  into two. The square may lie in the zones of several gaps,
* the starts of a node with a next square on the last highway, for all periods at once: the number of the period is the length of one
  more gap (`rayGap`).

A sheet lies in the nodes of a list if finitely many *patches* cover it (`Sheet.lies_of_cover`). A patch says for one node which changes
of its gaps belong to the numbers. Two starts that depend on the numbers in this way agree on a whole patch if they agree at its
corners.
-/

set_option autoImplicit false

namespace AntSurgery

open Trail

public section

/-! ## Sheets -/

/-- A change of a gap that depends on numbers: the constant `const` plus the sum of the numbers `names`. -/
structure Change (n : Nat) where
  const : Int
  names : List (Fin n)
  deriving DecidableEq

@[expose] def Change.at_ {n : Nat} (c : Change n) (x : Fin n → Nat) : Int := c.const + (c.names.map fun a => (x a : Int)).sum

/-- A family of starts: the squares, the gaps with their changes, and the allowed numbers. -/
structure Sheet (n : Nat) where
  squares : List Square
  gaps : List (Span × Change n)
  points : Family n

/-- The start with the numbers `x`. -/
@[expose] def Sheet.at_ {n : Nat} (F : Sheet n) (x : Fin n → Nat) : List Square :=
  F.squares.map (stretch (F.gaps.map fun p => (p.1, p.2.at_ x)))

/-- Every start of the sheet lies in a node of the list. -/
@[expose] def Sheet.Lies {n : Nat} (F : Sheet n) (T : List (Node × How)) : Prop := ∀ x, F.points.Has x → ∃ e ∈ T, e.1.Has (F.at_ x)

/-! ## Patches -/

/-- All gaps of a node, those without contact first. -/
@[expose] def Node.zones (N : Node) : List Span := N.free.map FreeSpan.toSpan ++ N.rest

/-- A part of a sheet that lies in one node: the number of the node in the list, its squares in the order of the sheet, the changes of its
gaps without contact and of its other gaps, and the numbers. -/
structure Patch (n : Nat) where
  node : Nat
  order : List Square
  free : List (Change n)
  rest : List (Change n)
  points : Family n

/-- The corners of a family of numbers: the first point, and the points one step further in one direction. -/
@[expose] def Family.corner {n : Nat} (A : Family n) (a : Fin n) : Fin n → Nat := fun b => A.first b + if b = a then A.by_ b else 0

/-- The change is a multiple of `u` for all points of the family. -/
@[expose] def Change.Steps {n : Nat} (c : Change n) (A : Family n) (u : Nat) : Prop :=
  (u : Int) ∣ c.at_ A.first ∧ ∀ a ∈ c.names, u ∣ A.by_ a

/-- The change is at least `v` for all points of the family: at the first point, or by one of the limits. -/
@[expose] def Change.Least {n : Nat} (c : Change n) (A : Family n) (v : Int) : Prop :=
  v ≤ c.at_ A.first ∨ ∃ l ∈ A.limits, l.1 = c.names ∧ v ≤ c.const + l.2

/-- The sum of the changes with the numbers `I`. -/
@[expose] def total {n : Nat} (cs : List (Change n)) (I : List Nat) : Change n :=
  ⟨(I.map fun i => (cs.getD i ⟨0, []⟩).const).sum, I.flatMap fun i => (cs.getD i ⟨0, []⟩).names⟩

/-- **The patch fits**: a finite check. -/
structure Patch.Fits {n : Nat} (p : Patch n) (F : Sheet n) (N : Node) : Prop where
  order : p.order.Perm N.squares
  sizes : p.free.length = N.free.length ∧ p.rest.length = N.rest.length
  steps : ∀ q ∈ N.zones.zip (p.free ++ p.rest), q.2.Steps p.points q.1.unit
  losses : ∀ q ∈ N.zones.zip (p.free ++ p.rest), q.2.Least p.points (-(q.1.loss : Int))
  limits : ∀ l ∈ N.limits, (total (p.free ++ p.rest) l.1).Least p.points (-(l.2 : Int))
  first : F.at_ p.points.first = p.order.map (stretch (N.zones.zip ((p.free ++ p.rest).map (·.at_ p.points.first))))
  corners : ∀ a, F.at_ (p.points.corner a) = p.order.map (stretch (N.zones.zip ((p.free ++ p.rest).map (·.at_ (p.points.corner a)))))

/-- What has to be checked for a sheet: patches for nodes of the list, and numbers `B`, `U` as in the lemma `box`. -/
structure Sheet.Covered {n : Nat} (F : Sheet n) (T : List (Node × How)) (ps : List (Patch n)) (B U : Fin n → Nat) : Prop where
  fits : ∀ p ∈ ps, ∃ e, T[p.node]? = some e ∧ p.Fits F e.1
  pos : ∀ a, 0 < U a
  steps : ∀ A ∈ F.points :: ps.map Patch.points, ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0
  firsts : ∀ A ∈ F.points :: ps.map Patch.points, ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a)
  limits : ∀ A ∈ F.points :: ps.map Patch.points, ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a
  all : ∀ x, (∀ a, x a < B a + U a) → F.points.Has x → ∃ A ∈ ps.map Patch.points, A.Has x

/-- Patches for the sheet exist. Whether given patches cover it is a finite check. -/
@[expose] def Sheet.Known {n : Nat} (F : Sheet n) (T : List (Node × How)) : Prop := ∃ ps B U, F.Covered T ps B U

/-! ## The families of a node -/

/-- One way in which a square lies to a gap. The length of the gap up to the square is a number `first`, `first + step`, …, and the length
behind it is a multiple of `more`. The square moves with the first length if it lies at `high` or further. -/
structure Slice where
  first : Nat
  step : Nat
  more : Nat
  high : Int
  deriving DecidableEq

/-- The gap is not cut. -/
@[expose] def Span.whole (g : Span) : Slice := ⟨g.loss % g.unit, g.unit, 0, g.high⟩

/-- All ways in which the square `z` lies to the gap. In the zone of the gap the kinds of changes are looked at one by one. -/
@[expose] def Span.slices (g : Span) (z : Square) : List Slice :=
  if ¬(g.low ≤ along g.s g.t z ∧ along g.s g.t z < g.high) then [g.whole]
  else g.kinds.flatMap fun d =>
    if along g.s g.t z < (g.gap d).line then [⟨(d + g.loss).toNat, if d < 0 then 0 else g.unit, 0, g.high⟩]
    else if (g.gap d).line + 4 * (g.gap d).width ≤ along g.s g.t z then
      [⟨(d + g.loss).toNat, if d < 0 then 0 else g.unit, 0, along g.s g.t z⟩]
    else if d < 0 then [] else [⟨g.loss, g.unit, g.unit, along g.s g.t z⟩]

/-- One way for every gap of a list. -/
@[expose] def slicings (z : Square) : List Span → List (List Slice)
  | [] => [[]]
  | g :: L => (g.slices z).flatMap fun q => (slicings z L).map (q :: ·)

/-- The number `k` of the numbers `0, …, 2n`. The gap `j` has the numbers `2j` and `2j + 1`, and `2n` is the number of a period. -/
@[expose] def nth (n k : Nat) : Fin (2 * n + 1) := ⟨k % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A function on the numbers, from its values for the first and second lengths and for the period. -/
@[expose] def fan {A : Type} (n : Nat) (f g : Nat → A) (c : A) : Fin (2 * n + 1) → A :=
  fun a => if a.val = 2 * n then c else if a.val % 2 = 0 then f (a.val / 2) else g (a.val / 2)

/-- The sum of the largest losses of the gaps `I`. -/
@[expose] def losses (Z : List Span) (I : List Nat) : Nat := (I.map fun i => ((Z[i]?).map Span.loss).getD 0).sum

/-- The gaps of a sheet: each gap of the node is cut into two. -/
@[expose] def pieces (Z : List Span) (qs : List Slice) : List (Span × Change (2 * Z.length + 1)) :=
  (Z.zip qs).zipIdx.flatMap fun p =>
    [({ p.1.1 with high := p.1.2.high }, ⟨-(p.1.1.loss : Int), [nth _ (2 * p.2)]⟩), (p.1.1, ⟨0, [nth _ (2 * p.2 + 1)]⟩)]

/-- The squares `Q` with the gaps of the node, cut as `qs` says, and with one more gap if there is one in `ray`. -/
@[expose] def Node.family (N : Node) (Q : List Square) (qs : List Slice) (ray : List Span) : Sheet (2 * N.zones.length + 1) where
  squares := Q
  gaps := pieces N.zones qs ++ ray.map fun g => (g, ⟨0, [nth _ (2 * N.zones.length)]⟩)
  points :=
    { first := fan _ (fun j => ((qs[j]?).map Slice.first).getD 0) (fun _ => 0) 0
      by_ := fan _ (fun j => ((qs[j]?).map Slice.step).getD 0) (fun j => ((qs[j]?).map Slice.more).getD 0) ray.length
      limits := N.limits.map fun l =>
        (l.1.flatMap fun i => if i < N.zones.length then [nth _ (2 * i), nth _ (2 * i + 1)] else [], losses N.zones l.1 - l.2) }

/-- The gap between the start and a square `z` on the highway with the shift `v`. -/
@[expose] def rayGap (z v : Square) : Span where
  s := v.1 / 2
  t := v.2 / 2
  low := along (v.1 / 2) (v.2 / 2) z
  high := along (v.1 / 2) (v.2 / 2) z
  unit := 1
  loss := 0
  line := fun _ => 0

/-- The squares `z`, `z + v`, … lie further out than the start, and they all lie in the same way to each zone: the shift `v` is parallel
to the lines of the zone, or the squares have left the zone. The squares may stay in a zone that is parallel to `v`. -/
structure Node.Away (N : Node) (z v : Square) : Prop where
  shift : (v.1 = 2 ∨ v.1 = -2) ∧ (v.2 = 2 ∨ v.2 = -2)
  old : ∀ y ∈ N.squares, along (v.1 / 2) (v.2 / 2) y < along (v.1 / 2) (v.2 / 2) z
  zones : ∀ g ∈ N.zones, along g.s g.t v = 0 ∨
    (0 ≤ along g.s g.t v ∧ g.high ≤ along g.s g.t z) ∨ (along g.s g.t v ≤ 0 ∧ along g.s g.t z < g.low)

/-! ## The finite certificate -/

/-- The starts with the next square `z` are covered. -/
@[expose] def Handled (T : List (Node × How)) (N : Node) (z : Square) : Prop :=
  ∀ qs ∈ slicings z N.zones, (N.family (N.squares ++ [z]) qs []).Known T

/-- On step `n` the ant enters a square for the first time that is not in `S`, and it has visited all of `S`. -/
@[expose] def Arrives (S : List Square) (n : Nat) : Prop :=
  (run n (start S)).pos ∉ S ∧ (∀ m, m < n → (run m (start S)).pos ≠ (run n (start S)).pos) ∧
    ∀ y ∈ S, ∃ m, m < n ∧ (run m (start S)).pos = y

/-- **What has to be checked for `K` squares.** Every field speaks of finitely many steps and of finitely many points. -/
structure Certified (K : Nat) (T : List (Node × How)) : Prop where
  root : ∃ e ∈ T, e.1.squares = [] ∧ e.1.free = [] ∧ e.1.rest = []
  settled : ∀ e ∈ T, e.2 ≠ .split → e.1.Settled e.2
  margins : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → e.1.Margins e.2
  parts : ∀ (i : Nat) (e : Node × How), T[i]? = some e → e.2 = .split →
    (∀ g ∈ e.1.zones, 0 < g.unit) ∧ (e.1.family e.1.squares (e.1.zones.map Span.whole) []).Known (T.drop (i + 1))
  near : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → ∀ n, n < (e.2.halt e.1).last → Arrives e.1.squares n →
    Handled T e.1 (run n (start e.1.squares)).pos
  far : ∀ e ∈ T, e.2 ≠ .split → e.1.squares.length < K → ∀ i, i < 104 →
    (e.2.halt e.1).finish.Fresh e.1.squares (e.2.halt e.1).wait i → ∃ (b : Nat) (z v : Square),
      z = (e.2.halt e.1).finish.atStep e.1.squares ((e.2.halt e.1).wait + i) ∧ v = drift (e.2.halt e.1).finish.heading ∧
      (∀ m, m < b → Handled T e.1 (target z v m)) ∧ e.1.Away (target z v b) v ∧
      ∀ qs ∈ slicings (target z v b) e.1.zones,
        (e.1.family (e.1.squares ++ [target z v b]) qs [rayGap (target z v b) v]).Known T

end

/-! ## Sums -/

theorem sum_least {n : Nat} (L : List (Fin n)) (x y : Fin n → Nat) (le : ∀ a, x a ≤ y a) :
    (L.map fun a => (x a : Int)).sum ≤ (L.map fun a => (y a : Int)).sum := by
  induction L with
  | nil => exact Int.le_refl _
  | cons a L ih =>
    have := le a
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_cast {n : Nat} (L : List (Fin n)) (x : Fin n → Nat) : (L.map fun a => (x a : Int)).sum = ((L.map x).sum : Nat) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]

/-- `∑ k a * x a` over the numbers of a list. -/
def dot {n : Nat} (L : List (Fin n)) (k : Fin n → Int) (x : Fin n → Nat) : Int := (L.map fun a => k a * (x a : Int)).sum

theorem dot_cons {n : Nat} (a : Fin n) (L : List (Fin n)) (k : Fin n → Int) (x : Fin n → Nat) :
    dot (a :: L) k x = k a * (x a : Int) + dot L k x := rfl

theorem dot_add {n : Nat} (L : List (Fin n)) (k l : Fin n → Int) (x : Fin n → Nat) :
    dot L (fun a => k a + l a) x = dot L k x + dot L l x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [dot_cons, dot_cons, dot_cons, ih, Int.add_mul]
    omega

theorem dot_mul {n : Nat} (L : List (Fin n)) (c : Int) (k : Fin n → Int) (x : Fin n → Nat) :
    dot L (fun a => c * k a) x = c * dot L k x := by
  induction L with
  | nil => exact (Int.mul_zero c).symm
  | cons a L ih => rw [dot_cons, dot_cons, ih, Int.mul_add, Int.mul_assoc]

theorem dot_none {n : Nat} (L : List (Fin n)) (a : Fin n) (h : a ∉ L) (x : Fin n → Nat) :
    dot L (fun b => if b = a then 1 else 0) x = 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have ne : ¬b = a := fun e => h (e ▸ List.mem_cons_self)
    rw [dot_cons, ih fun m => h (List.mem_cons_of_mem _ m)]
    simp [ne]

theorem dot_one {n : Nat} (L : List (Fin n)) (nodup : L.Nodup) (a : Fin n) (h : a ∈ L) (x : Fin n → Nat) :
    dot L (fun b => if b = a then 1 else 0) x = x a := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    rw [dot_cons]
    by_cases e : b = a
    · subst e
      rw [dot_none L b out]
      simp
    · rw [ih nodup ((List.mem_cons.mp h).resolve_left fun h => e h.symm)]
      simp [e]

/-- The function is a constant plus multiples of the numbers. -/
def Affine {n : Nat} (f : (Fin n → Nat) → Int) : Prop := ∃ (c : Int) (k : Fin n → Int), ∀ x, f x = c + dot (List.finRange n) k x

namespace Affine
variable {n : Nat} {f g : (Fin n → Nat) → Int}

theorem const (c : Int) : Affine fun _ : Fin n → Nat => c := ⟨c, fun _ => 0 * 0, fun x => by rw [dot_mul]; simp⟩

theorem add (hf : Affine f) (hg : Affine g) : Affine fun x => f x + g x := by
  obtain ⟨c, k, hf⟩ := hf
  obtain ⟨d, l, hg⟩ := hg
  exact ⟨c + d, fun a => k a + l a, fun x => by show f x + g x = _; rw [hf, hg, dot_add]; omega⟩

theorem mul (c : Int) (hf : Affine f) : Affine fun x => c * f x := by
  obtain ⟨d, k, hf⟩ := hf
  exact ⟨c * d, fun a => c * k a, fun x => by show c * f x = _; rw [hf, dot_mul, Int.mul_add]⟩

theorem number (a : Fin n) : Affine fun x : Fin n → Nat => (x a : Int) :=
  ⟨0, fun b => if b = a then 1 else 0, fun x => by
    show (x a : Int) = _
    rw [dot_one _ (List.nodup_finRange n) a (List.mem_finRange a)]; omega⟩

theorem sum (L : List (Fin n)) : Affine fun x : Fin n → Nat => (L.map fun a => (x a : Int)).sum := by
  induction L with
  | nil => exact const 0
  | cons a L ih => exact (number a).add ih

theorem change (c : Change n) : Affine c.at_ := (const c.const).add (sum c.names)

/-- An affine function that is 0 at the first point and at the corners is 0 on the family. -/
theorem zero (hf : Affine f) (A : Family n) (first : f A.first = 0) (corners : ∀ a, f (A.corner a) = 0) (x : Fin n → Nat)
    (hx : ∀ a, ∃ t, x a = A.first a + t * A.by_ a) : f x = 0 := by
  obtain ⟨c, k, hf⟩ := hf
  have none : ∀ (L : List (Fin n)) (a : Fin n), a ∉ L → dot L k (A.corner a) = dot L k A.first := by
    intro L a
    induction L with
    | nil => exact fun _ => rfl
    | cons b L ih =>
      intro h
      have ne : ¬b = a := fun e => h (e ▸ List.mem_cons_self)
      rw [dot_cons, dot_cons, ih fun m => h (List.mem_cons_of_mem _ m)]
      simp [Family.corner, ne]
  have one : ∀ (L : List (Fin n)) (a : Fin n), L.Nodup → a ∈ L → dot L k (A.corner a) = dot L k A.first + k a * (A.by_ a : Int) := by
    intro L a
    induction L with
    | nil => exact fun _ h => by cases h
    | cons b L ih =>
      intro nodup h
      obtain ⟨out, nodup⟩ := List.nodup_cons.mp nodup
      rw [dot_cons, dot_cons]
      by_cases e : b = a
      · subst e
        rw [none L b out]
        simp only [Family.corner, ite_true, Int.natCast_add, Int.mul_add]
        omega
      · rw [ih nodup ((List.mem_cons.mp h).resolve_left fun h => e h.symm)]
        simp only [Family.corner, e, ite_false, Nat.add_zero]
        omega
  have flat : ∀ a, k a * (A.by_ a : Int) = 0 := by
    intro a
    have h := corners a
    rw [hf, one _ a (List.nodup_finRange n) (List.mem_finRange a)] at h
    rw [hf] at first
    omega
  have same : ∀ L : List (Fin n), dot L k x = dot L k A.first := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      obtain ⟨t, ht⟩ := hx a
      rw [dot_cons, dot_cons, ih, ht, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_left_comm (k a), flat a, Int.mul_zero,
        Int.add_zero]
  rw [hf, same, ← hf, first]

/-- Two affine functions that agree at the first point and at the corners agree on the family. -/
theorem agree (hf : Affine f) (hg : Affine g) (A : Family n) (first : f A.first = g A.first)
    (corners : ∀ a, f (A.corner a) = g (A.corner a)) (x : Fin n → Nat) (hx : ∀ a, ∃ t, x a = A.first a + t * A.by_ a) : f x = g x := by
  have := (hf.add (hg.mul (-1))).zero A (by rw [first]; omega) (fun a => by rw [corners a]; omega) x hx
  omega

end Affine

/-- The place of a square is affine in the numbers. -/
theorem stretch_affine {n : Nat} (L : List (Span × Change n)) (y : Square) :
    Affine (fun x => (stretch (L.map fun p => (p.1, p.2.at_ x)) y).1) ∧ Affine (fun x => (stretch (L.map fun p => (p.1, p.2.at_ x)) y).2) := by
  induction L with
  | nil => exact ⟨.const y.1, .const y.2⟩
  | cons p L ih =>
    obtain ⟨g, c⟩ := p
    have move : Affine fun x => if g.high ≤ along g.s g.t y then c.at_ x else 0 := by
      by_cases h : g.high ≤ along g.s g.t y
      · simpa only [h, ite_true] using Affine.change c
      · simpa only [h, ite_false] using Affine.const 0
    exact ⟨ih.1.add (move.mul (2 * g.s)), ih.2.add (move.mul (2 * g.t))⟩

theorem map_same {A B C : Type} (f : A → C) (g : B → C) : ∀ (L : List A) (M : List B),
    L.map f = M.map g ↔ L.length = M.length ∧ ∀ p ∈ L.zip M, f p.1 = g p.2
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: L, b :: M => by
    simp only [List.map_cons, List.cons.injEq, List.length_cons, List.zip_cons_cons, List.mem_cons, map_same f g L M]
    constructor
    · rintro ⟨e, size, all⟩
      refine ⟨by omega, fun p hp => ?_⟩
      rcases hp with rfl | hp
      · exact e
      · exact all p hp
    · rintro ⟨size, all⟩
      exact ⟨all (a, b) (Or.inl rfl), by omega, fun p hp => all p (Or.inr hp)⟩

/-! ## Patches cover sheets -/

theorem Family.Has.least {n : Nat} {A : Family n} {x : Fin n → Nat} (hx : A.Has x) (a : Fin n) : A.first a ≤ x a := by
  obtain ⟨t, h⟩ := hx.1 a
  omega

theorem Change.Least.bound {n : Nat} {c : Change n} {A : Family n} {v : Int} (least : c.Least A v) {x : Fin n → Nat} (hx : A.Has x) :
    v ≤ c.at_ x := by
  unfold Change.at_
  rcases least with h | ⟨l, hl, same, h⟩
  · have := sum_least c.names A.first x hx.least
    unfold Change.at_ at h
    omega
  · have := hx.2 l hl
    rw [same] at this
    rw [sum_cast]
    omega

theorem Change.Steps.dvd {n : Nat} {c : Change n} {A : Family n} {u : Nat} (steps : c.Steps A u) {x : Fin n → Nat} (hx : A.Has x) :
    (u : Int) ∣ c.at_ x := by
  obtain ⟨first, by_⟩ := steps
  have : ∀ L : List (Fin n), (∀ a ∈ L, u ∣ A.by_ a) →
      (u : Int) ∣ (L.map fun a => (x a : Int)).sum - (L.map fun a => (A.first a : Int)).sum := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0, by simp⟩
    | cons a L ih =>
      intro h
      obtain ⟨q, hq⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨r, hr⟩ := h a List.mem_cons_self
      obtain ⟨t, ht⟩ := hx.1 a
      refine ⟨t * r + q, ?_⟩
      have : (x a : Int) = A.first a + u * (t * r) := by
        rw [ht, hr, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm (t : Int), Int.mul_assoc]
      simp only [List.map_cons, List.sum_cons]
      rw [Int.mul_add, ← hq]
      omega
  have := Int.dvd_add first (this c.names by_)
  unfold Change.at_ at this ⊢
  rwa [show c.const + (c.names.map fun a => (A.first a : Int)).sum + ((c.names.map fun a => (x a : Int)).sum -
    (c.names.map fun a => (A.first a : Int)).sum) = c.const + (c.names.map fun a => (x a : Int)).sum by omega] at this

theorem total_at {n : Nat} (cs : List (Change n)) (I : List Nat) (x : Fin n → Nat) :
    (total cs I).at_ x = (I.map fun i => (cs.map (·.at_ x)).getD i 0).sum := by
  have one : ∀ i, (cs.map (·.at_ x)).getD i 0 = (cs.getD i ⟨0, []⟩).at_ x := by
    intro i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> rfl
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.map_cons, List.sum_cons, ← ih, one]
    unfold total Change.at_
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    omega

public section

/-- **A patch that fits lies in its node.** -/
theorem Patch.Fits.has {n : Nat} {p : Patch n} {F : Sheet n} {N : Node} (fits : p.Fits F N) (x : Fin n → Nat) (hx : p.points.Has x) :
    N.Has (F.at_ x) := by
  have same : F.at_ x = p.order.map (stretch (N.zones.zip ((p.free ++ p.rest).map (·.at_ x)))) := by
    have shape : ∀ x : Fin n → Nat, N.zones.zip ((p.free ++ p.rest).map (·.at_ x)) =
        (N.zones.zip (p.free ++ p.rest)).map fun q => (q.1, q.2.at_ x) := fun x => List.zip_map_right
    have first := fits.first
    have corners := fits.corners
    unfold Sheet.at_ at first corners ⊢
    simp only [shape] at first corners ⊢
    obtain ⟨size, first⟩ := (map_same _ _ _ _).mp first
    refine (map_same _ _ _ _).mpr ⟨size, fun q hq => Prod.ext ?_ ?_⟩
    · exact (stretch_affine F.gaps q.1).1.agree (stretch_affine _ q.2).1 p.points (congrArg Prod.fst (first q hq))
        (fun a => congrArg Prod.fst (((map_same _ _ _ _).mp (corners a)).2 q hq)) x hx.1
    · exact (stretch_affine F.gaps q.1).2.agree (stretch_affine _ q.2).2 p.points (congrArg Prod.snd (first q hq))
        (fun a => congrArg Prod.snd (((map_same _ _ _ _).mp (corners a)).2 q hq)) x hx.1
  have allows : ∀ q ∈ N.zones.zip ((p.free ++ p.rest).map (·.at_ x)), q.1.Allows q.2 := by
    intro q hq
    rw [List.zip_map_right] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact ⟨(fits.steps r hr).dvd hx, (fits.losses r hr).bound hx⟩
  unfold Node.zones at allows
  rw [List.map_append, List.zip_append (by simp [fits.sizes.1])] at allows
  refine ⟨p.free.map (·.at_ x), p.rest.map (·.at_ x), ⟨by simpa using fits.sizes, fun q hq => ?_, fun q hq => ?_, fun l hl => ?_⟩, ?_⟩
  · refine allows (q.1.toSpan, q.2) (List.mem_append_left _ ?_)
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · exact allows q (List.mem_append_right _ hq)
  · rw [← List.map_append, ← total_at]
    exact (fits.limits l hl).bound hx
  · rw [same]
    unfold Node.at_
    rw [← List.map_append]
    exact fits.order.map _

/-- **Finitely many points decide.** -/
theorem Sheet.lies_of_cover {n : Nat} (F : Sheet n) (T : List (Node × How)) (ps : List (Patch n)) (B U : Fin n → Nat)
    (covered : F.Covered T ps B U) : F.Lies T := by
  intro x hx
  obtain ⟨A, hA, has⟩ := box F.points (ps.map Patch.points) B U covered.pos covered.steps covered.firsts covered.limits covered.all x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  obtain ⟨e, at_, fits⟩ := covered.fits p hp
  exact ⟨e, List.mem_of_getElem? at_, fits.has x has⟩

theorem Sheet.Known.lies {n : Nat} {F : Sheet n} {T : List (Node × How)} (known : F.Known T) : F.Lies T := by
  obtain ⟨ps, B, U, covered⟩ := known
  exact F.lies_of_cover T ps B U covered

end

/-! ## The families of a node are sheets -/

theorem nth_val {n k : Nat} (h : k < 2 * n + 1) : (nth n k).val = k := Nat.mod_eq_of_lt h

theorem fan_one {A : Type} {n j : Nat} (h : j < n) (f g : Nat → A) (c : A) : fan n f g c (nth n (2 * j)) = f j := by
  unfold fan
  rw [nth_val (by omega), Walk.case_no (by omega), Walk.case_yes (by omega), show 2 * j / 2 = j by omega]

theorem fan_two {A : Type} {n j : Nat} (h : j < n) (f g : Nat → A) (c : A) : fan n f g c (nth n (2 * j + 1)) = g j := by
  unfold fan
  rw [nth_val (by omega), Walk.case_no (by omega), Walk.case_no (by omega), show (2 * j + 1) / 2 = j by omega]

theorem fan_last {A : Type} {n : Nat} (f g : Nat → A) (c : A) : fan n f g c (nth n (2 * n)) = c := by
  unfold fan
  rw [nth_val (by omega), Walk.case_yes rfl]

theorem periods_add (s t J K : Int) (y : Square) : plus (plus y (periods s t J)) (periods s t K) = plus y (periods s t (J + K)) := by
  unfold plus periods
  refine Prod.ext ?_ ?_ <;> simp only [Int.mul_add] <;> omega

/-- A gap with the way in which it is cut and the two numbers of periods. -/
structure Strand where
  gap : Span
  cut : Slice
  one : Nat
  two : Nat

namespace Strand

/-- The two gaps. -/
def both (r : Strand) : List (Span × Int) :=
  [({ r.gap with high := r.cut.high }, -(r.gap.loss : Int) + r.one), (r.gap, (r.two : Int))]

/-- The change of the whole gap. -/
def change (r : Strand) : Int := -(r.gap.loss : Int) + r.one + r.two

def Good (r : Strand) : Prop := (∃ t, r.one = r.cut.first + t * r.cut.step) ∧ ∃ t, r.two = t * r.cut.more

/-- A gap that is not cut. -/
def plain (p : Span × Int) : Strand := ⟨p.1, p.1.whole, (p.2 + p.1.loss).toNat, 0⟩

theorem plain_good {g : Span} {d : Int} (_ : 0 < g.unit) (ok : g.Allows d) : (plain (g, d)).Good := by
  refine ⟨⟨(d + g.loss).toNat / g.unit, ?_⟩, 0, (Nat.zero_mul _).symm⟩
  obtain ⟨⟨q, rfl⟩, low⟩ := ok
  show ((g.unit : Int) * q + g.loss).toNat = g.loss % g.unit + _ * g.unit
  have same : ((g.unit : Int) * q + g.loss).toNat % g.unit = g.loss % g.unit := by
    have : (((g.unit : Int) * q + g.loss).toNat : Int) % g.unit = (g.loss : Int) % g.unit := by
      rw [Int.toNat_of_nonneg (by omega), Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.ofNat.inj this
  have := Nat.mod_add_div ((g.unit : Int) * q + g.loss).toNat g.unit
  rw [same, Nat.mul_comm] at this
  exact this.symm

theorem plain_change {g : Span} {d : Int} (ok : g.Allows d) : (plain (g, d)).change = d := by
  have := ok.2
  show -(g.loss : Int) + ((d + g.loss).toNat : Int) + ((0 : Nat) : Int) = d
  omega

theorem plain_stretch {g : Span} {d : Int} (ok : g.Allows d) (L : List (Span × Int)) (y : Square) :
    stretch ((plain (g, d)).both ++ L) y = stretch ((g, d) :: L) y := by
  have := ok.2
  show plus (plus (stretch L y) (periods g.s g.t (if g.high ≤ along g.s g.t y then ((0 : Nat) : Int) else 0)))
    (periods g.s g.t (if g.high ≤ along g.s g.t y then -(g.loss : Int) + ((d + g.loss).toNat : Int) else 0)) =
      plus (stretch L y) (periods g.s g.t (if g.high ≤ along g.s g.t y then d else 0))
  rw [periods_add]
  congr 2
  by_cases h : g.high ≤ along g.s g.t y
  · rw [Walk.case_yes h, Walk.case_yes h, Walk.case_yes h]
    omega
  · rw [Walk.case_no h, Walk.case_no h, Walk.case_no h]
    rfl

/-- All gaps uncut. -/
theorem all_plain (P : List (Span × Int)) (pos : ∀ p ∈ P, 0 < p.1.unit) (ok : ∀ p ∈ P, p.1.Allows p.2) :
    (P.map plain).map Strand.gap = P.map Prod.fst ∧ (P.map plain).map Strand.cut = (P.map Prod.fst).map Span.whole ∧
      (P.map plain).map change = P.map Prod.snd ∧ (∀ r ∈ P.map plain, r.Good) ∧
      ∀ y, stretch ((P.map plain).flatMap both) y = stretch P y := by
  refine ⟨by rw [List.map_map]; rfl, by rw [List.map_map, List.map_map]; rfl, ?_, fun r hr => ?_, fun y => ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun p hp => plain_change (ok p hp)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact plain_good (pos p hp) (ok p hp)
  · induction P with
    | nil => rfl
    | cons p P ih =>
      rw [List.map_cons, List.flatMap_cons, plain_stretch (ok p List.mem_cons_self)]
      show plus _ _ = plus _ _
      rw [ih (fun q hq => pos q (List.mem_cons_of_mem _ hq)) fun q hq => ok q (List.mem_cons_of_mem _ hq)]

end Strand

/-- The square of the start, or the new one. -/
def Near (z : Square) (g : Span) (y : Square) : Prop := ¬(g.low ≤ along g.s g.t y ∧ along g.s g.t y < g.high) ∨ y = z

theorem kind_steps {g : Span} {d : Int} (ok : g.Allows d) : ∃ t : Nat, (d + g.loss).toNat =
    (Span.kindOf d + g.loss).toNat + t * (if Span.kindOf d < 0 then 0 else g.unit) := by
  have low := ok.2
  unfold Span.kindOf
  by_cases h : d < 0
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨⟨q, hq⟩, _⟩ := ok
    refine ⟨q.toNat, ?_⟩
    simp only [h, ite_false]
    rw [Walk.case_no (by omega)]
    have pos : 0 ≤ q ∨ (g.unit : Int) = 0 := by
      by_cases u : (g.unit : Int) = 0
      · exact Or.inr u
      · exact Or.inl (Int.not_lt.mp fun neg => h (hq ▸ Int.mul_neg_of_pos_of_neg (by omega) neg))
    have : ((q.toNat * g.unit : Nat) : Int) = d := by
      rw [Int.natCast_mul, hq]
      rcases pos with pos | none
      · rw [Int.toNat_of_nonneg pos, Int.mul_comm]
      · rw [none, Int.mul_zero, Int.zero_mul]
    omega

/-- **Every split of the strips at `z` is one of the slicings.** -/
theorem strands (z : Square) : ∀ (P : List (Span × Int)) (L' : List (Band × Nat)), (∀ p ∈ P, 0 < p.1.unit) → (∀ p ∈ P, p.1.Allows p.2) →
    (∀ p ∈ P, p.1.low ≤ (p.1.gap p.2).line ∧ (p.1.gap p.2).line + 4 * (p.1.gap p.2).width ≤ p.1.high) →
    SplitAt z (P.map cutOf) L' →
    ∃ R : List Strand, R.map Strand.gap = P.map Prod.fst ∧ R.map Strand.cut ∈ slicings z (P.map Prod.fst) ∧
      R.map Strand.change = P.map Prod.snd ∧ (∀ r ∈ R, r.Good) ∧
      ∀ y, (∀ p ∈ P, Near z p.1 y) → place L' y = stretch (R.flatMap Strand.both) y := by
  intro P
  induction P with
  | nil =>
    intro L' _ _ _ split
    cases split
    exact ⟨[], rfl, List.mem_singleton_self _, rfl, fun r hr => (by cases hr), fun _ _ => rfl⟩
  | cons p P ih =>
    obtain ⟨g, d⟩ := p
    intro L' pos ok within split
    have pos0 : 0 < g.unit := pos (g, d) List.mem_cons_self
    have ok0 : g.Allows d := ok (g, d) List.mem_cons_self
    have within0 : g.low ≤ (g.gap d).line ∧ (g.gap d).line + 4 * (g.gap d).width ≤ g.high := within (g, d) List.mem_cons_self
    have amount := Span.change ok0
    have low := ok0.2
    have ih := fun M => ih M (fun q hq => pos q (List.mem_cons_of_mem _ hq)) (fun q hq => ok q (List.mem_cons_of_mem _ hq))
      (fun q hq => within q (List.mem_cons_of_mem _ hq))
    -- One more strand in front.
    have front : ∀ (r : Strand) (M : List (Band × Nat)) (head : List (Band × Nat)), r.gap = g → r.cut ∈ g.slices z → r.change = d → r.Good →
        SplitAt z (P.map cutOf) M →
        (∀ y, Near z g y → place (head ++ M) y = plus (place M y) (periods g.s g.t ((if g.high ≤ along g.s g.t y then (r.two : Int) else 0) +
          (if r.cut.high ≤ along g.s g.t y then -(g.loss : Int) + r.one else 0)))) →
        ∃ R : List Strand, R.map Strand.gap = ((g, d) :: P).map Prod.fst ∧ R.map Strand.cut ∈ slicings z (((g, d) :: P).map Prod.fst) ∧
          R.map Strand.change = ((g, d) :: P).map Prod.snd ∧ (∀ r ∈ R, r.Good) ∧
          ∀ y, (∀ p ∈ (g, d) :: P, Near z p.1 y) → place (head ++ M) y = stretch (R.flatMap Strand.both) y := by
      intro r M head same slice change good split moves
      obtain ⟨R, gaps, cuts, changes, goods, places⟩ := ih M split
      refine ⟨r :: R, by simp [same, gaps], ?_, by simp [change, changes], fun q hq => ?_, fun y hy => ?_⟩
      · exact List.mem_flatMap.mpr ⟨r.cut, slice, List.mem_map_of_mem cuts⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact good
        · exact goods q hq
      · rw [moves y (hy (g, d) List.mem_cons_self), places y fun q hq => hy q (List.mem_cons_of_mem _ hq), ← periods_add, ← same]
        rfl
    have kind := Span.kindOf_kind ok0
    have known := (g.mem_kinds _).mpr kind
    have same := Span.gap_kind (g := g) d
    have split : SplitAt z (((g.gap d).toBand, g.copies d) :: P.map cutOf) L' := split
    generalize copies : g.copies d = c at split
    generalize band : (g.gap d).toBand = b at split
    cases split with
    | @keep _ _ _ M out rest =>
      subst band copies
      have out : ¬((g.gap d).line ≤ along g.s g.t z ∧ along g.s g.t z < (g.gap d).line + 4 * (g.gap d).width) := out
      have step : ∀ y, place ([((g.gap d).toBand, g.copies d)] ++ M) y =
          plus (place M y) (periods g.s g.t (if (g.gap d).line ≤ along g.s g.t y then d else 0)) := by
        intro y
        show plus (place M y) (periods g.s g.t (if (g.gap d).line ≤ along g.s g.t y then ((g.copies d : Int) - 1) * (g.width d : Int)
          else 0)) = _
        rw [amount]
      by_cases zone : g.low ≤ along g.s g.t z ∧ along g.s g.t z < g.high
      · by_cases below : along g.s g.t z < (g.gap d).line
        · refine front ⟨g, ⟨(Span.kindOf d + g.loss).toNat, if Span.kindOf d < 0 then 0 else g.unit, 0, g.high⟩, (d + g.loss).toNat, 0⟩ M
            [((g.gap d).toBand, g.copies d)] rfl ?_ ?_ ⟨kind_steps ok0, 0, rfl⟩ rest fun y hy => ?_
          · unfold Span.slices
            rw [Walk.case_no (not_not_intro zone)]
            refine List.mem_flatMap.mpr ⟨_, known, ?_⟩
            rw [same, Walk.case_yes below]
            exact List.mem_singleton_self _
          · show -(g.loss : Int) + ((d + g.loss).toNat : Int) + ((0 : Nat) : Int) = d
            omega
          · rw [step]
            congr 2
            show _ = (if g.high ≤ along g.s g.t y then ((0 : Nat) : Int) else 0) +
              (if g.high ≤ along g.s g.t y then -(g.loss : Int) + ((d + g.loss).toNat : Int) else 0)
            rcases hy with hy | rfl <;> split <;> split <;> omega
        · refine front ⟨g, ⟨(Span.kindOf d + g.loss).toNat, if Span.kindOf d < 0 then 0 else g.unit, 0, along g.s g.t z⟩,
            (d + g.loss).toNat, 0⟩ M [((g.gap d).toBand, g.copies d)] rfl ?_ ?_ ⟨kind_steps ok0, 0, rfl⟩ rest fun y hy => ?_
          · unfold Span.slices
            rw [Walk.case_no (not_not_intro zone)]
            refine List.mem_flatMap.mpr ⟨_, known, ?_⟩
            rw [same, Walk.case_no below, Walk.case_yes (by omega)]
            exact List.mem_singleton_self _
          · show -(g.loss : Int) + ((d + g.loss).toNat : Int) + ((0 : Nat) : Int) = d
            omega
          · rw [step]
            congr 2
            show _ = (if g.high ≤ along g.s g.t y then ((0 : Nat) : Int) else 0) +
              (if along g.s g.t z ≤ along g.s g.t y then -(g.loss : Int) + ((d + g.loss).toNat : Int) else 0)
            rcases hy with hy | rfl <;> split <;> split <;> split <;> omega
      · refine front (Strand.plain (g, d)) M [((g.gap d).toBand, g.copies d)] rfl ?_ (Strand.plain_change ok0)
          (Strand.plain_good pos0 ok0) rest fun y hy => ?_
        · unfold Span.slices
          rw [Walk.case_yes zone]
          exact List.mem_singleton_self _
        · rw [step]
          congr 2
          show _ = (if g.high ≤ along g.s g.t y then ((0 : Nat) : Int) else 0) +
            (if g.high ≤ along g.s g.t y then -(g.loss : Int) + ((d + g.loss).toNat : Int) else 0)
          have hy : ¬(g.low ≤ along g.s g.t y ∧ along g.s g.t y < g.high) := by
            rcases hy with hy | rfl
            · exact hy
            · exact zone
          split <;> split <;> omega
    | @cut _ i l _ M ins rest =>
      subst band
      have ins : (g.gap d).line ≤ along g.s g.t z ∧ along g.s g.t z < (g.gap d).line + 4 * (g.gap d).width := ins
      have gain : ¬d < 0 := by
        intro neg
        unfold Span.copies at copies
        rw [Walk.case_yes neg] at copies
        omega
      have width : g.width d = g.unit := Walk.case_no gain
      have kind0 : Span.kindOf d = 0 := Walk.case_no gain
      rw [copies, width] at amount
      have amount : ((i * g.unit : Nat) : Int) + ((l * g.unit : Nat) : Int) = d := by
        rw [← amount, Int.natCast_mul, Int.natCast_mul, ← Int.add_mul]
        congr 1
        omega
      refine front ⟨g, ⟨g.loss, g.unit, g.unit, along g.s g.t z⟩, g.loss + i * g.unit, l * g.unit⟩ M
        [({ (g.gap d).toBand with line := along g.s g.t z }, i + 1), ({ (g.gap d).toBand with line := along g.s g.t z + 1 }, l + 1)]
        rfl ?_ ?_ ⟨⟨i, rfl⟩, l, rfl⟩ rest fun y hy => ?_
      · unfold Span.slices
        rw [Walk.case_no (not_not_intro ⟨by omega, by omega⟩)]
        refine List.mem_flatMap.mpr ⟨_, known, ?_⟩
        rw [same, Walk.case_no (by omega), Walk.case_no (by omega), Walk.case_no (by omega)]
        exact List.mem_singleton_self _
      · show -(g.loss : Int) + ((g.loss + i * g.unit : Nat) : Int) + ((l * g.unit : Nat) : Int) = d
        omega
      · show plus (plus (place M y) (periods g.s g.t (if along g.s g.t z + 1 ≤ along g.s g.t y then
            (((l + 1 : Nat) : Int) - 1) * (g.width d : Int) else 0))) (periods g.s g.t (if along g.s g.t z ≤ along g.s g.t y then
            (((i + 1 : Nat) : Int) - 1) * (g.width d : Int) else 0)) =
          plus (place M y) (periods g.s g.t ((if g.high ≤ along g.s g.t y then ((l * g.unit : Nat) : Int) else 0) +
            (if along g.s g.t z ≤ along g.s g.t y then -(g.loss : Int) + ((g.loss + i * g.unit : Nat) : Int) else 0)))
        rw [periods_add, width]
        have one : ∀ k : Nat, (((k + 1 : Nat) : Int) - 1) * (g.unit : Int) = ((k * g.unit : Nat) : Int) := by
          intro k
          rw [Int.natCast_mul]
          congr 1
          omega
        rw [one, one]
        congr 2
        rcases hy with hy | rfl <;> split <;> split <;> split <;> omega

theorem flat_congr {A B : Type} {f g : A → List B} : ∀ L : List A, (∀ a ∈ L, f a = g a) → L.flatMap f = L.flatMap g
  | [], _ => rfl
  | a :: L, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, flat_congr L fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The numbers of the strands are a point of the family. -/
theorem family_has (N : Node) (Q : List Square) (ray : List Span) (R : List Strand) (ds : List Int) (gaps : R.map Strand.gap = N.zones)
    (changes : R.map Strand.change = ds) (good : ∀ r ∈ R, r.Good)
    (limits : ∀ l ∈ N.limits, -(l.2 : Int) ≤ (l.1.map fun i => ds.getD i 0).sum) (m : Nat) (single : ray.length = 1 ∨ m = 0) :
    ∃ x, (N.family Q (R.map Strand.cut) ray).points.Has x ∧
      (N.family Q (R.map Strand.cut) ray).at_ x = Q.map (stretch (R.flatMap Strand.both ++ ray.map fun g => (g, (m : Int)))) := by
  have size : R.length = N.zones.length := by rw [← gaps, List.length_map]
  let X : Nat → Nat := fun j => ((R[j]?).map Strand.one).getD 0
  let Y : Nat → Nat := fun j => ((R[j]?).map Strand.two).getD 0
  refine ⟨fan _ X Y m, ⟨fun a => ?_, fun l hl => ?_⟩, ?_⟩
  · show ∃ t, fan _ X Y m a = fan _ (fun j => (((R.map Strand.cut)[j]?).map Slice.first).getD 0) (fun _ => 0) 0 a +
      t * fan _ (fun j => (((R.map Strand.cut)[j]?).map Slice.step).getD 0) (fun j => (((R.map Strand.cut)[j]?).map Slice.more).getD 0)
        ray.length a
    unfold fan
    by_cases last : a.val = 2 * N.zones.length
    · simp only [last, ite_true]
      rcases single with one | none
      · exact ⟨m, by rw [one]; omega⟩
      · exact ⟨0, by omega⟩
    · simp only [last, ite_false, List.getElem?_map]
      show ∃ t, (if a.val % 2 = 0 then ((R[a.val / 2]?).map Strand.one).getD 0 else ((R[a.val / 2]?).map Strand.two).getD 0) = _
      cases h : R[a.val / 2]? with
      | none => exact ⟨0, by simp⟩
      | some r =>
        obtain ⟨⟨t, ht⟩, u, hu⟩ := good r (List.mem_of_getElem? h)
        by_cases even : a.val % 2 = 0
        · exact ⟨t, by simpa [even] using ht⟩
        · exact ⟨u, by simpa [even] using hu⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    have bound := limits k hk
    show losses N.zones k.1 - k.2 ≤ ((k.1.flatMap fun i =>
      if i < N.zones.length then [nth _ (2 * i), nth _ (2 * i + 1)] else []).map (fan _ X Y m)).sum
    have all : ∀ I : List Nat, (((I.flatMap fun i => if i < N.zones.length then [nth _ (2 * i), nth _ (2 * i + 1)] else []).map
        (fan N.zones.length X Y m)).sum : Int) = (losses N.zones I : Int) + (I.map fun i => ds.getD i 0).sum := by
      intro I
      induction I with
      | nil => rfl
      | cons i I ih =>
        have head : ((((if i < N.zones.length then [nth N.zones.length (2 * i), nth _ (2 * i + 1)] else []).map
            (fan N.zones.length X Y m)).sum : Nat) : Int) = (((N.zones[i]?).map Span.loss).getD 0 : Nat) + ds.getD i 0 := by
          rw [← gaps, ← changes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
          by_cases h : i < N.zones.length
          · have at_ : R[i]? = some (R[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
            rw [Walk.case_yes (by rw [List.length_map]; omega)]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            rw [List.length_map, size, fan_one h, fan_two h]
            simp only [X, Y, at_, Option.map_some, Option.getD_some, Strand.change]
            omega
          · rw [Walk.case_no (by rw [List.length_map]; omega), List.getElem?_eq_none (by omega)]
            rfl
        have cons : losses N.zones (i :: I) = ((N.zones[i]?).map Span.loss).getD 0 + losses N.zones I := by
          unfold losses
          rw [List.map_cons, List.sum_cons]
        rw [List.flatMap_cons, List.map_append, List.sum_append, Int.natCast_add, ih, head, cons, List.map_cons, List.sum_cons]
        omega
    have := all k.1
    omega
  · unfold Sheet.at_
    show Q.map (stretch ((pieces N.zones (R.map Strand.cut) ++ ray.map fun g => (g, (⟨0, [nth _ (2 * N.zones.length)]⟩ : Change _))).map
      fun p : Span × Change (2 * N.zones.length + 1) => (p.1, p.2.at_ (fan _ X Y m)))) = _
    congr 2
    rw [List.map_append]
    congr 1
    · unfold pieces
      have zip : N.zones.zip (R.map Strand.cut) = R.map fun r => (r.gap, r.cut) := by rw [← gaps, List.zip_map']
      rw [zip, List.zipIdx_map, List.flatMap_map, List.map_flatMap]
      have flat : R.flatMap Strand.both = R.zipIdx.flatMap fun p : Strand × Nat => p.1.both := by
        conv => lhs; rw [← List.zipIdx_map_fst 0 R]
        rw [List.flatMap_map]
      rw [flat]
      refine flat_congr _ fun p hp => ?_
      obtain ⟨r, j⟩ := p
      have at_ : R[j]? = some r := List.mk_mem_zipIdx_iff_getElem?.mp hp
      have less : j < N.zones.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        omega
      show [({ r.gap with high := r.cut.high }, -(r.gap.loss : Int) + (((fan _ X Y m (nth _ (2 * j)) : Nat) : Int) + 0)),
        (r.gap, (0 : Int) + (((fan _ X Y m (nth _ (2 * j + 1)) : Nat) : Int) + 0))] = r.both
      rw [fan_one less, fan_two less]
      simp only [X, Y, at_, Option.map_some, Option.getD_some, Strand.both, Int.add_zero, Int.zero_add]
    · rw [List.map_map]
      refine List.map_congr_left fun g _ => ?_
      show (g, (0 : Int) + (((fan _ X Y m (nth _ (2 * N.zones.length)) : Nat) : Int) + 0)) = _
      rw [fan_last]
      simp

/-! ## The three hypotheses -/

theorem Node.zones_all (N : Node) {a b : List Int} (ok : N.Allowed a b) : ∀ p ∈ N.zones.zip (a ++ b), p.1.Allows p.2 := by
  intro p hp
  unfold Node.zones at hp
  rw [List.zip_append (by rw [List.length_map, ok.sizes.1])] at hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ok.free q hq
  · exact ok.rest p hp

theorem Node.zones_size (N : Node) {a b : List Int} (ok : N.Allowed a b) : N.zones.length = (a ++ b).length := by
  unfold Node.zones
  rw [List.length_append, List.length_append, List.length_map, ok.sizes.1, ok.sizes.2]

theorem Node.zones_sound (N : Node) (sound : N.Sound) : ∀ g ∈ N.zones, g.Sound N.squares := by
  intro g hg
  unfold Node.zones at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact sound.free c hc
  · exact sound.rest g hg

theorem zip_fst {A B : Type} (L : List A) (M : List B) (size : L.length = M.length) : (L.zip M).map Prod.fst = L :=
  List.map_fst_zip (by omega)

theorem zip_snd {A B : Type} (L : List A) (M : List B) (size : L.length = M.length) : (L.zip M).map Prod.snd = M :=
  List.map_snd_zip (by omega)

theorem mem_slicings (z : Square) : ∀ R : List Strand, R.map Strand.cut ∈ slicings z (R.map Strand.gap) → ∀ r ∈ R, r.cut ∈ r.gap.slices z
  | [], _, _, hr => by cases hr
  | q :: R, h, r, hr => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
    obtain ⟨M, hM, same⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hc
    · exact mem_slicings z R hM r hr

/-- The slices depend only on the side of the square. -/
theorem slicings_same (z y : Square) : ∀ Z : List Span, (∀ g ∈ Z, g.slices y = g.slices z) → slicings y Z = slicings z Z
  | [], _ => rfl
  | g :: Z, h => by
    unfold slicings
    rw [h g List.mem_cons_self, slicings_same z y Z fun f hf => h f (List.mem_cons_of_mem _ hf)]

theorem stretch_last (g : Span) (d : Int) (L : List (Span × Int)) (y : Square) :
    stretch (L ++ [(g, d)]) y = plus (stretch L y) (periods g.s g.t (if g.high ≤ along g.s g.t y then d else 0)) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show plus (stretch (L ++ [(g, d)]) y) _ = plus (plus (stretch L y) _) _
    rw [ih]
    unfold plus
    refine Prod.ext ?_ ?_ <;> simp only [] <;> omega

theorem stretch_shift (w z : Square) : ∀ P : List (Span × Int),
    (∀ p ∈ P, p.1.high ≤ along p.1.s p.1.t (plus z w) ↔ p.1.high ≤ along p.1.s p.1.t z) → stretch P (plus z w) = plus (stretch P z) w := by
  intro P
  induction P with
  | nil => exact fun _ => rfl
  | cons p P ih =>
    intro same
    have e : (if p.1.high ≤ along p.1.s p.1.t (plus z w) then p.2 else 0) = if p.1.high ≤ along p.1.s p.1.t z then p.2 else 0 :=
      ite_congr (propext (same p List.mem_cons_self)) (fun _ => rfl) fun _ => rfl
    show plus (stretch P (plus z w)) (periods _ _ (if p.1.high ≤ along p.1.s p.1.t (plus z w) then p.2 else 0)) =
      plus (plus (stretch P z) (periods _ _ (if p.1.high ≤ along p.1.s p.1.t z then p.2 else 0))) w
    rw [ih fun q hq => same q (List.mem_cons_of_mem _ hq), e]
    unfold plus
    refine Prod.ext ?_ ?_ <;> simp only [] <;> omega

theorem along_sum (s t : Int) (p q : Square) : along s t (plus p q) = along s t p + along s t q := by
  unfold along plus
  simp only [Int.mul_add]
  omega

theorem along_target (s t : Int) (z v : Square) (m : Nat) : along s t (target z v m) = along s t z + along s t v * m := by
  unfold target
  rw [along_sum]
  unfold along
  simp only []
  rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]

theorem Node.Settled.sound {N : Node} {how : How} (settled : N.Settled how) : N.Sound := by
  cases how with
  | walk h =>
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · rw [settled.1] at hg
      cases hg
    · rw [settled.2.1] at hg
      cases hg
  | reasons halts seen last => exact settled.1
  | lists h last => exact settled.1
  | split => exact settled.elim

public section

/-- **A split node**: its starts lie in the nodes of the list if its sheet does. -/
theorem Node.has_of_sheet (N : Node) (T : List (Node × How)) (pos : ∀ g ∈ N.zones, 0 < g.unit)
    (lies : (N.family N.squares (N.zones.map Span.whole) []).Lies T) (P : List Square) (has : N.Has P) : ∃ e ∈ T, e.1.Has P := by
  obtain ⟨a, b, ok, same⟩ := has
  have size := N.zones_size ok
  obtain ⟨gaps, cuts, changes, good, places⟩ := Strand.all_plain (N.zones.zip (a ++ b)) (fun p hp => pos p.1 (List.of_mem_zip hp).1)
    (N.zones_all ok)
  rw [zip_fst _ _ size] at gaps cuts
  rw [zip_snd _ _ size] at changes
  obtain ⟨x, hx, at_⟩ := family_has N N.squares [] _ _ gaps changes good ok.limits 0 (Or.inr rfl)
  rw [cuts] at hx at_
  obtain ⟨e, he, has⟩ := lies x hx
  refine ⟨e, he, has.perm (same.trans (List.Perm.of_eq ?_))⟩
  rw [at_, List.map_nil, List.append_nil]
  exact List.map_congr_left fun y _ => (places y).symm

/-- **A next square**, anywhere to the gaps. -/
theorem Node.reaches_square (N : Node) (T : List (Node × How)) (sound : N.Sound) (z : Square)
    (lies : ∀ qs ∈ slicings z N.zones, (N.family (N.squares ++ [z]) qs []).Lies T) : Reaches T N z := by
  intro _ a b ok L' split
  have size := N.zones_size ok
  have within := N.zones_sound sound
  rw [N.cuts_eq a b ok.sizes.1] at split
  obtain ⟨R, gaps, cuts, changes, good, places⟩ := strands z (N.zones.zip (a ++ b)) L'
    (fun p hp => (within p.1 (List.of_mem_zip hp).1).step) (N.zones_all ok)
    (fun p hp => (within p.1 (List.of_mem_zip hp).1).within (N.zones_all ok p hp)) split
  rw [zip_fst _ _ size] at gaps cuts
  rw [zip_snd _ _ size] at changes
  obtain ⟨x, hx, at_⟩ := family_has N (N.squares ++ [z]) [] R _ gaps changes good ok.limits 0 (Or.inr rfl)
  obtain ⟨e, he, has⟩ := lies _ cuts x hx
  refine ⟨e, he, has.perm (List.Perm.of_eq ?_)⟩
  rw [at_, List.map_nil, List.append_nil]
  refine List.map_congr_left fun y hy => places y fun p hp => ?_
  rcases List.mem_append.mp hy with hy | hy
  · exact Or.inl ((within p.1 (List.of_mem_zip hp).1).free y hy)
  · exact Or.inr (List.mem_singleton.mp hy)

/-- **All squares of one kind on the last highway.** -/
theorem Node.reaches_ray (N : Node) (T : List (Node × How)) (sound : N.Sound) (z v : Square) (away : N.Away z v)
    (lies : ∀ qs ∈ slicings z N.zones, (N.family (N.squares ++ [z]) qs [rayGap z v]).Lies T) (m : Nat) :
    Reaches T N (target z v m) := by
  intro _ a b ok L' split
  have size := N.zones_size ok
  have within := N.zones_sound sound
  -- The square lies to every zone as `z` does.
  have side : ∀ g ∈ N.zones, along g.s g.t (target z v m) = along g.s g.t z ∨
      (g.high ≤ along g.s g.t (target z v m) ∧ g.high ≤ along g.s g.t z) ∨
      (along g.s g.t (target z v m) < g.low ∧ along g.s g.t z < g.low) := by
    intro g hg
    rw [along_target]
    rcases away.zones g hg with none | ⟨up, high⟩ | ⟨down, less⟩
    · rw [none, Int.zero_mul]
      omega
    · have := Int.mul_nonneg up (Int.natCast_nonneg m)
      omega
    · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos down) (Int.natCast_nonneg m)
      rw [Int.neg_mul] at this
      omega
  have slices : ∀ g ∈ N.zones, g.slices (target z v m) = g.slices z := by
    intro g hg
    unfold Span.slices
    rcases side g hg with same | out | out
    · rw [same]
    · rw [Walk.case_yes (by omega), Walk.case_yes (by omega)]
    · rw [Walk.case_yes (by omega), Walk.case_yes (by omega)]
  rw [N.cuts_eq a b ok.sizes.1] at split
  obtain ⟨R, gaps, cuts, changes, good, places⟩ := strands (target z v m) (N.zones.zip (a ++ b)) L'
    (fun p hp => (within p.1 (List.of_mem_zip hp).1).step) (N.zones_all ok)
    (fun p hp => (within p.1 (List.of_mem_zip hp).1).within (N.zones_all ok p hp)) split
  rw [zip_fst _ _ size] at gaps cuts
  rw [zip_snd _ _ size] at changes
  rw [slicings_same z _ _ slices] at cuts
  obtain ⟨x, hx, at_⟩ := family_has N (N.squares ++ [z]) [rayGap z v] R _ gaps changes good ok.limits m (Or.inl rfl)
  obtain ⟨e, he, has⟩ := lies _ cuts x hx
  refine ⟨e, he, has.perm (List.Perm.of_eq ?_)⟩
  -- The two gaps of a strand move `z` and the square in the same way.
  have shifted : stretch (R.flatMap Strand.both) (target z v m) = plus (stretch (R.flatMap Strand.both) z) (v.1 * m, v.2 * m) := by
    refine stretch_shift _ z _ fun p hp => ?_
    obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hp
    have hg : r.gap ∈ N.zones := gaps ▸ List.mem_map_of_mem hr
    have cut := mem_slicings z R (gaps ▸ cuts) r hr
    have zone := (within _ hg).within (d := 0) ⟨⟨0, by simp⟩, by omega⟩
    have both : p = ({ r.gap with high := r.cut.high }, -(r.gap.loss : Int) + r.one) ∨ p = (r.gap, (r.two : Int)) := by
      simpa [Strand.both] using hp
    show p.1.high ≤ along p.1.s p.1.t (target z v m) ↔ _
    rcases side _ hg with same | out | out
    · rcases both with rfl | rfl
      · show r.cut.high ≤ along r.gap.s r.gap.t (target z v m) ↔ r.cut.high ≤ along r.gap.s r.gap.t z
        rw [same]
      · show r.gap.high ≤ along r.gap.s r.gap.t (target z v m) ↔ r.gap.high ≤ along r.gap.s r.gap.t z
        rw [same]
    all_goals
      have whole : r.cut = r.gap.whole := by
        unfold Span.slices at cut
        rw [Walk.case_yes (by omega)] at cut
        exact List.mem_singleton.mp cut
      rcases both with rfl | rfl
      · show r.cut.high ≤ along r.gap.s r.gap.t (target z v m) ↔ r.cut.high ≤ along r.gap.s r.gap.t z
        rw [whole]
        show r.gap.high ≤ _ ↔ r.gap.high ≤ _
        omega
      · show r.gap.high ≤ along r.gap.s r.gap.t (target z v m) ↔ r.gap.high ≤ along r.gap.s r.gap.t z
        omega
  have moved : ∀ y ∈ N.squares ++ [target z v m], place L' y = stretch (R.flatMap Strand.both) y := by
    intro y hy
    refine places y fun p hp => ?_
    rcases List.mem_append.mp hy with hy | hy
    · exact Or.inl ((within p.1 (List.of_mem_zip hp).1).free y hy)
    · exact Or.inr (List.mem_singleton.mp hy)
  rw [at_]
  unfold varied
  rw [List.map_congr_left moved, List.map_append, List.map_append]
  congr 1
  · refine List.map_congr_left fun y hy => ?_
    rw [List.map_cons, List.map_nil, stretch_last]
    show _ = plus _ (periods _ _ (if along (v.1 / 2) (v.2 / 2) z ≤ along (v.1 / 2) (v.2 / 2) y then (m : Int) else 0))
    rw [Walk.case_no (by have := away.old y hy; omega)]
    simp [plus, periods]
  · rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.map_cons, List.map_nil, stretch_last, shifted]
    show [_] = [plus _ (periods (v.1 / 2) (v.2 / 2) (if along (v.1 / 2) (v.2 / 2) z ≤ along (v.1 / 2) (v.2 / 2) z then (m : Int) else 0))]
    rw [Walk.case_yes (Int.le_refl _)]
    have shift : periods (v.1 / 2) (v.2 / 2) m = (v.1 * m, v.2 * m) := by
      unfold periods
      obtain ⟨one, two⟩ := away.shift
      refine Prod.ext ?_ ?_
      · show 2 * (v.1 / 2) * (m : Int) = v.1 * m
        rw [show 2 * (v.1 / 2) = v.1 by omega]
      · show 2 * (v.2 / 2) * (m : Int) = v.2 * m
        rw [show 2 * (v.2 / 2) = v.2 by omega]
    rw [shift]

/-- **Finitely many cases for all periods**: the first `b` periods one by one, and the others at once. -/
theorem reaches_far (N : Node) (T : List (Node × How)) (z v : Square) (b : Nat) (head : ∀ m, m < b → Reaches T N (target z v m))
    (tail : ∀ m, Reaches T N (target (target z v b) v m)) (m : Nat) : Reaches T N (target z v m) := by
  by_cases h : m < b
  · exact head m h
  · have : target z v m = target (target z v b) v (m - b) := by
      have e : (m : Int) = b + (m - b : Nat) := by omega
      unfold target plus
      refine Prod.ext ?_ ?_ <;> simp only [e, Int.mul_add] <;> omega
    rw [this]
    exact tail (m - b)

/-- **What has been checked delivers the tree.** -/
theorem Certified.tree {K : Nat} {T : List (Node × How)} (cert : Certified K T) : Tree K T := by
  have square : ∀ e ∈ T, e.2 ≠ .split → ∀ z, Handled T e.1 z → Reaches T e.1 z := fun e he whole z handled =>
    e.1.reaches_square T (cert.settled e he whole).sound z fun qs hqs => (handled qs hqs).lies
  refine ⟨?_, cert.settled, fun i e at_ split P has => ?_, cert.margins, fun e he whole few n hn new => ?_,
    fun e he whole few i hi fresh m => ?_⟩
  · obtain ⟨e, he, squares, free, rest⟩ := cert.root
    refine ⟨e, he, [], [], ⟨by simp [free, rest], fun p hp => ?_, fun p hp => ?_, fun l _ => ?_⟩, ?_⟩
    · rw [List.zip_nil_right] at hp
      cases hp
    · rw [List.zip_nil_right] at hp
      cases hp
    · have : ∀ I : List Nat, (I.map fun i => (([] : List Int) ++ []).getD i 0).sum = 0 := by
        intro I
        induction I with
        | nil => rfl
        | cons i I ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      rw [this]
      omega
    · unfold Node.at_
      rw [squares]
      exact List.Perm.refl _
  · obtain ⟨pos, known⟩ := cert.parts i e at_ split
    obtain ⟨f, hf, has⟩ := e.1.has_of_sheet _ pos known.lies P has
    obtain ⟨j, at_⟩ := List.getElem?_of_mem hf
    rw [List.getElem?_drop] at at_
    exact ⟨i + 1 + j, f, by omega, at_, has⟩
  · have new' := new
    obtain ⟨out, k, ⟨here, first⟩, before⟩ := new'
    have le : k ≤ n := Nat.not_lt.mp fun less => first n less rfl
    have arrives : Arrives e.1.squares k := by
      refine ⟨by rw [here]; exact out, fun m hm => by rw [here]; exact first m hm, fun y hy => ?_⟩
      obtain ⟨m, hm, at_, _⟩ := before y hy
      exact ⟨m, hm, at_⟩
    have := square e he whole _ (cert.near e he whole few k (by omega) arrives)
    rw [here] at this
    exact this new
  · obtain ⟨b, z, v, rfl, rfl, head, away, known⟩ := cert.far e he whole few i hi fresh
    exact reaches_far e.1 T _ _ b (fun m hm => square e he whole _ (head m hm))
      (e.1.reaches_ray T (cert.settled e he whole).sound _ _ away fun qs hqs => (known qs hqs).lies) m

/-- **A finite certificate proves the theorem for `K` squares.** -/
theorem Certified.highway {K : Nat} {T : List (Node × How)} (cert : Certified K T) (S : List Square) (few : S.length ≤ K) :
    Highway (start S) := tree_highway_of K T cert.tree S few

end

/-! ## The checks are finite -/

public section

theorem Family.has_iff {n : Nat} (A : Family n) (x : Fin n → Nat) :
    A.Has x ↔ (∀ a, A.first a ≤ x a ∧ A.by_ a ∣ x a - A.first a) ∧ ∀ l ∈ A.limits, l.2 ≤ (l.1.map x).sum := by
  refine and_congr (forall_congr' fun a => ⟨?_, ?_⟩) Iff.rfl
  · rintro ⟨t, h⟩
    exact ⟨by omega, t, by rw [h, Nat.add_sub_cancel_left, Nat.mul_comm]⟩
  · rintro ⟨le, t, h⟩
    exact ⟨t, by rw [Nat.mul_comm, ← h]; omega⟩

instance {n : Nat} (A : Family n) (x : Fin n → Nat) : Decidable (A.Has x) := decidable_of_iff _ (A.has_iff x).symm

/-- All functions with values in given lists. -/
@[expose] def grid : (n : Nat) → (Fin n → List Nat) → List (Fin n → Nat)
  | 0, _ => [fun _ => 0]
  | n + 1, V => (V 0).flatMap fun k => (grid n fun a => V a.succ).map fun x => Fin.cases k x

theorem mem_grid : ∀ (n : Nat) (V : Fin n → List Nat) (x : Fin n → Nat), (∀ a, x a ∈ V a) → x ∈ grid n V
  | 0, _, x, _ => List.mem_singleton.mpr (funext fun a => a.elim0)
  | n + 1, V, x, h => by
    refine List.mem_flatMap.mpr ⟨x 0, h 0, List.mem_map.mpr ⟨fun a => x a.succ, mem_grid n _ _ fun a => h a.succ, ?_⟩⟩
    funext a
    cases a using Fin.cases <;> rfl

/-- The points of a family below given bounds. -/
@[expose] def Family.below {n : Nat} (A : Family n) (E : Fin n → Nat) : List (Fin n → Nat) :=
  grid n fun a => (List.range (E a)).filter fun k => decide (A.first a ≤ k ∧ A.by_ a ∣ k - A.first a)

theorem Family.all_below {n : Nat} (A : Family n) (E : Fin n → Nat) (Q : (Fin n → Nat) → Prop) :
    (∀ x ∈ A.below E, (∀ a, x a < E a) → A.Has x → Q x) ↔ ∀ x, (∀ a, x a < E a) → A.Has x → Q x := by
  refine ⟨fun h x less has => h x (mem_grid n _ x fun a => ?_) less has, fun h x _ => h x⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (less a), decide_eq_true (((A.has_iff x).mp has).1 a)⟩

instance {n : Nat} (c : Change n) (A : Family n) (u : Nat) : Decidable (c.Steps A u) := inferInstanceAs (Decidable (_ ∧ _))
instance {n : Nat} (c : Change n) (A : Family n) (v : Int) : Decidable (c.Least A v) := inferInstanceAs (Decidable (_ ∨ _))

instance {n : Nat} (p : Patch n) (F : Sheet n) (N : Node) : Decidable (p.Fits F N) :=
  decidable_of_iff (p.order.Perm N.squares ∧ (p.free.length = N.free.length ∧ p.rest.length = N.rest.length) ∧
      (∀ q ∈ N.zones.zip (p.free ++ p.rest), q.2.Steps p.points q.1.unit) ∧
      (∀ q ∈ N.zones.zip (p.free ++ p.rest), q.2.Least p.points (-(q.1.loss : Int))) ∧
      (∀ l ∈ N.limits, (total (p.free ++ p.rest) l.1).Least p.points (-(l.2 : Int))) ∧
      F.at_ p.points.first = p.order.map (stretch (N.zones.zip ((p.free ++ p.rest).map (·.at_ p.points.first)))) ∧
      ∀ a, F.at_ (p.points.corner a) = p.order.map (stretch (N.zones.zip ((p.free ++ p.rest).map (·.at_ (p.points.corner a))))))
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

instance (T : List (Node × How)) (k : Nat) (Q : Node × How → Prop) [DecidablePred Q] : Decidable (∃ e, T[k]? = some e ∧ Q e) :=
  match h : T[k]? with
  | none => isFalse fun ⟨_, no, _⟩ => by cases no
  | some e => decidable_of_iff (Q e) ⟨fun q => ⟨e, rfl, q⟩, fun ⟨_, same, q⟩ => by cases same; exact q⟩

/-- **Whether given patches cover a sheet is a finite check.** -/
instance {n : Nat} (F : Sheet n) (T : List (Node × How)) (ps : List (Patch n)) (B U : Fin n → Nat) : Decidable (F.Covered T ps B U) :=
  decidable_of_iff ((∀ p ∈ ps, ∃ e, T[p.node]? = some e ∧ p.Fits F e.1) ∧ (∀ a, 0 < U a) ∧
      (∀ A ∈ F.points :: ps.map Patch.points, ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0) ∧
      (∀ A ∈ F.points :: ps.map Patch.points, ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a)) ∧
      (∀ A ∈ F.points :: ps.map Patch.points, ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a) ∧
      ∀ x ∈ F.points.below fun a => B a + U a, (∀ a, x a < B a + U a) → F.points.Has x → ∃ A ∈ ps.map Patch.points, A.Has x)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, (F.points.all_below _ _).mp f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, (F.points.all_below _ _).mpr f⟩⟩

instance (S : List Square) (n : Nat) : Decidable (Arrives S n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (N : Node) (z v : Square) : Decidable (N.Away z v) :=
  decidable_of_iff (((v.1 = 2 ∨ v.1 = -2) ∧ (v.2 = 2 ∨ v.2 = -2)) ∧
      (∀ y ∈ N.squares, along (v.1 / 2) (v.2 / 2) y < along (v.1 / 2) (v.2 / 2) z) ∧
      ∀ g ∈ N.zones, along g.s g.t v = 0 ∨
        (0 ≤ along g.s g.t v ∧ g.high ≤ along g.s g.t z) ∨ (along g.s g.t v ≤ 0 ∧ along g.s g.t z < g.low))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

end

end AntSurgery
