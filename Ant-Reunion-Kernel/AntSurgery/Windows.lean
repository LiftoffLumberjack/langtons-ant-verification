module

public import AntSurgery.Nodes
import all AntSurgery.Nodes
import all AntSurgery.Zones
import all AntSurgery.Many
import all AntSurgery.Cross
import all AntSurgery.Fresh
import AntSurgery.Walk
import AntSurgery.Records

/-!
# A change in a clean zone changes no short piece of the walk

Let the two lines of a strip lie in a clean zone, and let the strip be taken out or repeated. Then any 209 steps in a row of
the new walk are a moved copy of 209 steps in a row of the old walk. The reason: at a crossing of one of the lines the
new walk leaves the steps around the crossing `i` of this line in the old walk and goes on with the steps around the crossing
`i` of the other line. These two pieces of the old walk agree for 104 steps in both directions, up to the shift.

Whether a value is clean depends only on such pieces. So clean values stay clean, on both axes and outside of the
strip as well as in its copies (`lem:persist`), and one walk decides the end for any number of clean zones on both axes.

The two halves of the walk are put together with `stitch` and `remove_strip` of the file `CutProof` by the Codex agent.
-/

namespace AntSurgery

open Walk CutProof Sides

/-! ## Two merged lists of steps -/

/-- A list of steps that begins on the side `σ` of a cut, each step where the last one ended. -/
def Way (c : Region) : Bool → List Edge → Prop
  | _, [] => True
  | σ, e :: A => c e.src = σ ∧ Way c (c e.dst.pos) A

theorem way_path (c : Region) (a : World) (n : Nat) : Way c (c a.pos) (path n a) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih (step a)⟩

/-- The two lists agree for `F` steps after two crossings with the same number and for `G` steps before them. -/
def Alike (c : Region) (F G : Nat) (A B : List Edge) : Prop :=
  ∀ A₁ A₂ B₁ B₂ e, A = A₁ ++ e :: A₂ → B = B₁ ++ e :: B₂ → crosses c e = true →
    A₁.filter (crosses c) = B₁.filter (crosses c) →
      (∀ f, f < F → A₂[f]? = B₂[f]?) ∧ ∀ f, f < G → A₁.reverse[f]? = B₁.reverse[f]?

theorem late_only {c : Region} {F : Nat} {e : Edge} {A B : List Edge} (off : crosses c e = false)
    (same : ∀ A₁ A₂ B₁ B₂ e', e :: A = A₁ ++ e' :: A₂ → B = B₁ ++ e' :: B₂ → crosses c e' = true →
      A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < F → A₂[f]? = B₂[f]?) :
    ∀ A₁ A₂ B₁ B₂ e', A = A₁ ++ e' :: A₂ → B = B₁ ++ e' :: B₂ → crosses c e' = true →
      A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < F → A₂[f]? = B₂[f]? := by
  intro A₁ A₂ B₁ B₂ e' ha hb on eq
  refine same (e :: A₁) A₂ B₁ B₂ e' (by rw [ha]; rfl) hb on ?_
  rw [List.filter_cons, case_no (by rw [off]; decide)]
  exact eq

/-- What follows in the merged list is what follows in the list that makes the next step. -/
theorem ahead {c : Region} {F : Nat} {A B Z : List Edge} (j : Interleave c A B Z) : ∀ σ, Way c σ A → Way c σ B →
    (∀ A₁ A₂ B₁ B₂ e, A = A₁ ++ e :: A₂ → B = B₁ ++ e :: B₂ → crosses c e = true →
      A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < F → A₂[f]? = B₂[f]?) →
        ∀ f, f < F + 1 → Z[f]? = (if σ = true then A else B)[f]? := by
  induction j with
  | done => intro σ _ _ _ f _; split <;> rfl
  | @lower e a b z stay _ ih =>
    intro σ wa wb same f hf
    have side : c e.dst.pos = σ := (internal stay).symm.trans wa.1
    have ih := ih σ (side ▸ wa.2) wb (late_only stay same)
    rw [wa.1]
    cases σ with
    | false => exact ih f hf
    | true =>
      cases f with
      | zero => rfl
      | succ f => exact ih f (by omega)
  | @upper e a b z stay _ ih =>
    intro σ wa wb same f hf
    have side : c e.dst.pos = σ := (internal stay).symm.trans wb.1
    have ih := ih σ wa (side ▸ wb.2) fun A₁ A₂ B₁ B₂ e' ha hb on eq f hf =>
      same A₁ A₂ (e :: B₁) B₂ e' ha (by rw [hb]; rfl) on
        (by rw [List.filter_cons, case_no (by rw [stay]; decide)]; exact eq) f hf
    rw [wb.1]
    cases σ with
    | true => exact ih f hf
    | false =>
      cases f with
      | zero => rfl
      | succ f => exact ih f (by omega)
  | @both e a b z cross _ ih =>
    intro σ wa wb same f hf
    have flip : c e.dst.pos = !σ := by
      have one := wa.1
      unfold crosses at cross
      rw [one] at cross
      revert cross
      cases σ <;> cases c e.dst.pos <;> decide
    have ih := ih (!σ) (flip ▸ wa.2) (flip ▸ wb.2) fun A₁ A₂ B₁ B₂ e' ha hb on eq f hf =>
      same (e :: A₁) A₂ (e :: B₁) B₂ e' (by rw [ha]; rfl) (by rw [hb]; rfl) on
        (by rw [List.filter_cons, List.filter_cons, eq]) f hf
    cases f with
    | zero => cases σ <;> rfl
    | succ f =>
      have here := ih f (by omega)
      have now := same [] a [] b e rfl rfl cross rfl f (by omega)
      cases σ with
      | true => exact here.trans now.symm
      | false => exact here.trans now

/-- What comes before in the merged list is what comes before in the list that makes the next step. The lists `P, Q, R` are
the steps made earlier, the last one first. -/
theorem behind {c : Region} {G : Nat} {A B Z : List Edge} (j : Interleave c A B Z) : ∀ σ τ (P Q R : List Edge), Way c σ A →
    Way c σ B →
    (∀ A₁ A₂ B₁ B₂ e, A = A₁ ++ e :: A₂ → B = B₁ ++ e :: B₂ → crosses c e = true →
      A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < G → (A₁.reverse ++ P)[f]? = (B₁.reverse ++ Q)[f]?) →
        (∀ f, f < G + 1 → R[f]? = (if σ = true then P else Q)[f]?) →
          τ = A.foldl (fun _ e => c e.dst.pos) σ →
            ∀ f, f < G + 1 → (Z.reverse ++ R)[f]? = (if τ = true then A.reverse ++ P else B.reverse ++ Q)[f]? := by
  induction j with
  | done => intro σ τ P Q R _ _ _ old e f hf; subst e; exact old f hf
  | @lower e a b z stay _ ih =>
    intro σ τ P Q R wa wb same old et f hf
    have side : c e.dst.pos = σ := (internal stay).symm.trans wa.1
    have wa' : Way c σ a := side ▸ wa.2
    have same' : ∀ A₁ A₂ B₁ B₂ e', a = A₁ ++ e' :: A₂ → b = B₁ ++ e' :: B₂ → crosses c e' = true →
        A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < G → (A₁.reverse ++ e :: P)[f]? = (B₁.reverse ++ Q)[f]? := by
      intro A₁ A₂ B₁ B₂ e' ha hb on eq f hf
      have := same (e :: A₁) A₂ B₁ B₂ e' (by rw [ha]; rfl) hb on
        (by rw [List.filter_cons, case_no (by rw [stay]; decide)]; exact eq) f hf
      rwa [List.reverse_cons, List.append_assoc] at this
    rw [List.foldl_cons, side] at et
    have shape : (e :: a).reverse ++ P = a.reverse ++ e :: P := by rw [List.reverse_cons, List.append_assoc]; rfl
    rw [shape, wa.1]
    cases σ with
    | false => exact ih false τ (e :: P) Q R wa' wb same' old et f hf
    | true =>
      have := ih true τ (e :: P) Q (e :: R) wa' wb same' (fun f hf => by
        cases f with
        | zero => rfl
        | succ f => exact old f (by omega)) et f hf
      show ((e :: z).reverse ++ R)[f]? = _
      rw [List.reverse_cons, List.append_assoc]
      exact this
  | @upper e a b z stay _ ih =>
    intro σ τ P Q R wa wb same old et f hf
    have side : c e.dst.pos = σ := (internal stay).symm.trans wb.1
    have wb' : Way c σ b := side ▸ wb.2
    have same' : ∀ A₁ A₂ B₁ B₂ e', a = A₁ ++ e' :: A₂ → b = B₁ ++ e' :: B₂ → crosses c e' = true →
        A₁.filter (crosses c) = B₁.filter (crosses c) → ∀ f, f < G → (A₁.reverse ++ P)[f]? = (B₁.reverse ++ e :: Q)[f]? := by
      intro A₁ A₂ B₁ B₂ e' ha hb on eq f hf
      have := same A₁ A₂ (e :: B₁) B₂ e' ha (by rw [hb]; rfl) on
        (by rw [List.filter_cons, case_no (by rw [stay]; decide)]; exact eq) f hf
      rwa [List.reverse_cons, List.append_assoc] at this
    have shape : (e :: b).reverse ++ Q = b.reverse ++ e :: Q := by rw [List.reverse_cons, List.append_assoc]; rfl
    rw [shape, wb.1]
    cases σ with
    | true => exact ih true τ P (e :: Q) R wa wb' same' old et f hf
    | false =>
      have := ih false τ P (e :: Q) (e :: R) wa wb' same' (fun f hf => by
        cases f with
        | zero => rfl
        | succ f => exact old f (by omega)) et f hf
      show ((e :: z).reverse ++ R)[f]? = _
      rw [List.reverse_cons, List.append_assoc]
      exact this
  | @both e a b z cross _ ih =>
    intro σ τ P Q R wa wb same old et f hf
    have flip : c e.dst.pos = !σ := by
      have one := wa.1
      unfold crosses at cross
      rw [one] at cross
      revert cross
      cases σ <;> cases c e.dst.pos <;> decide
    have now := same [] a [] b e rfl rfl cross rfl
    have wa' : Way c (!σ) a := flip ▸ wa.2
    have wb' : Way c (!σ) b := flip ▸ wb.2
    rw [List.foldl_cons, flip] at et
    have := ih (!σ) τ (e :: P) (e :: Q) (e :: R) wa' wb'
      (fun A₁ A₂ B₁ B₂ e' ha hb on eq f hf => by
        have := same (e :: A₁) A₂ (e :: B₁) B₂ e' (by rw [ha]; rfl) (by rw [hb]; rfl) on
          (by rw [List.filter_cons, List.filter_cons, eq]) f hf
        rwa [List.reverse_cons, List.append_assoc, List.reverse_cons, List.append_assoc] at this)
      (fun f hf => by
        cases f with
        | zero => cases σ <;> rfl
        | succ f =>
          have here := old f (by omega)
          have now : P[f]? = Q[f]? := now f (by omega)
          cases σ with
          | true => exact here.trans now
          | false => exact here.trans now.symm) et f hf
    rw [List.reverse_cons, List.reverse_cons, List.reverse_cons, List.append_assoc, List.append_assoc, List.append_assoc]
    exact this

/-- The merged list can be cut before each of its steps, and the other two lists with it. -/
theorem split_at {c : Region} {A B Z : List Edge} (j : Interleave c A B Z) : ∀ σ, Way c σ A → Way c σ B → ∀ x, x ≤ Z.length →
    ∃ A₁ A₂ B₁ B₂ τ, A = A₁ ++ A₂ ∧ B = B₁ ++ B₂ ∧ Interleave c A₁ B₁ (Z.take x) ∧ Interleave c A₂ B₂ (Z.drop x) ∧
      Way c σ A₁ ∧ Way c σ B₁ ∧ τ = A₁.foldl (fun _ e => c e.dst.pos) σ ∧ Way c τ A₂ ∧ Way c τ B₂ := by
  have begin : ∀ {A B Z : List Edge} (_ : Interleave c A B Z) σ, Way c σ A → Way c σ B →
      ∃ A₁ A₂ B₁ B₂ τ, A = A₁ ++ A₂ ∧ B = B₁ ++ B₂ ∧ Interleave c A₁ B₁ (Z.take 0) ∧ Interleave c A₂ B₂ (Z.drop 0) ∧
        Way c σ A₁ ∧ Way c σ B₁ ∧ τ = A₁.foldl (fun _ e => c e.dst.pos) σ ∧ Way c τ A₂ ∧ Way c τ B₂ :=
    fun {A B _} j σ wa wb => ⟨[], A, [], B, σ, rfl, rfl, .done, j, trivial, trivial, rfl, wa, wb⟩
  induction j with
  | done =>
    intro σ wa wb x hx
    obtain rfl : x = 0 := Nat.le_zero.mp hx
    exact begin .done σ wa wb
  | @lower e a b z stay tail ih =>
    intro σ wa wb x hx
    have side : c e.dst.pos = σ := (internal stay).symm.trans wa.1
    cases σ with
    | false =>
      have off : ¬c e.src = true := by rw [wa.1]; decide
      rw [case_no off] at hx ⊢
      obtain ⟨A₁, A₂, B₁, B₂, τ, ha, hb, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := ih false (side ▸ wa.2) wb x hx
      have more := Interleave.lower stay j₁
      rw [case_no off] at more
      exact ⟨e :: A₁, A₂, B₁, B₂, τ, by rw [ha]; rfl, hb, more, j₂, ⟨wa.1, side.symm ▸ w₁⟩, w₂,
        by rw [List.foldl_cons, side]; exact et, w₃, w₄⟩
    | true =>
      have on : c e.src = true := wa.1
      cases x with
      | zero => exact begin (.lower stay tail) true wa wb
      | succ x =>
        rw [case_yes on] at hx ⊢
        obtain ⟨A₁, A₂, B₁, B₂, τ, ha, hb, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := ih true (side ▸ wa.2) wb x (Nat.le_of_succ_le_succ hx)
        have more := Interleave.lower stay j₁
        rw [case_yes on] at more
        exact ⟨e :: A₁, A₂, B₁, B₂, τ, by rw [ha]; rfl, hb, more, j₂, ⟨wa.1, side.symm ▸ w₁⟩, w₂,
          by rw [List.foldl_cons, side]; exact et, w₃, w₄⟩
  | @upper e a b z stay tail ih =>
    intro σ wa wb x hx
    have side : c e.dst.pos = σ := (internal stay).symm.trans wb.1
    cases σ with
    | true =>
      have on : c e.src = true := wb.1
      rw [case_yes on] at hx ⊢
      obtain ⟨A₁, A₂, B₁, B₂, τ, ha, hb, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := ih true wa (side ▸ wb.2) x hx
      have more := Interleave.upper stay j₁
      rw [case_yes on] at more
      exact ⟨A₁, A₂, e :: B₁, B₂, τ, ha, by rw [hb]; rfl, more, j₂, w₁, ⟨wb.1, side.symm ▸ w₂⟩, et, w₃, w₄⟩
    | false =>
      have off : ¬c e.src = true := by rw [wb.1]; decide
      cases x with
      | zero => exact begin (.upper stay tail) false wa wb
      | succ x =>
        rw [case_no off] at hx ⊢
        obtain ⟨A₁, A₂, B₁, B₂, τ, ha, hb, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := ih false wa (side ▸ wb.2) x (Nat.le_of_succ_le_succ hx)
        have more := Interleave.upper stay j₁
        rw [case_no off] at more
        exact ⟨A₁, A₂, e :: B₁, B₂, τ, ha, by rw [hb]; rfl, more, j₂, w₁, ⟨wb.1, side.symm ▸ w₂⟩, et, w₃, w₄⟩
  | @both e a b z cross tail ih =>
    intro σ wa wb x hx
    cases x with
    | zero => exact begin (.both cross tail) σ wa wb
    | succ x =>
      obtain ⟨A₁, A₂, B₁, B₂, τ, ha, hb, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := ih _ wa.2 wb.2 x (Nat.le_of_succ_le_succ hx)
      exact ⟨e :: A₁, A₂, e :: B₁, B₂, τ, by rw [ha]; rfl, by rw [hb]; rfl, .both cross j₁, j₂, ⟨wa.1, w₁⟩, ⟨wb.1, w₂⟩,
        et, w₃, w₄⟩

/-- The `F` steps from step `x` of the list `Z` on and the `G` steps before it are those around step `i` of the list `A`,
moved by `J` periods. If the list `A` begins less than `G` steps before step `i`, so does `Z` before step `x`. -/
def Piece (s t : Int) (F G : Nat) (J : Int) (A : List Edge) (i : Nat) (Z : List Edge) (x : Nat) : Prop :=
  (∀ f, f < F → Z[x + f]? = (A[i + f]?).map (arrow (jump s t J))) ∧
    ∀ f, f < G → (f < x ↔ f < i) ∧ (f < x → Z[x - 1 - f]? = (A[i - 1 - f]?).map (arrow (jump s t J)))

theorem arrow_none (s t : Int) : arrow (jump s t 0) = id := by
  funext e
  unfold arrow
  rw [still, still]
  rfl

theorem Piece.trans {s t : Int} {F G : Nat} {I J : Int} {A Y Z : List Edge} {i y x : Nat} (one : Piece s t F G I A i Y y)
    (two : Piece s t F G J Y y Z x) : Piece s t F G (J + I) A i Z x := by
  have both : ∀ o : Option Edge, (o.map (arrow (jump s t I))).map (arrow (jump s t J)) = o.map (arrow (jump s t (J + I))) := by
    intro o
    cases o with
    | none => rfl
    | some e => exact congrArg some (arrow_jump s t J I e)
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [two.1 f hf, one.1 f hf, both]
  · obtain ⟨p, q⟩ := two.2 f hf
    obtain ⟨p', q'⟩ := one.2 f hf
    exact ⟨p.trans p', fun h => by rw [q h, q' (p.mp h), both]⟩

/-- The steps before a place, the last one first. -/
theorem get_before (A₁ A₂ : List Edge) (f : Nat) :
    A₁.reverse[f]? = if f < A₁.length then (A₁ ++ A₂)[A₁.length - 1 - f]? else none := by
  by_cases h : f < A₁.length
  · rw [case_yes h, List.getElem?_reverse h, List.getElem?_append_left (by omega)]
  · rw [case_no h]
    exact List.getElem?_eq_none (by rw [List.length_reverse]; omega)

/-- **Two walks glued together at a line.** If the steps around crossings with the same number agree, the steps around each
step of the glued walk are those around a step of one of the two walks. -/
theorem glue {c : Region} {A B Z : List Edge} (s t : Int) (j : Interleave c A B Z) {σ : Bool} (wa : Way c σ A)
    (wb : Way c σ B) {F G : Nat} (alike : Alike c F G A B) {x : Nat} (hx : x < Z.length) :
    ∃ A₁ A₂ B₁ B₂, A = A₁ ++ A₂ ∧ B = B₁ ++ B₂ ∧ Interleave c A₁ B₁ (Z.take x) ∧
      (((∀ e, Z[x]? = some e → c e.src = true) ∧ Piece s t (F + 1) (G + 1) 0 A A₁.length Z x) ∨
        ((∀ e, Z[x]? = some e → c e.src = false) ∧ Piece s t (F + 1) (G + 1) 0 B B₁.length Z x)) := by
  obtain ⟨A₁, A₂, B₁, B₂, τ, rfl, rfl, j₁, j₂, w₁, w₂, et, w₃, w₄⟩ := split_at j σ wa wb x (Nat.le_of_lt hx)
  refine ⟨A₁, A₂, B₁, B₂, rfl, rfl, j₁, ?_⟩
  have words : A₁.filter (crosses c) = B₁.filter (crosses c) :=
    (j₁.front _ fun e ⟨p, q⟩ => by simp [crosses, p, q]).symm.trans (j₁.rear _ fun e ⟨p, q⟩ => by simp [crosses, p, q])
  have front := ahead j₂ τ w₃ w₄ (F := F) fun a₁ a₂ b₁ b₂ e ha hb on eq =>
    (alike (A₁ ++ a₁) a₂ (B₁ ++ b₁) b₂ e (by rw [ha, List.append_assoc]) (by rw [hb, List.append_assoc]) on
      (by rw [List.filter_append, List.filter_append, words, eq])).1
  have back := behind j₁ σ τ [] [] [] w₁ w₂ (G := G) (fun a₁ a₂ b₁ b₂ e ha hb on eq f hf => by
    rw [List.append_nil, List.append_nil]
    exact (alike a₁ (a₂ ++ A₂) b₁ (b₂ ++ B₂) e (by rw [ha, List.append_assoc]; rfl) (by rw [hb, List.append_assoc]; rfl) on eq).2 f hf)
    (fun f _ => by split <;> rfl) et
  -- The side of the step.
  have side : ∀ e, Z[x]? = some e → c e.src = τ := by
    intro e he
    have := front 0 (by omega)
    rw [List.getElem?_drop, Nat.add_zero, he] at this
    cases τ with
    | true =>
      cases A₂ with
      | nil => cases this
      | cons d A₂ => cases this; exact w₃.1
    | false =>
      cases B₂ with
      | nil => cases this
      | cons d B₂ => cases this; exact w₄.1
  have size : (Z.take x).length = x := List.length_take_of_le (Nat.le_of_lt hx)
  have finish : ∀ C₁ C₂ : List Edge, (∀ f, f < F + 1 → (Z.drop x)[f]? = C₂[f]?) →
      (∀ f, f < G + 1 → (Z.take x).reverse[f]? = C₁.reverse[f]?) → Piece s t (F + 1) (G + 1) 0 (C₁ ++ C₂) C₁.length Z x := by
    intro C₁ C₂ one two
    unfold Piece
    rw [arrow_none]
    simp only [Option.map_id, id]
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rw [← List.getElem?_drop, one f hf, List.getElem?_append_right (by omega)]
      congr 1
      omega
    · have eq := two f hf
      rw [get_before _ (Z.drop x), get_before _ C₂, List.take_append_drop, size] at eq
      have some₁ : ∀ h : f < x, ∃ e, Z[x - 1 - f]? = some e := fun h => ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have some₂ : ∀ h : f < C₁.length, ∃ e, (C₁ ++ C₂)[C₁.length - 1 - f]? = some e :=
        fun h => ⟨_, List.getElem?_eq_getElem (by rw [List.length_append]; omega)⟩
      by_cases h : f < x
      · by_cases h' : f < C₁.length
        · rw [case_yes h, case_yes h'] at eq
          exact ⟨⟨fun _ => h', fun _ => h⟩, fun _ => eq⟩
        · rw [case_yes h, case_no h'] at eq
          obtain ⟨e, he⟩ := some₁ h
          rw [he] at eq
          cases eq
      · by_cases h' : f < C₁.length
        · rw [case_no h, case_yes h'] at eq
          obtain ⟨e, he⟩ := some₂ h'
          rw [he] at eq
          cases eq
        · exact ⟨⟨fun g => absurd g h, fun g => absurd g h'⟩, fun g => absurd g h⟩
  cases τ with
  | true => exact Or.inl ⟨side, finish A₁ A₂ front fun f hf => by have := back f hf; simpa using this⟩
  | false => exact Or.inr ⟨side, finish B₁ B₂ front fun f hf => by have := back f hf; simpa using this⟩

/-! ## Crossings with the same number in a clean zone -/

theorem get_path (a : World) (n f : Nat) : (path n a)[f]? = if f < n then some (nextEdge (run f a)) else none := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | zero => rfl
    | succ f =>
      show (path n (step a))[f]? = _
      rw [ih]
      by_cases h : f < n
      · rw [case_yes h, case_yes (by omega)]
        rfl
      · rw [case_no h, case_no (by omega)]

theorem take_path (a : World) {n i : Nat} (h : i ≤ n) : (path n a).take i = path i a := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [path_add, List.take_append_of_le_length (by rw [length_path]; exact Nat.le_refl i),
    List.take_of_length_le (by rw [length_path]; exact Nat.le_refl i)]

theorem crosses_step (a : World) (s t w : Int) (n : Nat) :
    crosses (side s t w) (nextEdge (run n a)) = true ↔ CrossesAlong a s t w n := by
  rw [← over_step]
  unfold over
  rw [run_succ]
  exact Iff.rfl

theorem word_size (a : World) (s t w : Int) (n : Nat) :
    (word (side s t w) n a).length = (crossingsAlong a s t w n).length := by
  rw [list_word, List.length_map]

/-- The walk makes the steps around step `i` again around step `j`, moved by `J` periods. -/
def Again (a : World) (s t : Int) (F G : Nat) (J : Int) (i j : Nat) : Prop :=
  (∀ f, f < F → nextEdge (run (j + f) a) = arrow (jump s t J) (nextEdge (run (i + f) a))) ∧
    ∀ f, f < G → (f < j ↔ f < i) ∧
      (f < j → nextEdge (run (j - 1 - f) a) = arrow (jump s t J) (nextEdge (run (i - 1 - f) a)))

theorem Again.trans {a : World} {s t : Int} {F G : Nat} {I J : Int} {i j l : Nat} (one : Again a s t F G I i j)
    (two : Again a s t F G J j l) : Again a s t F G (J + I) i l := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [two.1 f hf, one.1 f hf, arrow_jump]
  · obtain ⟨p, q⟩ := two.2 f hf
    obtain ⟨p', q'⟩ := one.2 f hf
    exact ⟨p.trans p', fun h => by rw [q h, q' (p.mp h), arrow_jump]⟩

theorem Again.piece {a : World} {s t : Int} {F G : Nat} {J : Int} {i j : Nat} (again : Again a s t F G J i j) {n : Nat}
    (hi : i + F ≤ n) (hj : j + F ≤ n) (some : 0 < F) : Piece s t F G J (path n a) i (path n a) j := by
  refine ⟨fun f hf => ?_, fun f hf => ⟨(again.2 f hf).1, fun h => ?_⟩⟩
  · rw [get_path, get_path, case_yes (by omega), case_yes (by omega), again.1 f hf]
    rfl
  · rw [get_path, get_path, case_yes (by omega), case_yes (by omega), (again.2 f hf).2 h]
    rfl

theorem Inner.edge {a : World} {s t σ : Int} {n : Nat} (inner : Inner a s t σ n) {i : Nat} (lo : n ≤ i + 104) (hi : i ≤ n) :
    nextEdge (run (i + 104) a) = arrow (jump s t σ) (nextEdge (run i a)) := by
  have one := inner.same i lo (by omega)
  have two := inner.same (i + 1) (by omega) (by omega)
  have three := inner.head i lo hi
  rw [Nat.add_right_comm] at two
  have shape : ∀ n, nextEdge (run n a) = ⟨(run n a).pos, ⟨(run (n + 1) a).pos, (run (n + 1) a).dir⟩⟩ := by
    intro n
    rw [run_succ]
    rfl
  rw [shape, shape, one, two, three, plus_turn _ (2 * s * σ, _), plus_turn _ (2 * s * σ, _)]
  rfl

/-- The steps around two crossings that belong to each other. -/
theorem Linked.again {a : World} {s t v : Int} {i j : Nat} (link : Linked a s t v i j) : Again a s t 105 103 1 i j := by
  obtain ⟨_, _, _, ⟨⟨n, hn, p⟩, ⟨m, hm, q⟩, rfl⟩ | ⟨⟨n, hn, p⟩, ⟨m, hm, q⟩, rfl⟩⟩ := link
  · have := p.late
    have := q.late
    refine ⟨fun f hf => ?_, fun f hf => ⟨by omega, fun h => ?_⟩⟩
    · rw [Nat.add_right_comm]
      by_cases zero : f = 0
      · subst zero
        exact p.edge (by omega) (by omega)
      · exact q.edge (by omega) (by omega)
    · rw [show i + 104 - 1 - f = i - 1 - f + 104 by omega]
      exact p.edge (by omega) (by omega)
  · have := p.late
    have := q.late
    have back : ∀ e, arrow (jump s t 1) (arrow (jump s t (-1)) e) = e := by
      intro e
      rw [arrow_jump, show (1 : Int) + -1 = 0 by omega, arrow_none]
      rfl
    refine ⟨fun f hf => ?_, fun f hf => ⟨by omega, fun h => ?_⟩⟩
    · rw [Nat.add_right_comm]
      by_cases zero : f = 0
      · subst zero
        exact ((congrArg (arrow (jump s t 1)) (q.edge (by omega) (by omega))).trans (back _)).symm
      · rw [p.edge (by omega) (by omega), back]
    · rw [show j + 104 - 1 - f = j - 1 - f + 104 by omega, q.edge (by omega) (by omega), back]

/-- The steps around the crossing of `w` with some number and those around the crossing of `w + 4k` with the same number. -/
theorem same_number {a : World} {s t : Int} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) {lo hi : Int}
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong a s t c) (wide : lo + 4 ≤ hi) {w : Int} (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) {i j : Nat} (cross : CrossesAlong a s t w i) (cross' : CrossesAlong a s t (w + 4 * k) j)
    (number : (crossingsAlong a s t w i).length = (crossingsAlong a s t (w + 4 * k) j).length) :
    Again a s t 105 103 k i j := by
  have pair : ∃ p, CrossesAlong a s t (w + 4 * k) p ∧ crossingsAlong a s t w i = crossingsAlong a s t (w + 4 * k) p ∧
      Again a s t 105 103 k i p := by
    clear cross' number
    induction k with
    | zero =>
      rw [show w + 4 * ((0 : Nat) : Int) = w by omega]
      refine ⟨i, cross, rfl, fun f _ => ?_, fun f _ => ⟨Iff.rfl, fun _ => ?_⟩⟩ <;>
        rw [show ((0 : Nat) : Int) = 0 from rfl, arrow_none] <;> rfl
    | succ k ih =>
      obtain ⟨p, cross, lists, again⟩ := ih (by omega)
      obtain ⟨q, link⟩ := forward hs ht zone (w := w + 4 * k) (by omega) (by omega) wide cross
      have next : w + 4 * ((k + 1 : Nat) : Int) = w + 4 * k + 4 := by omega
      rw [next]
      refine ⟨q, link.2.1, lists.trans (same_until hs ht zone (by omega) (by omega) wide fun x y other =>
        in_order hs other link), ?_⟩
      have := again.trans link.again
      rwa [show (1 : Int) + k = ((k + 1 : Nat) : Int) by omega] at this
  obtain ⟨p, cross'', lists, again⟩ := pair
  rw [lists] at number
  have less : ∀ {p q : Nat}, CrossesAlong a s t (w + 4 * k) p →
      (crossingsAlong a s t (w + 4 * k) p).length = (crossingsAlong a s t (w + 4 * k) q).length → ¬p < q := by
    intro p q on eq h
    have := list_length_mono a s t (w + 4 * k) (show p + 1 ≤ q from h)
    rw [list_succ, case_yes on, List.length_append, List.length_singleton] at this
    omega
  have : p = j := by
    have := less cross'' number
    have := less cross' number.symm
    omega
  exact this ▸ again

/-! ## The walks with copies -/

/-- Step `x` of the new walk `b` is the copy, moved by `J`, of step `i` of the old walk `a`, and on its side of the strip the two
walks have made the same steps before. If the strip is not taken out, this is also so for a side together with the copy of the
strip next to it. The last three parts give the number of crossings of the line at which the two sides are glued, for no copy
and for two copies. -/
structure Rank (s t w : Int) (k m : Nat) (a b : World) (i x : Nat) (J : Int) : Prop where
  low : along s t (run i a).pos < w →
    ((path x b).filter fun e => decide (along s t e.src < w)) = (path i a).filter fun e => decide (along s t e.src < w)
  high : w + 4 * k ≤ along s t (run i a).pos → ((path x b).filter fun e => decide (w + 4 * ((m : Int) * k) ≤ along s t e.src)) =
    ((path i a).filter fun e => decide (w + 4 * k ≤ along s t e.src)).map (arrow (jump s t (((m : Int) - 1) * k)))
  first : 0 < m → along s t (run i a).pos < w + 4 * k → J = 0 →
    ((path x b).filter fun e => decide (along s t e.src < w + 4 * k)) =
      (path i a).filter fun e => decide (along s t e.src < w + 4 * k)
  last : 0 < m → w ≤ along s t (run i a).pos → J = ((m : Int) - 1) * k →
    ((path x b).filter fun e => decide (w + 4 * (((m : Int) - 1) * k) ≤ along s t e.src)) =
      ((path i a).filter fun e => decide (w ≤ along s t e.src)).map (arrow (jump s t (((m : Int) - 1) * k)))
  none : m = 0 → (word (side s t w) x b).length =
    (word (side s t (if along s t (run i a).pos < w then w else w + 4 * k)) i a).length
  one : m = 1 → (word (side s t w) x b).length = (word (side s t w) i a).length
  two : m = 2 → (word (side s t (w + 4 * k)) x b).length = (word (side s t (if J = 0 then w + 4 * k else w)) i a).length

/-- Each of the first `u` steps of the new walk `b` is a copy of a step of the old walk `a`, together with the steps
around it. A crossing of the first line has the same number in both walks. The last two parts say how long the new walk is. -/
structure Kept (s t w : Int) (k m : Nat) (a b : World) (n u : Nat) : Prop where
  copy : ∀ x, x < u → ∃ i J, i < n ∧ Move s t w k m (run i a).pos J ∧ Piece s t 105 104 J (path n a) i (path u b) x ∧
    (0 < m → crosses (side s t w) (nextEdge (run x b)) = true → J = 0 ∧ word (side s t w) x b = word (side s t w) i a) ∧
      Rank s t w k m a b i x J
  below : ((path n a).filter fun e => decide (along s t e.src < w)).length ≤ u
  above : ((path n a).filter fun e => decide (w + 4 * k ≤ along s t e.src)).length ≤
    ((path u b).filter fun e => decide (w ≤ along s t e.src)).length

section copies

variable {a : World} {s t w : Int} {k n : Nat} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hk : 0 < k)
  (before : side s t w a.pos = true) (fixed : Fixed (side s t w) (jump s t k) a n)
  (late : ∀ i, CrossesAlong a s t w i ∨ CrossesAlong a s t (w + 4 * k) i → i + 105 ≤ n)
  (pairs : ∀ i j, CrossesAlong a s t w i → CrossesAlong a s t (w + 4 * k) j →
    (crossingsAlong a s t w i).length = (crossingsAlong a s t (w + 4 * k) j).length → Again a s t 105 103 k i j)

theorem get_after (A₁ : List Edge) (e : Edge) (A₂ : List Edge) (f : Nat) :
    A₂[f]? = (A₁ ++ e :: A₂)[A₁.length + (f + 1)]? := by
  rw [List.getElem?_append_right (by omega), show A₁.length + (f + 1) - A₁.length = f + 1 by omega]
  rfl

theorem get_here (A₁ : List Edge) (e : Edge) (A₂ : List Edge) : (A₁ ++ e :: A₂)[A₁.length]? = some e := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The condition of `glue`: the pieces around both crossings are copies of one piece. -/
theorem alike_of {s t : Int} {c : Region} {A B : List Edge} (each : ∀ A₁ A₂ B₁ B₂ e, A = A₁ ++ e :: A₂ → B = B₁ ++ e :: B₂ →
    crosses c e = true → A₁.filter (crosses c) = B₁.filter (crosses c) →
      ∃ C l J, Piece s t 105 103 J C l A A₁.length ∧ Piece s t 105 103 J C l B B₁.length) :
    Alike c 104 103 A B := by
  intro A₁ A₂ B₁ B₂ e ha hb on eq
  obtain ⟨C, l, J, ⟨front, back⟩, ⟨front', back'⟩⟩ := each A₁ A₂ B₁ B₂ e ha hb on eq
  subst ha hb
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [get_after A₁ e A₂, get_after B₁ e B₂]
    exact (front (f + 1) (by omega)).trans (front' (f + 1) (by omega)).symm
  · rw [get_before A₁ (e :: A₂), get_before B₁ (e :: B₂)]
    obtain ⟨p, q⟩ := back f hf
    obtain ⟨p', q'⟩ := back' f hf
    by_cases h : f < A₁.length
    · have h' := p'.mpr (p.mp h)
      rw [case_yes h, case_yes h', q h, q' h']
    · rw [case_no h, case_no fun g => h (p.mpr (p'.mp g))]

theorem Piece.refl (s t : Int) (F G : Nat) (A : List Edge) (i : Nat) : Piece s t F G 0 A i A i := by
  unfold Piece
  rw [arrow_none]
  refine ⟨fun f _ => ?_, fun f _ => ⟨Iff.rfl, fun _ => ?_⟩⟩ <;> rw [Option.map_id] <;> rfl

theorem Piece.moved (s t : Int) (F G : Nat) (J : Int) (A : List Edge) (i : Nat) :
    Piece s t F G J A i (A.map (arrow (jump s t J))) i :=
  ⟨fun _ _ => List.getElem?_map, fun _ _ => ⟨Iff.rfl, fun _ => List.getElem?_map⟩⟩

theorem Piece.less {s t : Int} {F G G' : Nat} {J : Int} {A Z : List Edge} {i x : Nat} (piece : Piece s t F G J A i Z x)
    (h : G' ≤ G) : Piece s t F G' J A i Z x := ⟨piece.1, fun f hf => piece.2 f (by omega)⟩

/-- The step itself. -/
theorem Piece.step {s t : Int} {F G : Nat} {J : Int} {a b : World} {n u i x : Nat}
    (piece : Piece s t (F + 1) G J (path n a) i (path u b) x) (hx : x < u) :
    i < n ∧ nextEdge (run x b) = arrow (jump s t J) (nextEdge (run i a)) := by
  have here := piece.1 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero, get_path, get_path, case_yes hx] at here
  by_cases h : i < n
  · rw [case_yes h] at here
    exact ⟨h, Option.some.inj here⟩
  · rw [case_no h] at here
    cases here

theorem front_path {a : World} {n : Nat} {A₁ A₂ : List Edge} (h : path n a = A₁ ++ A₂) : A₁ = path A₁.length a := by
  have size := congrArg List.length h
  rw [length_path, List.length_append] at size
  have := congrArg (List.take A₁.length) h
  rw [take_path a (by omega), List.take_left] at this
  exact this.symm

/-- A step of a walk in a list that is cut there. -/
theorem cut_path {a : World} {n : Nat} {A₁ A₂ : List Edge} {e : Edge} (h : path n a = A₁ ++ e :: A₂) :
    A₁.length < n ∧ e = nextEdge (run A₁.length a) ∧ A₁ = path A₁.length a := by
  have size := congrArg List.length h
  rw [length_path, List.length_append, List.length_cons] at size
  have here := get_here A₁ e A₂
  rw [← h, get_path, case_yes (by omega)] at here
  exact ⟨by omega, (Option.some.inj here).symm, front_path h⟩

include hs ht in
theorem crosses_moved (J v : Int) (e : Edge) :
    crosses (side s t v) (arrow (jump s t J) e) = crosses (side s t (v - 4 * J)) e := by
  have one : ∀ z, side s t v (plus (jump s t J) z) = side s t (v - 4 * J) z := by
    intro z
    unfold side
    rw [along_moved hs ht]
    exact decide_eq_decide.mpr (by omega)
  unfold crosses arrow
  rw [one, one]

include hs ht in
theorem filter_moved (J v : Int) (L : List Edge) :
    ((L.map (arrow (jump s t J))).filter (crosses (side s t v))).length = (L.filter (crosses (side s t (v - 4 * J)))).length := by
  rw [List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun e _ => crosses_moved hs ht J v e

theorem more_steps {p q : Edge → Bool} (h : ∀ e, p e = true → q e = true) (L : List Edge) :
    (L.filter p).length ≤ (L.filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun e _ => h e

include hs ht hk before fixed late pairs

omit hk in
theorem kept_none : ∃ u, Kept s t w k 0 a (Pull (side s t w) (jump s t k) a) n u := by
  obtain ⟨u, record, _, _⟩ := remove_strip (m := n) (n := n) before (side_nest hs ht w k) fixed
  have back : opp (jump s t k) = jump s t (-k) := opp_jump s t k
  have edges := record.edges
  rw [path_moved, back] at edges
  have wa := way_path (side s t w) a n
  have wb : Way (side s t w) (side s t w a.pos) ((path n a).map (arrow (jump s t (-k)))) := by
    have := way_path (side s t w) (moved (jump s t (-k)) a) n
    rw [path_moved, ← back] at this
    rw [← back]
    have same : side s t w (moved (opp (jump s t k)) a).pos = side s t w a.pos :=
      (side_nest hs ht w k _ before).trans before.symm
    rwa [same] at this
  have alike : Alike (side s t w) 104 103 (path n a) ((path n a).map (arrow (jump s t (-k)))) := by
    refine alike_of (s := s) (t := t) fun A₁ A₂ B₁ B₂ e ha hb on eq => ?_
    obtain ⟨hi, he, ea⟩ := cut_path ha
    rw [← path_moved] at hb
    obtain ⟨hj, he', eb⟩ := cut_path hb
    rw [← path_moved]
    generalize A₁.length = i at *
    generalize B₁.length = j at *
    have cross : CrossesAlong a s t w i := (crosses_step a s t w i).mp (he ▸ on)
    have cross' : CrossesAlong a s t (w + 4 * k) j := by
      rw [he', shifted_run, shifted_step, crosses_moved hs ht, show w - 4 * (-(k : Int)) = w + 4 * k by omega] at on
      exact (crosses_step a s t _ j).mp on
    have number := congrArg List.length eq
    rw [ea, eb, path_moved, filter_moved hs ht, show w - 4 * (-(k : Int)) = w + 4 * k by omega] at number
    have number : (word (side s t w) i a).length = (word (side s t (w + 4 * k)) j a).length := number
    rw [word_size, word_size] at number
    have piece := (pairs i j cross cross' number).piece (n := n) (late i (Or.inl cross)) (late j (Or.inr cross')) (by omega)
    have next := piece.trans (Piece.moved s t 105 103 (-k) (path n a) j)
    rw [show -(k : Int) + k = 0 by omega, ← path_moved] at next
    exact ⟨_, _, 0, Piece.refl s t 105 103 _ _, next⟩
  have shape : Pull (side s t w) (jump s t k) a = paste (side s t w) a (moved (jump s t (-k)) a) := by rw [← back]; rfl
  rw [shape]
  have over_ : ∀ e : Edge, decide (w ≤ along s t (arrow (jump s t (-k)) e).src) = decide (w + 4 * k ≤ along s t e.src) := by
    intro e
    show decide (w ≤ along s t (plus _ e.src)) = _
    rw [along_moved hs ht]
    exact decide_eq_decide.mpr (by omega)
  refine ⟨u, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨A₁, A₂, B₁, B₂, ha, hb, front, kind⟩ := glue s t edges wa wb alike (x := x) (by rw [length_path]; exact hx)
    rw [take_path _ (Nat.le_of_lt hx)] at front
    rcases kind with ⟨at_, piece⟩ | ⟨at_, piece⟩
    · obtain ⟨hi, here⟩ := piece.step hx
      have at_ := at_ _ (by rw [get_path, case_yes hx])
      rw [here, arrow_none] at at_
      have at_ : along s t (run A₁.length a).pos < w := of_decide_eq_true at_
      refine ⟨_, 0, hi, Or.inl ⟨at_, rfl⟩, piece, fun h => absurd h (Nat.lt_irrefl 0), fun _ => ?_, fun h => ?_,
        fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), fun _ => ?_, fun h => by omega,
        fun h => by omega⟩
      · rw [front.front (fun e => decide (along s t e.src < w)) fun e out => out.1, ← front_path ha]
      · omega
      · rw [case_yes at_]
        have := front.front (crosses (side s t w)) fun e ⟨p, q⟩ => by simp [crosses, p, q]
        rw [front_path ha] at this
        exact congrArg List.length this
    · have piece := (Piece.moved s t 105 104 (-k) (path n a) B₁.length).trans piece
      rw [Int.zero_add] at piece
      obtain ⟨hi, here⟩ := piece.step hx
      have at_ := at_ _ (by rw [get_path, case_yes hx])
      rw [here] at at_
      have at_ : ¬along s t (plus (jump s t (-k)) (run B₁.length a).pos) < w := of_decide_eq_false at_
      rw [along_moved hs ht] at at_
      refine ⟨_, -k, hi, Or.inr (Or.inr ⟨by omega, by omega⟩), piece, fun h => absurd h (Nat.lt_irrefl 0), fun h => ?_,
        fun _ => ?_, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0), fun _ => ?_,
        fun h => by omega, fun h => by omega⟩
      · omega
      · have number : ((0 : Nat) : Int) * k = 0 := by rw [Int.ofNat_zero, Int.zero_mul]
        have number' : (((0 : Nat) : Int) - 1) * k = -k := by rw [Int.sub_mul, number]; omega
        rw [number, number', Int.mul_zero, Int.add_zero, front.rear _ fun e ins => decide_eq_false (by
          have : along s t e.src < w := of_decide_eq_true ins.1
          omega)]
        have cut : B₁ = (path B₁.length a).map (arrow (jump s t (-k))) := by
          rw [← path_moved] at hb
          have := front_path hb
          rwa [path_moved] at this
        generalize B₁.length = l at cut
        rw [cut, List.filter_map]
        exact congrArg (List.map _) (List.filter_congr fun e _ => over_ e)
      · have cut : B₁ = (path B₁.length a).map (arrow (jump s t (-k))) := by
          rw [← path_moved] at hb
          have := front_path hb
          rwa [path_moved] at this
        have := front.rear (crosses (side s t w)) fun e ⟨p, q⟩ => by simp [crosses, p, q]
        rw [case_no (by omega)]
        refine (congrArg List.length this).trans ?_
        generalize B₁.length = l at cut
        rw [cut, filter_moved hs ht, show w - 4 * (-(k : Int)) = w + 4 * k by omega]
        rfl
  · rw [← edges.front (fun e => decide (along s t e.src < w)) fun e out => out.1]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_path u _))
  · rw [edges.rear (fun e => decide (w ≤ along s t e.src)) fun e ins => decide_eq_false (by
      have : along s t e.src < w := of_decide_eq_true ins.1
      omega), List.filter_map, List.length_map]
    refine Nat.le_of_eq (congrArg List.length (List.filter_congr fun e _ => (over_ e).symm))

theorem kept_more (j : Nat) : side s t w (Expand (side s t w) (jump s t k) a j).pos = true ∧ ∃ u,
    word (side s t w) u (Expand (side s t w) (jump s t k) a j) = word (side s t w) n a ∧
      Kept s t w k (j + 1) a (Expand (side s t w) (jump s t k) a j) n u := by
  have nest := side_nest hs ht w k
  have wide := far_side hs ht w k
  induction j with
  | zero =>
    refine ⟨before, n, rfl, fun x hx => ⟨x, 0, hx, ?_, Piece.refl s t 105 104 _ x, fun _ _ => ⟨rfl, rfl⟩, ?_⟩, ?_, ?_⟩
    · unfold Move InStrip
      by_cases h : along s t (run x a).pos < w
      · exact Or.inl ⟨h, rfl⟩
      · by_cases g : along s t (run x a).pos < w + 4 * k
        · exact Or.inr (Or.inl ⟨⟨by omega, g⟩, 0, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · have one : (((0 + 1 : Nat) : Int) * k) = k := by rw [show ((0 + 1 : Nat) : Int) = 1 from rfl, Int.one_mul]
      have none : ((((0 + 1 : Nat) : Int) - 1) * k) = 0 := by rw [show ((0 + 1 : Nat) : Int) - 1 = 0 from rfl, Int.zero_mul]
      refine ⟨fun _ => rfl, fun _ => ?_, fun _ _ _ => rfl, fun _ _ _ => ?_, fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · rw [one, none, arrow_none, List.map_id]
        rfl
      · rw [none, arrow_none, List.map_id, Int.mul_zero, Int.add_zero]
        rfl
    · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_path n a))
    · exact more_steps (fun e h => decide_eq_true (by have := of_decide_eq_true h; omega)) _
  | succ j ih =>
    obtain ⟨left, m, first, known⟩ := ih
    have shape : Expand (side s t w) (jump s t k) a (j + 1) = paste (farCut (side s t w) (jump s t k)) a
        (moved (jump s t k) (Expand (side s t w) (jump s t k) a j)) := rfl
    rw [shape]
    generalize Expand (side s t w) (jump s t k) a j = E at *
    have together : farCut (side s t w) (jump s t k) a.pos = farCut (side s t w) (jump s t k) (moved (jump s t k) E).pos := by
      show _ = farCut _ _ (plus (jump s t k) E.pos)
      rw [far_pos, nest _ before, left]
    have words : word (farCut (side s t w) (jump s t k)) n a =
        word (farCut (side s t w) (jump s t k)) m (moved (jump s t k) E) := by rw [pushed, first, fixed]
    obtain ⟨u, record⟩ := stitch together words
    have old : word (side s t w) u (paste (farCut (side s t w) (jump s t k)) a (moved (jump s t k) E)) = word (side s t w) n a := by
      refine record.lower fun z hz => ?_
      cases e : side s t w z with
      | false => rfl
      | true => rw [nest z e] at hz; exact absurd hz.symm Bool.false_ne_true
    have left' : side s t w (paste (farCut (side s t w) (jump s t k)) a (moved (jump s t k) E)).pos = true := by
      unfold paste joinState
      rw [nest _ before]
      exact before
    refine ⟨left', u, old, ?_⟩
    clear left' old shape nest
    have edges := record.edges
    have wa := way_path (farCut (side s t w) (jump s t k)) a n
    have wb := way_path (farCut (side s t w) (jump s t k)) (moved (jump s t k) E) m
    rw [← together] at wb
    rw [path_moved] at edges wb
    rw [wide] at edges wa wb ⊢
    have alike : Alike (side s t (w + 4 * k)) 104 103 (path n a) ((path m E).map (arrow (jump s t k))) := by
      refine alike_of (s := s) (t := t) fun A₁ A₂ B₁ B₂ e ha hb on eq => ?_
      obtain ⟨hi, he, ea⟩ := cut_path ha
      rw [← path_moved] at hb
      obtain ⟨hj, he', eb⟩ := cut_path hb
      rw [← path_moved]
      generalize A₁.length = i at *
      generalize B₁.length = l at *
      have cross : CrossesAlong a s t (w + 4 * k) i := (crosses_step a s t _ i).mp (he ▸ on)
      have cross' : crosses (side s t w) (nextEdge (run l E)) = true := by
        rw [he', shifted_run, shifted_step, crosses_moved hs ht, show w + 4 * (k : Int) - 4 * k = w by omega] at on
        exact on
      obtain ⟨i', J, hi', _, piece, count, _⟩ := known.copy l hj
      obtain ⟨zero, equal⟩ := count (Nat.succ_pos j) cross'
      subst zero
      obtain ⟨_, here⟩ := piece.step hj
      rw [here, arrow_none] at cross'
      have cross' : CrossesAlong a s t w i' := (crosses_step a s t w i').mp cross'
      have number := congrArg List.length eq
      rw [ea, eb, path_moved, filter_moved hs ht, show w + 4 * (k : Int) - 4 * k = w by omega] at number
      have number : (word (side s t (w + 4 * k)) i a).length = (word (side s t w) l E).length := number
      rw [equal, word_size, word_size] at number
      have again := (pairs i' i cross' cross number.symm).piece (n := n) (late i' (Or.inl cross')) (late i (Or.inr cross)) (by omega)
      have next := (piece.less (show 103 ≤ 104 by omega)).trans (Piece.moved s t 105 103 k (path m E) l)
      rw [Int.add_zero, ← path_moved] at next
      exact ⟨_, _, k, again, next⟩
    have near : ∀ e : Edge, side s t (w + 4 * k) e.src = false ∧ side s t (w + 4 * k) e.dst.pos = false →
        crosses (side s t w) e = false := by
      intro e ⟨p, q⟩
      have p := of_decide_eq_false p
      have q := of_decide_eq_false q
      unfold crosses side
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨A₁, A₂, B₁, B₂, ha, hb, front, kind⟩ := glue s t edges wa wb alike (x := x) (by rw [length_path]; exact hx)
      rw [take_path _ (Nat.le_of_lt hx)] at front
      rcases kind with ⟨at_, piece⟩ | ⟨at_, piece⟩
      · obtain ⟨hi, here⟩ := piece.step hx
        have at_ := at_ _ (by rw [get_path, case_yes hx])
        rw [here, arrow_none] at at_
        have at_ : along s t (run A₁.length a).pos < w + 4 * k := of_decide_eq_true at_
        refine ⟨_, 0, hi, ?_, piece, fun _ _ => ⟨rfl, ?_⟩, fun _ => ?_, fun h => by omega, fun _ _ _ => ?_, fun _ _ h => ?_,
          fun h => by omega, fun h => by omega, fun _ => ?_⟩
        · unfold Move InStrip
          by_cases h : along s t (run A₁.length a).pos < w
          · exact Or.inl ⟨h, rfl⟩
          · exact Or.inr (Or.inl ⟨⟨by omega, at_⟩, 0, by omega, by omega⟩)
        · have := front.front _ near
          rw [front_path ha] at this
          exact this
        · rw [front.front _ fun e out => decide_eq_false (by have := of_decide_eq_false out.1; omega), ← front_path ha]
        · rw [front.front (fun e => decide (along s t e.src < w + 4 * k)) fun e out => out.1, ← front_path ha]
        · have : (0 : Int) < (((j + 1 + 1 : Nat) : Int) - 1) * k := Int.mul_pos (by omega) (by omega)
          omega
        · have := front.front (crosses (side s t (w + 4 * k))) fun e ⟨p, q⟩ => by simp [crosses, p, q]
          rw [front_path ha] at this
          rw [case_yes rfl]
          exact congrArg List.length this
      · have whole := (Piece.moved s t 105 104 k (path m E) B₁.length).trans piece
        rw [Int.zero_add] at whole
        obtain ⟨hy, there⟩ := whole.step hx
        obtain ⟨i, J, hi, move, one, _, rank⟩ := known.copy _ hy
        have total := one.trans whole
        obtain ⟨_, here⟩ := total.step hx
        have at_ := at_ _ (by rw [get_path, case_yes hx])
        have value : ¬along s t (nextEdge (run x (paste (side s t (w + 4 * k)) a (moved (jump s t k) E)))).src < w + 4 * k :=
          of_decide_eq_false at_
        have cut : B₁ = (path B₁.length E).map (arrow (jump s t k)) := by
          rw [← path_moved] at hb
          have := front_path hb
          rwa [path_moved] at this
        -- The steps of the two walks from a line `v ≥ w` on.
        have rear : ∀ v v' : Int, w ≤ v → v' = v + 4 * k →
            ((path x (paste (side s t (w + 4 * k)) a (moved (jump s t k) E))).filter fun e => decide (v' ≤ along s t e.src)) =
              ((path B₁.length E).filter fun e => decide (v ≤ along s t e.src)).map (arrow (jump s t k)) := by
          intro v v' hv eq
          rw [front.rear _ fun e ins => decide_eq_false (by
            have : along s t e.src < w + 4 * k := of_decide_eq_true ins.1
            omega)]
          generalize B₁.length = l at cut
          rw [cut, List.filter_map]
          refine congrArg (List.map _) (List.filter_congr fun e _ => ?_)
          show decide (v' ≤ along s t (plus _ e.src)) = _
          rw [along_moved hs ht]
          exact decide_eq_decide.mpr (by omega)
        have next : ∀ L : List Edge, (L.map (arrow (jump s t ((((j + 1 : Nat) : Int) - 1) * k)))).map (arrow (jump s t k)) =
            L.map (arrow (jump s t ((((j + 1 + 1 : Nat) : Int) - 1) * k))) := by
          intro L
          rw [List.map_map]
          refine List.map_congr_left fun e _ => ?_
          rw [show (((j + 1 + 1 : Nat) : Int) - 1) * k = k + (((j + 1 : Nat) : Int) - 1) * k by
            rw [show ((j + 1 + 1 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) - 1 + 1 by omega, Int.add_mul _ 1, Int.one_mul]
            omega]
          exact arrow_jump s t k _ e
        have grow_ : (((j + 1 + 1 : Nat) : Int) - 1) * k = (((j + 1 : Nat) : Int) - 1) * k + k := by
          rw [show ((j + 1 + 1 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) - 1 + 1 by omega, Int.add_mul _ 1, Int.one_mul]
        have grow' : ((j + 1 + 1 : Nat) : Int) * k = ((j + 1 : Nat) : Int) * k + k := by
          rw [show ((j + 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 by omega, Int.add_mul _ 1, Int.one_mul]
        have pos : (0 : Int) ≤ (((j + 1 : Nat) : Int) - 1) * k := Int.mul_nonneg (by omega) (by omega)
        have pos' : (0 : Int) ≤ ((j + 1 : Nat) : Int) * k := Int.mul_nonneg (by omega) (by omega)
        have start_ : along s t (run i a).pos < w → J = 0 := by
          intro h
          unfold Move InStrip at move
          omega
        have value' : ¬along s t (plus (jump s t (k + J)) (run i a).pos) < w + 4 * k := by rw [here] at value; exact value
        rw [along_moved hs ht] at value'
        refine ⟨i, k + J, hi, ?_, total, fun _ cross => ?_, fun h => ?_, fun h => ?_, fun _ h eq => ?_, fun _ h eq => ?_,
          fun h => by omega, fun h => by omega, fun h => ?_⟩
        · rw [here] at value
          have value : ¬along s t (plus (jump s t (k + J)) (run i a).pos) < w + 4 * k := value
          rw [along_moved hs ht] at value
          unfold Move InStrip at move ⊢
          rcases move with ⟨h, rfl⟩ | ⟨h, l, hl, rfl⟩ | ⟨h, rfl⟩
          · omega
          · refine Or.inr (Or.inl ⟨h, l + 1, by omega, ?_⟩)
            rw [show ((l + 1 : Nat) : Int) = (l : Int) + 1 by omega, Int.add_mul, Int.one_mul]
            omega
          · refine Or.inr (Or.inr ⟨h, ?_⟩)
            rw [show ((j + 1 + 1 : Nat) : Int) - 1 = ((j + 1 : Nat) : Int) - 1 + 1 by omega, Int.add_mul _ 1, Int.one_mul]
            omega
        · have on := (crosses_step _ s t w x).mp cross
          have := step_near (paste (side s t (w + 4 * k)) a (moved (jump s t k) E)) x hs ht
          have value : ¬along s t (run x (paste (side s t (w + 4 * k)) a (moved (jump s t k) E))).pos < w + 4 * k := value
          unfold CrossesAlong at on
          omega
        · have := start_ h
          omega
        · rw [rear (w + 4 * (((j + 1 : Nat) : Int) * k)) _ (by omega) (by rw [grow']; omega), rank.high h, next]
        · omega
        · rw [rear (w + 4 * ((((j + 1 : Nat) : Int) - 1) * k)) _ (by omega) (by rw [grow_]; omega),
            rank.last (Nat.succ_pos j) h (by omega), next]
        · obtain rfl : j = 0 := by omega
          have := front.rear (crosses (side s t (w + 4 * k))) fun e ⟨p, q⟩ => by simp [crosses, p, q]
          have still : J = 0 := by
            unfold Move InStrip at move
            rcases move with ⟨_, h⟩ | ⟨_, l, hl, h⟩ | ⟨_, h⟩
            · exact h
            · obtain rfl : l = 0 := by omega
              rw [h, Int.ofNat_zero, Int.zero_mul]
            · rw [h, show ((0 + 1 : Nat) : Int) - 1 = 0 from rfl, Int.zero_mul]
          rw [case_no (by omega), ← rank.one rfl]
          refine (congrArg List.length this).trans ?_
          generalize B₁.length = l at cut
          rw [cut, filter_moved hs ht, show w + 4 * (k : Int) - 4 * k = w by omega]
          rfl
    · rw [← edges.front (fun e => decide (along s t e.src < w)) fun e out => decide_eq_false (by
        have := of_decide_eq_false out.1
        omega)]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_path u _))
    · refine Nat.le_trans known.above (Nat.le_trans (Nat.le_of_eq ?_) (more_steps (p := fun e =>
        decide (w + 4 * k ≤ along s t e.src)) (fun e h => decide_eq_true (by have := of_decide_eq_true h; omega)) _))
      rw [edges.rear (fun e => decide (w + 4 * k ≤ along s t e.src)) fun e ins => decide_eq_false (by
        have : along s t e.src < w + 4 * k := of_decide_eq_true ins.1
        omega), List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun e _ => ?_)
      show _ = decide (w + 4 * k ≤ along s t (plus _ e.src))
      rw [along_moved hs ht]
      exact decide_eq_decide.mpr (by omega)

end copies

/-- The steps around step `x` of the walk `b` are those around step `i` of the walk `a`, moved by `J` periods: the 104 steps
before, the step itself and the 104 steps after it. If the walk `a` begins less than 104 steps before `i`, so does `b`. -/
def Close (s t : Int) (J : Int) (a : World) (i : Nat) (b : World) (x : Nat) : Prop :=
  (∀ f, f < 105 → nextEdge (run (x + f) b) = arrow (jump s t J) (nextEdge (run (i + f) a))) ∧
    ∀ f, f < 104 → (f < x ↔ f < i) ∧
      (f < x → nextEdge (run (x - 1 - f) b) = arrow (jump s t J) (nextEdge (run (i - 1 - f) a)))

theorem Close.of_piece {s t J : Int} {a b : World} {n u i x : Nat} (piece : Piece s t 105 104 J (path n a) i (path u b) x)
    (hx : x + 105 ≤ u) : Close s t J a i b x := by
  have one : ∀ y l, y < u → (path u b)[y]? = ((path n a)[l]?).map (arrow (jump s t J)) →
      nextEdge (run y b) = arrow (jump s t J) (nextEdge (run l a)) := by
    intro y l hy e
    rw [get_path, get_path, case_yes hy] at e
    by_cases h : l < n
    · rw [case_yes h] at e
      exact Option.some.inj e
    · rw [case_no h] at e
      cases e
  exact ⟨fun f hf => one _ _ (by omega) (piece.1 f hf),
    fun f hf => ⟨(piece.2 f hf).1, fun h => one _ _ (by omega) ((piece.2 f hf).2 h)⟩⟩

/-- **A change in a clean zone changes no short piece of the walk.** Let the two lines of a strip lie in a clean zone of at
least five values. Then every step of the new walk is the copy of a step of the old walk together with the 104 steps before
and the 104 steps after it. -/
theorem close_edges (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start S) s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (below : 0 < w) (free : EmptyAlong S s t w k)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) s t w n) (m x : Nat) :
    ∃ i J, Move s t w k m (run i (start S)).pos J ∧ Close s t J (start S) i (start (copiesAlong S s t w k m)) x ∧
      (0 < k → Rank s t w k m (start S) (start (copiesAlong S s t w k m)) i x J) := by
  by_cases hk : k = 0
  · subst hk
    rw [copies_none]
    refine ⟨x, 0, ?_, ⟨fun f _ => ?_, fun f _ => ⟨Iff.rfl, fun _ => ?_⟩⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · unfold Move
      by_cases h : along s t (run x (start S)).pos < w
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rw [arrow_none]; rfl
    · rw [arrow_none]; rfl
  have hk := Nat.pos_of_ne_zero hk
  have same := same_of_repeats (start S) s t hs ht lo hi zone wide w k low high last
  have before := start_below (s := s) (t := t) below S
  obtain ⟨n₀, all⟩ := same
  -- After `n₀` the two lines are not crossed any more.
  have none : ∀ v, (v = w ∨ v = w + 4 * k) → ∀ i, CrossesAlong (start S) s t v i → i < n₀ := by
    intro v which i cross
    refine Nat.lt_of_not_le fun h => ?_
    have one : (crossingsAlong (start S) s t v (i + 1)).length = (crossingsAlong (start S) s t v i).length := by
      have p := all (i + 1) (by omega)
      have q := all i h
      rcases which with rfl | rfl
      · rw [p.1, q.1]
      · rw [p.2.1, q.2.1]
    rw [list_succ, case_yes cross, List.length_append, List.length_singleton] at one
    omega
  -- And the ant stays on one side of both.
  have fixed : ∀ n, n₀ ≤ n → Fixed (side s t w) (jump s t k) (start S) n := by
    intro n hn
    have h := all n hn
    exact fixed_of_list hs ht (h.1.trans (h.2.2.trans h.2.1.symm))
  obtain ⟨n₁, _, park⟩ := list_facts hs ht below ⟨n₀, all⟩
  have long : ∃ n, n₀ + 105 ≤ n ∧
      (x + 105 ≤ ((path n (start S)).filter fun e => decide (along s t e.src < w)).length ∨
        x + 105 ≤ ((path n (start S)).filter fun e => decide (w + 4 * k ≤ along s t e.src)).length) := by
    have count : ∀ (r : Edge → Bool) d, (∀ i, r (nextEdge (run (n₁ + i) (start S))) = true) →
        d ≤ ((path (n₁ + d) (start S)).filter r).length := by
      intro r d yes
      induction d with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        rw [← Nat.add_assoc, next_path, List.filter_append, List.length_append, List.filter_cons_of_pos (yes d)]
        exact Nat.add_le_add ih (Nat.le_refl 1)
    rcases park with park | park
    · refine ⟨n₁ + (n₀ + x + 105), by omega, Or.inl (Nat.le_trans (by omega) (count _ (n₀ + x + 105) fun i => ?_))⟩
      exact park i
    · refine ⟨n₁ + (n₀ + x + 105), by omega, Or.inr (Nat.le_trans (by omega) (count _ (n₀ + x + 105) fun i => ?_))⟩
      have := park i
      rw [far_side hs ht] at this
      have := of_decide_eq_false this
      exact decide_eq_true (by show w + 4 * (k : Int) ≤ along s t (run (n₁ + i) (start S)).pos; omega)
  obtain ⟨n, hn, long⟩ := long
  have late : ∀ i, CrossesAlong (start S) s t w i ∨ CrossesAlong (start S) s t (w + 4 * k) i → i + 105 ≤ n := by
    intro i c
    rcases c with c | c
    · have := none w (Or.inl rfl) i c
      omega
    · have := none _ (Or.inr rfl) i c
      omega
  have pairs : ∀ i j, CrossesAlong (start S) s t w i → CrossesAlong (start S) s t (w + 4 * k) j →
      (crossingsAlong (start S) s t w i).length = (crossingsAlong (start S) s t (w + 4 * k) j).length →
        Again (start S) s t 105 103 k i j := fun i j one two number =>
    same_number hs ht zone wide k low high one two number
  have kept : ∃ u, Kept s t w k m (start S) (start (copiesAlong S s t w k m)) n u := by
    cases m with
    | zero =>
      rw [← pull_copies hs ht S w k below free]
      exact kept_none hs ht before (fixed n (by omega)) late pairs
    | succ j =>
      rw [← expand_copies hs ht S w k below free j]
      obtain ⟨_, u, _, known⟩ := kept_more hs ht hk before (fixed n (by omega)) late pairs j
      exact ⟨u, known⟩
  obtain ⟨u, known⟩ := kept
  have far : x + 105 ≤ u := by
    rcases long with h | h
    · exact Nat.le_trans h known.below
    · exact Nat.le_trans h (Nat.le_trans known.above (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_path u _))))
  obtain ⟨i, J, _, move, piece, _, rank⟩ := known.copy x (by omega)
  exact ⟨i, J, move, .of_piece piece far, fun _ => rank⟩

/-! ## Clean values stay clean -/

theorem Close.same_place {s t J : Int} {a b : World} {i x : Nat} (close : Close s t J a i b x) :
    (run x b).pos = plus (jump s t J) (run i a).pos := congrArg Edge.src (close.1 0 (by omega))

/-- What `Close` says of the squares. -/
theorem Close.places {s t J : Int} {a b : World} {i x : Nat} (close : Close s t J a i b x) (late : 104 ≤ i) :
    104 ≤ x ∧ ∀ e, e ≤ 209 → (run (x - 104 + e) b).pos = plus (jump s t J) (run (i - 104 + e) a).pos := by
  have late' : 104 ≤ x := by
    have := (close.2 103 (by omega)).1.mpr (by omega)
    omega
  have edges : ∀ e, e < 209 → nextEdge (run (x - 104 + e) b) = arrow (jump s t J) (nextEdge (run (i - 104 + e) a)) := by
    intro e he
    by_cases h : e < 104
    · have := (close.2 (103 - e) (by omega)).2 (by omega)
      rwa [show x - 1 - (103 - e) = x - 104 + e by omega, show i - 1 - (103 - e) = i - 104 + e by omega] at this
    · have := close.1 (e - 104) (by omega)
      rwa [show x + (e - 104) = x - 104 + e by omega, show i + (e - 104) = i - 104 + e by omega] at this
  refine ⟨late', fun e he => ?_⟩
  by_cases h : e < 209
  · exact congrArg Edge.src (edges e h)
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have := congrArg (fun e => e.dst.pos) (edges f (by omega))
    rw [← Nat.add_assoc, ← Nat.add_assoc, run_succ, run_succ]
    exact this

theorem Close.dirs {s t J : Int} {a b : World} {i x : Nat} (close : Close s t J a i b x) (late : 104 ≤ i) (e : Nat)
    (he : e < 209) : (run (x - 104 + e + 1) b).dir = (run (i - 104 + e + 1) a).dir := by
  have late' : 104 ≤ x := (close.places late).1
  rw [run_succ, run_succ]
  by_cases h : e < 104
  · have := (close.2 (103 - e) (by omega)).2 (by omega)
    rw [show x - 1 - (103 - e) = x - 104 + e by omega, show i - 1 - (103 - e) = i - 104 + e by omega] at this
    exact congrArg (fun e => e.dst.dir) this
  · have := close.1 (e - 104) (by omega)
    rw [show x + (e - 104) = x - 104 + e by omega, show i + (e - 104) = i - 104 + e by omega] at this
    exact congrArg (fun e => e.dst.dir) this

theorem Close.squares {s t J : Int} {S S' : List Square} {i x : Nat} (close : Close s t J (start S) i (start S') x) :
    (∀ f, f ≤ 105 → (run (x + f) (start S')).pos = plus (run (i + f) (start S)).pos (periods s t J) ∧
        (run (x + f) (start S')).dir = (run (i + f) (start S)).dir) ∧
      ∀ f, f ≤ 104 → (f ≤ x ↔ f ≤ i) ∧ (f ≤ x →
        (run (x - f) (start S')).pos = plus (run (i - f) (start S)).pos (periods s t J) ∧
          (f < 104 → (run (x - f) (start S')).dir = (run (i - f) (start S)).dir)) := by
  have now : (run x (start S')).pos = plus (run i (start S)).pos (periods s t J) := by
    rw [close.same_place, plus_turn]
    rfl
  have after : ∀ f, f < 105 → (run (x + f + 1) (start S')).pos = plus (run (i + f + 1) (start S)).pos (periods s t J) ∧
      (run (x + f + 1) (start S')).dir = (run (i + f + 1) (start S)).dir := by
    intro f hf
    have := close.1 f hf
    rw [run_succ, run_succ, plus_turn]
    exact ⟨congrArg (fun e => e.dst.pos) this, congrArg (fun e => e.dst.dir) this⟩
  have before : ∀ f, f < 104 → f < x → (run (x - 1 - f) (start S')).pos =
      plus (run (i - 1 - f) (start S)).pos (periods s t J) ∧
        (run (x - 1 - f + 1) (start S')).dir = (run (i - 1 - f + 1) (start S)).dir := by
    intro f hf h
    have := (close.2 f hf).2 h
    rw [run_succ, run_succ, plus_turn]
    exact ⟨congrArg Edge.src this, congrArg (fun e => e.dst.dir) this⟩
  have head : (run x (start S')).dir = (run i (start S)).dir := by
    have zero := (close.2 0 (by omega)).1
    by_cases h : 0 < x
    · have := (before 0 (by omega) h).2
      rwa [show x - 1 - 0 + 1 = x by omega, show i - 1 - 0 + 1 = i by omega] at this
    · rw [show x = 0 by omega, show i = 0 by omega]
      rfl
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · cases f with
    | zero => exact ⟨now, head⟩
    | succ f => exact after f (by omega)
  · cases f with
    | zero => exact ⟨⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, fun _ => ⟨now, fun _ => head⟩⟩
    | succ f =>
      have same := (close.2 f (by omega)).1
      refine ⟨by omega, fun h => ⟨?_, fun more => ?_⟩⟩
      · have := (before f (by omega) (by omega)).1
        rwa [show x - 1 - f = x - (f + 1) by omega, show i - 1 - f = i - (f + 1) by omega] at this
      · have := (close.2 (f + 1) (by omega)).1
        by_cases first : f + 1 < x
        · have := (before (f + 1) (by omega) first).2
          rwa [show x - 1 - (f + 1) + 1 = x - (f + 1) by omega, show i - 1 - (f + 1) + 1 = i - (f + 1) by omega] at this
        · rw [show x - (f + 1) = 0 by omega, show i - (f + 1) = 0 by omega]
          rfl

/-- If every step on the value `c'` of the new walk is close to a step on the value `c` of the old one, and `c` is clean,
so is `c'`. -/
theorem repeats_of_close {a b : World} {s t s' t' c c' : Int} (clean : RepeatsAlong a s' t' c)
    (close : ∀ x, along s' t' (run x b).pos = c' → ∃ i J, along s' t' (run i a).pos = c ∧ Close s t J a i b x) :
    RepeatsAlong b s' t' c' := by
  intro x on
  obtain ⟨i, J, on', close⟩ := close x on
  obtain ⟨late, σ, sign, period⟩ := clean i on'
  obtain ⟨late', place⟩ := close.places late
  refine ⟨late', σ, sign, fun j lo hi => ?_⟩
  have one := place (j - (x - 104)) (by omega)
  have two := place (j - (x - 104) + 104) (by omega)
  rw [show x - 104 + (j - (x - 104)) = j by omega] at one
  rw [show x - 104 + (j - (x - 104) + 104) = j + 104 by omega,
    show i - 104 + (j - (x - 104) + 104) = i - 104 + (j - (x - 104)) + 104 by omega,
    period (i - 104 + (j - (x - 104))) (by omega) (by omega)] at two
  rw [one, two, plus_assoc]

theorem clean_of_close {a b : World} {s t s' t' c c' : Int} (clean : CleanAlong a s' t' c)
    (close : ∀ x, along s' t' (run x b).pos = c' → ∃ i J, along s' t' (run i a).pos = c ∧ Close s t J a i b x) :
    CleanAlong b s' t' c' := by
  intro x on
  obtain ⟨i, J, on', close⟩ := close x on
  obtain ⟨late, h, p, axis, dirs⟩ := clean i on'
  exact ⟨(close.places late).1, h, p, axis, fun e he => (close.dirs late e he).trans (dirs e he)⟩

/-- A value of the axis of the strip is the new place of one value only. -/
theorem Move.value {s t w : Int} {k m : Nat} {z : Square} {J c c' : Int} (move : Move s t w k m z J)
    (place : (c < w ∧ c' = c) ∨ (w ≤ c ∧ c < w + 4 * k ∧ ∃ j : Nat, j < m ∧ c' = c + 4 * ((j : Int) * k)) ∨
      (w + 4 * k ≤ c ∧ c' = c + 4 * (((m : Int) - 1) * k))) (e : along s t z + 4 * J = c') : along s t z = c := by
  have less : ∀ i j : Nat, i < j → (i : Int) * k + k ≤ (j : Int) * k := by
    intro i j h
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    exact_mod_cast this
  have pos : ∀ i : Nat, 0 ≤ (i : Int) * k := fun i => Int.mul_nonneg (by omega) (by omega)
  have top : ((m : Int) - 1) * k = (m : Int) * k - k := by rw [Int.sub_mul, Int.one_mul]
  have zero := pos m
  unfold Move InStrip at move
  rw [top] at move place
  rcases move with ⟨a, rfl⟩ | ⟨a, i, hi, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases place with ⟨b, rfl⟩ | ⟨b, b', j, hj, rfl⟩ | ⟨b, rfl⟩
  · omega
  · have := pos j; omega
  · omega
  · have := pos i; omega
  · rcases Nat.lt_trichotomy i j with h | h | h
    · have := less i j h; omega
    · subst h; omega
    · have := less j i h; omega
  · have := less i m hi; omega
  · omega
  · have := less j m hj; omega
  · omega

public section

/-- **A change in a clean zone changes no short piece of the walk.** Let the two lines of a strip lie in a clean zone of at
least five values, and let the ant cross its line finitely often. If the strip is taken out or repeated, every step `x` of the
new walk is the copy of a step `i` of the old walk, together with the 104 steps before it and the 104 steps after it: the
squares are the same up to one move by `J` periods, and the headings are the same. If the old walk begins less than 104 steps
before `i`, so does the new one before `x`. -/
theorem close_copies (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start S) s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (below : 0 < w) (free : EmptyAlong S s t w k)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) s t w n) (m x : Nat) :
    ∃ i J, Band.Moves ⟨s, t, w, k⟩ m (run i (start S)).pos J ∧
      (∀ f, f ≤ 105 → (run (x + f) (start (copiesAlong S s t w k m))).pos = plus (run (i + f) (start S)).pos (periods s t J) ∧
        (run (x + f) (start (copiesAlong S s t w k m))).dir = (run (i + f) (start S)).dir) ∧
      ∀ f, f ≤ 104 → (f ≤ x ↔ f ≤ i) ∧ (f ≤ x →
        (run (x - f) (start (copiesAlong S s t w k m))).pos = plus (run (i - f) (start S)).pos (periods s t J) ∧
          (f < 104 → (run (x - f) (start (copiesAlong S s t w k m))).dir = (run (i - f) (start S)).dir)) := by
  obtain ⟨i, J, move, close, _⟩ := close_edges S s t hs ht lo hi zone wide w k low high below free last m x
  exact ⟨i, J, move, close.squares⟩

/-- **Clean values stay clean** (`lem:persist`). Let the two lines of a strip lie in a clean zone of at least five values, and
let the ant cross its line finitely often. If the strip is taken out or repeated, every value of the other axis that
was clean is clean, and every value of the axis of the strip that was clean is clean at its new place. A value of the strip
itself is clean in every copy. -/
theorem repeats_copies (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start S) s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (below : 0 < w) (free : EmptyAlong S s t w k)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) s t w n) (m : Nat) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, RepeatsAlong (start S) s' t' c →
        RepeatsAlong (start (copiesAlong S s t w k m)) s' t' c) ∧
      ∀ c c', RepeatsAlong (start S) s t c → (c < w ∧ c' = c) ∨
        (w ≤ c ∧ c < w + 4 * k ∧ ∃ j : Nat, j < m ∧ c' = c + 4 * ((j : Int) * k)) ∨
          (w + 4 * k ≤ c ∧ c' = c + 4 * (((m : Int) - 1) * k)) →
            RepeatsAlong (start (copiesAlong S s t w k m)) s t c' := by
  have close := close_edges S s t hs ht lo hi zone wide w k low high below free last m
  refine ⟨fun s' t' hs' ht' other c clean => repeats_of_close (s := s) (t := t) clean fun x on => ?_,
    fun c c' clean place => repeats_of_close (s := s) (t := t) clean fun x on => ?_⟩
  · obtain ⟨i, J, _, close, _⟩ := close x
    rw [close.same_place, still_value hs ht hs' ht' other] at on
    exact ⟨i, J, on, close⟩
  · obtain ⟨i, J, move, close, _⟩ := close x
    rw [close.same_place, along_moved hs ht] at on
    exact ⟨i, J, move.value place on, close⟩

/-- The same for clean values with the turns of the highway. -/
theorem clean_copies (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (lo hi : Int)
    (zone : ∀ c, lo ≤ c → c ≤ hi → RepeatsAlong (start S) s t c) (wide : lo + 4 ≤ hi) (w : Int) (k : Nat) (low : lo ≤ w)
    (high : w + 4 * k ≤ hi + 1) (below : 0 < w) (free : EmptyAlong S s t w k)
    (last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) s t w n) (m : Nat) :
    (∀ s' t', (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) → s' * t' = -(s * t) → ∀ c, CleanAlong (start S) s' t' c →
        CleanAlong (start (copiesAlong S s t w k m)) s' t' c) ∧
      ∀ c c', CleanAlong (start S) s t c → (c < w ∧ c' = c) ∨
        (w ≤ c ∧ c < w + 4 * k ∧ ∃ j : Nat, j < m ∧ c' = c + 4 * ((j : Int) * k)) ∨
          (w + 4 * k ≤ c ∧ c' = c + 4 * (((m : Int) - 1) * k)) →
            CleanAlong (start (copiesAlong S s t w k m)) s t c' := by
  have close := close_edges S s t hs ht lo hi zone wide w k low high below free last m
  refine ⟨fun s' t' hs' ht' other c clean => clean_of_close (s := s) (t := t) clean fun x on => ?_,
    fun c c' clean place => clean_of_close (s := s) (t := t) clean fun x on => ?_⟩
  · obtain ⟨i, J, _, close, _⟩ := close x
    rw [close.same_place, still_value hs ht hs' ht' other] at on
    exact ⟨i, J, on, close⟩
  · obtain ⟨i, J, move, close, _⟩ := close x
    rw [close.same_place, along_moved hs ht] at on
    exact ⟨i, J, move.value place on, close⟩

end

/-! ## Any number of clean zones on both axes -/

public section

/-- A gap whose part is a clean zone. The strip has at least four values and may lie anywhere in the zone, the zone has at
least five, and the ant crosses the first line of the strip finitely often. The turns of the highway are not used. -/
structure Gap.Clean (g : Gap) (S : List Square) : Prop where
  signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1)
  below : 0 < g.low
  inside : g.low ≤ g.line ∧ g.line + 4 * g.width ≤ g.high
  some : 0 < g.width
  wide : g.low + 5 ≤ g.high
  free : ∀ y ∈ S, ¬g.On y
  zone : ∀ c, g.low ≤ c → c < g.high → RepeatsAlong (start S) g.s g.t c
  last : ∃ N, ∀ n, N ≤ n → ¬CrossesAlong (start S) g.s g.t g.line n

/-- On the same side of the same axis at least one value lies between the parts of two gaps. -/
@[expose] def Gap.Apart (g h : Gap) : Prop := h.s = g.s → h.t = g.t → g.high < h.low ∨ h.high < g.low

end

theorem Gap.Clean.lists {g : Gap} {S : List Square} (clean : g.Clean S) : g.Lists S := by
  have := clean.wide
  have := clean.inside
  exact ⟨clean.signs, clean.below, clean.inside, clean.free, same_of_repeats _ g.s g.t clean.signs.1 clean.signs.2 g.low
    (g.high - 1) (fun c h h' => clean.zone c h (by omega)) (by omega) g.line g.width (by omega) (by omega) clean.last⟩

theorem Gap.Clean.before {g h : Gap} {S : List Square} (one : g.Clean S) (two : h.Clean S) (apart : g.Apart h) :
    Gap.Before S g h := by
  have := two.inside
  have := two.some
  refine ⟨apart, fun other => (Gap.before_of_clean S g h one.signs two.signs other one.zone two.zone ?_).2 other⟩
  omega

/-- The other gap is clean again after a change. -/
theorem Gap.Clean.next {g h : Gap} {S : List Square} (one : g.Clean S) (two : h.Clean S) (apart : g.Apart h) (m : Nat) :
    (g.after m h).Clean (copiesAlong S g.s g.t g.line g.width m) := by
  have good := one.lists
  have good' := two.lists
  have before := one.before two apart
  obtain ⟨D, eq, pos, lies⟩ := Gap.after_moves good good' before m
  have shift := Gap.shift_of good good' before lies
  have w₁ := one.wide
  have i₁ := one.inside
  have w₂ := two.wide
  have i₂ := two.inside
  have b₁ := one.below
  have b₂ := two.below
  obtain ⟨cross, along_⟩ := repeats_copies S g.s g.t one.signs.1 one.signs.2 g.low (g.high - 1)
    (fun c h h' => one.zone c h (by omega)) (by omega) g.line g.width i₁.1 (by omega) (by omega) good.empty one.last m
  rw [eq]
  refine ⟨two.signs, pos, ?_, two.some, ?_, fun y' hy' on => ?_, fun c lo hi => ?_, ?_⟩
  · show h.low + D ≤ h.line + D ∧ h.line + D + 4 * (h.width : Int) ≤ h.high + D
    omega
  · show h.low + D + 5 ≤ h.high + D
    omega
  · -- The part contains no square of the new start.
    rw [← varied_one S g.toBand m] at hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    have move := place_move good.empty m hy
    have away := good'.free y hy
    have one := sees good.fits move ⟨Int.le_refl 0, by omega⟩ (y := y) ⟨by omega, by omega⟩ good'.signs b₂
      (lies_near (lies _ (Int.le_refl _) (by omega)))
    have two := sees good.fits move ⟨Int.le_refl 0, by omega⟩ (y := y) ⟨by omega, by omega⟩ good'.signs
      (show 0 < h.high by omega) (lies_near (lies _ (by omega) (Int.le_refl _)))
    unfold Gap.On at on away
    unfold place place at on
    simp only at on
    omega
  · -- Its values are clean.
    simp only at lo hi
    have old := two.zone (c - D) (by omega) (by omega)
    rcases shift with ⟨⟨es, et⟩, ⟨far, d⟩ | ⟨far, d⟩⟩ | ⟨other, d⟩
    · rw [es, et] at old ⊢
      exact along_ (c - D) c old (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · rw [es, et] at old ⊢
      exact along_ (c - D) c old (Or.inl ⟨by omega, by omega⟩)
    · rw [show c - D = c by omega] at old
      rcases four_ways one.signs.1 one.signs.2 two.signs.1 two.signs.2 with e | e | e
      · exact absurd e other
      · -- The same axis, on the other side of the start.
        have turn : ∀ (a : World) (v : Int), RepeatsAlong a (-g.s) (-g.t) v ↔ RepeatsAlong a g.s g.t (-v) := by
          have half : ∀ (a : World) (s t v : Int), RepeatsAlong a s t v → RepeatsAlong a (-s) (-t) (-v) := by
            intro a s t v clean n on
            have value : along s t (run n a).pos = v := by
              unfold along at on ⊢
              rw [Int.neg_mul, Int.neg_mul] at on
              omega
            obtain ⟨late, σ, sign, same⟩ := clean n value
            refine ⟨late, -σ, by omega, fun i lo hi => ?_⟩
            rw [same i lo hi]
            congr 1
            exact Prod.ext (by simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]) (by simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg])
          intro a v
          constructor
          · intro h
            have := half a _ _ v h
            rwa [Int.neg_neg, Int.neg_neg] at this
          · intro h
            have := half a _ _ _ h
            rwa [Int.neg_neg] at this
        rw [e.1, e.2, turn] at old ⊢
        exact along_ (-c) (-c) old (Or.inl ⟨by omega, rfl⟩)
      · exact cross h.s h.t two.signs.1 two.signs.2 e c old
  · -- The ant crosses the line finitely often.
    obtain ⟨N, last⟩ := two.last
    obtain ⟨n, hn, _, park⟩ := late one.signs.1 one.signs.2 (show 0 < g.line by omega) good.same N
    obtain ⟨n₀, u₀, hn₀, all⟩ := good.late_matches m n
    refine ⟨u₀, fun x hx on => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.le.dest hx
    have known := all 0
    rw [Nat.add_zero, Nat.add_zero] at known
    have park' : (∀ i, along g.s g.t (run (n₀ + i) (start S)).pos < g.line) ∨
        ∀ i, g.line + 4 * g.width ≤ along g.s g.t (run (n₀ + i) (start S)).pos := by
      obtain ⟨e, rfl⟩ := Nat.le.dest hn₀
      rcases park with p | p
      · exact Or.inl fun i => by rw [Nat.add_assoc]; exact p _
      · exact Or.inr fun i => by rw [Nat.add_assoc]; exact p _
    have copy := known.rest park'
    -- The two ends of the step move by the same number of periods.
    obtain ⟨J, move, here, there⟩ : ∃ J, g.Moves m (run (n₀ + d) (start S)).pos J ∧
        (run (u₀ + d) (start (copiesAlong S g.s g.t g.line g.width m))).pos =
          plus (run (n₀ + d) (start S)).pos (periods g.s g.t J) ∧
        (run (u₀ + d + 1) (start (copiesAlong S g.s g.t g.line g.width m))).pos =
          plus (run (n₀ + d + 1) (start S)).pos (periods g.s g.t J) := by
      obtain ⟨I, one, here⟩ := copy_move.mp (copy d)
      obtain ⟨J, two, there⟩ := copy_move.mp (copy (d + 1))
      rw [← Nat.add_assoc, ← Nat.add_assoc] at there
      rw [plus_turn] at here there
      have both : I = J := by
        have wide := i₁
        unfold Move InStrip at one two
        rcases park' with p | p
        · have a := p d
          have b := p (d + 1)
          have : I = 0 := by rcases one with ⟨_, e⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have : J = 0 := by rcases two with ⟨_, e⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          omega
        · have a := p d
          have b := p (d + 1)
          have : I = ((m : Int) - 1) * g.width := by
            rcases one with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e⟩
            · omega
            · omega
            · exact e
          have : J = ((m : Int) - 1) * g.width := by
            rcases two with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, e⟩
            · omega
            · omega
            · exact e
          omega
      subst both
      exact ⟨I, one, here, there⟩
    have stay := over_stays good good' lies move (l := h.line) (by omega) (by omega)
    rw [← here, ← there] at stay
    exact last (n₀ + d) (by omega) ((over_step _ _ _ _ _).mp (stay.symm.trans ((over_step _ _ _ _ _).mpr on)))

/-- The two theorems below at once. -/
theorem clean_walk (new : Prop) (S : List Square) (gs : List Gap) (zones : ∀ g ∈ gs, g.Clean S) (apart : gs.Pairwise Gap.Apart)
    (last : new → ∀ N, Complete S N → ∀ g ∈ gs, EvenAt (start S) g.s g.t g.line g.width N) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) :
    (Highway (start (varied S L)) ↔ Highway (start S)) ∧ (new → Decides S L) := by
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
    exact ⟨Iff.rfl, fun _ => ⟨Iff.rfl, fun z' => ⟨fun h => ⟨z', h, rfl⟩, fun ⟨z, h, e⟩ => by rw [show z' = z from e]; exact h⟩⟩⟩
  | succ r ih =>
    match L, gs, size, which with
    | (b, m) :: L, [], _, which => exact absurd which (by simp)
    | (b, m) :: L, g :: gs, size, which =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at which
      obtain ⟨e, which⟩ := which
      simp only at e
      subst e
      have clean := zones g List.mem_cons_self
      have good := clean.lists
      obtain ⟨hs, ht, below⟩ := good.fits
      have rest : ∀ h ∈ gs, h.Clean S := fun h hh => zones h (List.mem_cons_of_mem _ hh)
      obtain ⟨first, order⟩ := List.pairwise_cons.mp apart
      have others : ∀ c ∈ L, c.1.Fits ∧ g.toBand.Disjoint c.1 := by
        intro c hc
        have : c.1 ∈ gs.map Gap.toBand := which ▸ List.mem_map_of_mem hc
        obtain ⟨h, hh, e⟩ := List.mem_map.mp this
        have good' := (rest h hh).lists
        rw [← e]
        refine ⟨good'.fits, fun es et => ?_⟩
        have := first h hh es et
        have := good.inside
        have := good'.inside
        omega
      have next := ih (copiesAlong S g.s g.t g.line g.width m) (gs.map (g.after m))
        (fun h' hh' => by
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
          exact clean.next (rest h hh) (first h hh) m)
        (by
          rw [List.pairwise_map]
          exact order.imp_of_mem fun {h k} ha hb hk =>
            (before_again good (rest h ha).lists (rest k hb).lists (clean.before (rest h ha) (first h ha))
              (clean.before (rest k hb) (first k hb)) ((rest h ha).before (rest k hb) hk) m).1)
        (fun yes M all h' hh' => by
          obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hh'
          have before := clean.before (rest h hh) (first h hh)
          obtain ⟨D, eq, _, lies⟩ := Gap.after_moves good (rest h hh).lists before m
          exact last_again good (rest h hh).lists before lies
            (fun N now => ⟨last yes N now g List.mem_cons_self, last yes N now h (List.mem_cons_of_mem _ hh)⟩) eq M all)
        (L.map fun c => (g.toBand.after m c.1, c.2))
        (by
          rw [List.map_map, List.map_map]
          have one : L.map (Prod.fst ∘ fun c : Band × Nat => (g.toBand.after m c.1, c.2)) =
              (L.map Prod.fst).map (g.toBand.after m) := by
            rw [List.map_map]
            rfl
          rw [one, which, List.map_map]
          exact List.map_congr_left fun h _ => (band_after g m h).symm)
        (by rw [List.length_map]; exact Nat.succ.inj size)
      refine ⟨?_, fun yes => decides_cons S g.toBand m L good.fits good.empty others
        (decides_lists S g good (fun N now => last yes N now g List.mem_cons_self) m) (next.2 yes)⟩
      rw [varied_cons good.fits good.empty m others]
      exact next.1.trans (strip_along S g.s g.t hs ht g.line g.width below good.empty good.same m)

public section

/-- **Any number of clean zones on both axes: the end of the walk.** One walk decides it for all numbers of copies. The strips
may lie anywhere in their zones, and the zones may be taken in any order. -/
theorem highway_of_clean (S : List Square) (gs : List Gap) (zones : ∀ g ∈ gs, g.Clean S) (apart : gs.Pairwise Gap.Apart)
    (L : List (Band × Nat)) (which : L.map Prod.fst = gs.map Gap.toBand) : Highway (start (varied S L)) ↔ Highway (start S) :=
  (clean_walk False S gs zones apart (fun h => h.elim) L which).1

/-- **Any number of clean zones on both axes: the end of the walk and the new squares.** At the first visit to the square of
`S` that is visited last the two lines of every strip must have been crossed equally often. `Gap.even_last` gives this from
a distance of 9 values. If not all squares are visited, the condition is empty and there are no new squares. -/
theorem decides_of_clean (S : List Square) (gs : List Gap) (zones : ∀ g ∈ gs, g.Clean S) (apart : gs.Pairwise Gap.Apart)
    (last : ∀ N, Complete S N → ∀ g ∈ gs, EvenAt (start S) g.s g.t g.line g.width N) (L : List (Band × Nat))
    (which : L.map Prod.fst = gs.map Gap.toBand) : Decides S L :=
  (clean_walk True S gs zones apart (fun _ => last) L which).2 trivial

/-- The square visited last lies on one side of the zone. If the strip keeps the distance 9 from the end of the zone on this
side, its lines have been crossed equally often at the first visit to this square. Here the turns of the highway are used. -/
theorem Gap.even_last (g : Gap) (S : List Square) (signs : (g.s = 1 ∨ g.s = -1) ∧ (g.t = 1 ∨ g.t = -1))
    (zone : ∀ c, g.low ≤ c → c < g.high → CleanAlong (start S) g.s g.t c)
    (inside : g.low < g.line ∧ g.line + 4 * g.width < g.high) (N : Nat)
    (margin : (along g.s g.t (run N (start S)).pos < g.low ∧ g.low + 9 ≤ g.line) ∨
      (g.high ≤ along g.s g.t (run N (start S)).pos ∧ g.line + 4 * g.width + 9 ≤ g.high)) :
    EvenAt (start S) g.s g.t g.line g.width N :=
  even_of_clean (start S) g.s g.t signs.1 signs.2 g.low (g.high - 1) (fun c a b => zone c a (by omega)) g.line g.width
    inside.1 (by omega) N (by omega)

end

end AntSurgery
