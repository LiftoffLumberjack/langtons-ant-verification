import Tables

namespace Gap

-- An integer label that depends only on the path key.
-- No injectivity assumption on the encoding is required.
def label (p : Point) := 1000000*p.u + 100000*p.v + 10000*p.p + p.b

abbrev Before (p q : Point) : Prop :=
  label p < label q ∨
  (label p = label q ∧
    (p.g + 285 ≤ q.g ∨ (p.g + 284 = q.g ∧ p.id = (82,17) ∧ q.id = (82,15))))

def links : List Point → Bool
  | [] => true
  | [_] => true
  | p::q::xs => decide (Before p q) && links (q::xs)

def order (p q : Point) : Bool :=
  decide (label p < label q ∨ (label p = label q ∧ p.g ≤ q.g))

-- A structurally recursive merge sort. Only membership preservation is
-- needed for soundness. Insufficient fuel would just leave an unsorted list,
-- which is still subject to the adjacent-pair test.
def combine : Nat → List Point → List Point → List Point
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, a::xs, b::ys =>
    if order a b then a :: combine n xs (b::ys) else b :: combine n (a::xs) ys

theorem mem_combine (n : Nat) (xs ys : List Point) (p : Point) :
    p ∈ combine n xs ys ↔ p ∈ xs ∨ p ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [combine]
  | succ n ih =>
    cases xs with
    | nil => simp [combine]
    | cons a xs =>
      cases ys with
      | nil => simp [combine]
      | cons b ys =>
        rw [combine]
        split <;> simp only [List.mem_cons, ih] <;> grind

def sort : Nat → List Point → List Point
  | 0, xs => xs
  | n+1, xs =>
    let m := xs.length/2
    combine xs.length (sort n (xs.take m)) (sort n (xs.drop m))

theorem mem_sort {p : Point} {xs : List Point} (n : Nat) :
    p ∈ sort n xs ↔ p ∈ xs := by
  induction n generalizing xs with
  | zero => simp [sort]
  | succ n ih =>
    rw [sort]
    simp only [mem_combine, ih, ← List.mem_append, List.take_append_drop]

theorem links_sound {xs : List Point} (h : links xs = true) : xs.Pairwise Before := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have pair : Before a b ∧ links (b::ys) = true := by
        rw [links] at h
        simpa using h
      have hab := pair.1
      have hbc := ih pair.2
      refine List.pairwise_cons.mpr ⟨?_,hbc⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · have he := (List.pairwise_cons.mp hbc).1 c hc
        unfold Before at *
        omega

theorem before_safe {p q : Point} (h : Before p q) : Safe p q := by
  intro hkey _
  have hh : label p = label q := by
    simp only [Point.key, Prod.mk.injEq] at hkey
    obtain ⟨h1,h2,h3,h4⟩ := hkey
    simp only [label,h1,h2,h3,h4]
  rcases h with lt | ⟨_,h | ⟨g,i,j⟩⟩
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr ⟨i,j,by omega⟩))

def samples (ps : List Point) (rs : List Ray) :=
  ps ++ rs.flatMap (fun r => (List.range 16).map r.atK)

theorem certify (ps : List Point) (rs : List Ray)
    (maxp : (ps.all fun p => decide (p.g ≤ 10826561)) = true)
    (sorted : links (sort 11 (samples ps rs)) = true) : checkB ps rs = true := by
  have hp : (sort 11 (samples ps rs)).Pairwise Safe :=
    (links_sound sorted).imp (fun h => before_safe h)
  have hn : (sort 11 (samples ps rs)).Pairwise (flip Safe) :=
    hp.imp (fun h => reverse_safe h)
  have h := List.Pairwise.forall_of_forall_of_flip
    (fun p _ _ ne => False.elim (ne rfl)) hp hn
  unfold checkB
  rw [maxp, Bool.true_and]
  apply List.all_eq_true.mpr
  intro p h₁
  apply List.all_eq_true.mpr
  intro q h₂
  exact decide_eq_true (h ((mem_sort 11).mpr h₁) ((mem_sort 11).mpr h₂))

end Gap
