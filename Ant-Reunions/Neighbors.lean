/- Family 124. The finite exterior test orders by drift and clock.
   Each triple in one group spans more than the whole meeting window.
   The seven exceptions below are filtered out geometrically in Spectrum.lean. -/
import Tables
open Gap
namespace Neighborhood

set_option maxHeartbeats 16000000
set_option maxRecDepth 18000

abbrev close (p q : Point) : Prop :=
  p.u = q.u ∧ p.v = q.v ∧ -9 ≤ q.b-p.b ∧ q.b-p.b ≤ 9 ∧
  -446 ≤ q.g-p.g ∧ q.g-p.g ≤ 446

abbrev bad (u v a b g : Int) : Prop :=
  (u = 2 ∧ v = -2 ∧
    ((a = 0 ∧ b = 8 ∧ g = -136) ∨
     (a = 1 ∧ b = -7 ∧ (g = -342 ∨ g = 102 ∨ g = 442 ∨ g = -218)))) ∨
  (u = -2 ∧ v = -2 ∧ a = 0 ∧ b = 4 ∧ g = 84) ∨
  (u = -2 ∧ v = 2 ∧ a = 0 ∧ b = 0 ∧ g = -284)

abbrev excluded (p q : Point) : Prop :=
  bad p.u p.v (q.p-p.p) (q.b-p.b) (q.g-p.g) ∨
  bad q.u q.v (p.p-q.p) (p.b-q.b) (p.g-q.g)

abbrev protectedPair (p q : Point) : Prop :=
  p.id ≠ q.id → close p q → excluded p q

theorem rev {p q : Point} (h : protectedPair p q) : protectedPair q p := by
  intro ne hc
  exact Or.symm (h (Ne.symm ne) (by unfold close at *; omega))

def label (p : Point) := 10*p.u + p.v

abbrev before (p q : Point) : Prop :=
  label p < label q ∨ (label p = label q ∧ p.g ≤ q.g ∧ protectedPair p q)

abbrev far (p q : Point) : Prop :=
  label p < label q ∨ (label p = label q ∧ p.g + 447 ≤ q.g)

def skip (p : Point) : List Point → Bool
  | [] => true
  | r::_ => decide (far p r)

def links : List Point → Bool
  | [] => true
  | [_] => true
  | p::q::xs => decide (before p q) && skip p xs && links (q::xs)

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

theorem far_before {p q : Point} (h : far p q) : before p q := by
  rcases h with h | ⟨a,b⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,by omega, fun _ c => by have := c.2.2.2.2.2; omega⟩

theorem links_sound {xs : List Point} (h : links xs = true) : xs.Pairwise before := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      rw [links, Bool.and_eq_true, Bool.and_eq_true] at h
      have hab := of_decide_eq_true h.1.1
      have hbc := ih h.2
      refine List.pairwise_cons.mpr ⟨?_,hbc⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hab
      cases ys with
      | nil => simp at hd
      | cons c zs =>
        have hs : decide (far a c) = true := h.1.2
        have hac : far a c := of_decide_eq_true hs
        apply far_before
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hac
        have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp hbc).2).1 d hd
        rcases hcd with h | ⟨e,g,_⟩ <;> unfold far at * <;> omega

theorem sound {p q : Point} (h : before p q) : protectedPair p q := by
  intro ne hc
  have hl : label p = label q := by simp only [label,hc.1,hc.2.1]
  rcases h with lt | ⟨_,_,s⟩
  · omega
  · exact s ne hc

def samples := box ++ tails.flatMap (fun r => (List.range 16).map r.atK)

theorem finite_ok : links (sort 11 samples) = true := by decide +kernel

theorem finite_pair {p q : Point} (hp : p ∈ samples) (hq : q ∈ samples) :
    protectedPair p q := by
  have sorted := (links_sound finite_ok).imp (fun h => sound h)
  have back : (sort 11 samples).Pairwise (flip protectedPair) :=
    sorted.imp (fun h => rev h)
  have h := List.Pairwise.forall_of_forall_of_flip
    (fun p _ ne => False.elim (ne rfl)) sorted back
  exact h ((mem_sort 11).mpr hp) ((mem_sort 11).mpr hq)

theorem maximum_box : (box.all fun p => decide (p.g ≤ 10826561)) = true := by decide +kernel
theorem box_parity : (box.all fun p => decide (0 ≤ p.p ∧ p.p ≤ 1)) = true := by decide +kernel

end Neighborhood
#print axioms Neighborhood.finite_pair
