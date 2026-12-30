/-
  Family 124. Integer consequences of the published clock and merger formulas.
  This file takes the reduction to those formulas as an external hypothesis.
  It does not formalize the ant simulations or the strip extensions.
  Payden Miller, 2026. Developed by OpenAI Codex. MIT.
-/
import Std

namespace Family124

def contact (n l : Int) := 256*n^2 + 3064*n + 32*l + 8729

def onset (n l : Int) := contact n l + 3602*l + 3774*(n-l) + 149006

-- A fixed row determines the unique path for all interior starts.
theorem interior_gap {n l k : Int} (hl : l % 4 = 2) (hk : k % 4 = 2) (hne : l ≠ k) :
    let δ := onset n l - onset n k
    δ = 140*(k-l) ∧ δ % 560 = 0 ∧ (δ ≤ -560 ∨ 560 ≤ δ) := by
  unfold onset contact
  dsimp
  omega

-- l is the interior L, b the exterior L, e the exterior H.
-- n is the interior row, D the exterior delay, i and j the onset offsets.
-- The two 667 families use i=j=0 because their common offsets cancel.
def mixed (n l b e D i j : Int) : Prop :=
  l ≥ 30 ∧ l % 4 = 2 ∧ n-l ≥ 29 ∧ b % 4 = 2 ∧
  ((n = b+e ∧ i = 0 ∧ j = 0 ∧
      ((e = 27 ∧ b ≥ 34 ∧ D = 3208*b + 277000) ∨
       (e = 21 ∧ b ≥ 58 ∧ D = 3736*b + 423228))) ∨
   (n = 85 ∧ b = 22 ∧ e = 37 ∧ D = 819160 ∧ i = 0 ∧ j = 4860) ∨
   (n = 59 ∧ b = 38 ∧ e = 21 ∧ D = 598600 ∧ i = 108 ∧ j = 0) ∨
   (n = 61 ∧ b = 38 ∧ e = 23 ∧ D = 409068 ∧ i = 4 ∧ j = 0) ∨
   (n = 71 ∧ b = 50 ∧ e = 21 ∧ D = 634896 ∧ i = 104 ∧ j = 0) ∨
   (n = 75 ∧ b = 54 ∧ e = 21 ∧ D = 624080 ∧ i = 4 ∧ j = 0))

def lag (n l b e D i j : Int) := onset n l + i - (contact (b+e) b + D + j)

theorem mixed_gap {n l b e D i j : Int} (h : mixed n l b e D i j) :
    let δ := lag n l b e D i j
    δ % 4 = 0 ∧ (δ ≤ -4 ∨ 4 ≤ δ) := by
  unfold lag onset contact
  rcases h with ⟨_,_,_,_,h⟩
  rcases h with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> dsimp <;> omega

-- Exact description of the two extremal families, with interior first.
def sharp (n l b e δ : Int) : Prop :=
  ∃ s : Int, s ≥ 0 ∧ n = b+21 ∧ e = 21 ∧
    ((δ = -4 ∧ l = 30+12*s ∧ b = 33194+280*s) ∨
     (δ = 4 ∧ l = 38+12*s ∧ b = 33382+280*s))

theorem sharp_only {n l b e D i j : Int} (h : mixed n l b e D i j)
    (hδ : lag n l b e D i j = -4 ∨ lag n l b e D i j = 4) :
    sharp n l b e (lag n l b e D i j) := by
  unfold lag onset contact at *
  rcases h with ⟨hl,hl4,hh,hb,h⟩
  rcases h with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rcases h with ⟨rfl,hb',rfl⟩ | ⟨rfl,hb',rfl⟩
    · have : b = 58 ∨ b = 62 := by omega
      rcases this with rfl | rfl <;> omega
    · refine ⟨(l-30)/12,?_⟩
      omega
  all_goals dsimp at hδ
  all_goals omega

theorem sharp_realized {n l b e δ : Int} (h : sharp n l b e δ) :
    mixed n l b e (3736*b+423228) 0 0 ∧ lag n l b e (3736*b+423228) 0 0 = δ := by
  rcases h with ⟨s,hs,rfl,rfl,h⟩
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    constructor
    · exact ⟨by omega, by omega, by omega, by omega, Or.inl
        ⟨rfl, rfl, rfl, Or.inr ⟨rfl, by omega, rfl⟩⟩⟩
    · unfold lag onset contact
      omega

end Family124

#print axioms Family124.interior_gap
#print axioms Family124.mixed_gap
#print axioms Family124.sharp_only
#print axioms Family124.sharp_realized
