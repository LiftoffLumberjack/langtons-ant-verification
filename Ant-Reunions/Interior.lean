/-
  Family 124. Equal-time reunion filters for the interior region.
  The clock formulas and SW progressions are input from the earlier classification.
  Payden Miller, 2026. Developed by OpenAI Codex. MIT.
-/
import Std

namespace Reunion

-- An interior board has L = l, H = n-l.
def Interior (n l : Int) : Prop :=
  30 ≤ l ∧ l % 4 = 2 ∧ 29 ≤ n-l ∧ n % 2 = 1

def iB (n : Int) : Int := -31 - 4*n
def iG (n l : Int) : Int := 256*n^2 + 6838*n + 157085 - 140*l

-- d = B₂ - B₁, g = G₁ - G₂.  The geometry gives these necessary bounds.
def Near (d g : Int) : Prop := -9 ≤ d ∧ d ≤ 9 ∧ -446 ≤ g ∧ g ≤ 446

theorem interior_filter {n l m r : Int}
    (ha : Interior n l) (hb : Interior m r)
    (h : Near (iB m - iB n) (iG n l - iG m r)) :
    n = m ∧ l = r := by
  unfold Interior at ha hb
  unfold Near iB at h
  have rows : m = n - 2 ∨ m = n ∨ m = n + 2 := by omega
  rcases rows with hrow | hrow | hrow <;> subst m <;> unfold iG at h
  · grind
  · omega
  · grind

-- The four exterior progressions of drift (-2,-2) all have p = 0.
-- b and e are exterior L and H. k is the nonnegative progression index.
def SWTail (b e k B G : Int) : Prop :=
  0 ≤ k ∧
   ((b = 150+4*k ∧ e = 25 ∧ B = 69 ∧ G = 9083527+382768*k+4096*k^2) ∨
    (b = 150+4*k ∧ e = 21 ∧ B = -715-16*k ∧ G = 9006147+377536*k+4096*k^2) ∨
    (b = 150+4*k ∧ e = 27 ∧ B = -739-16*k ∧ G = 9333631+387712*k+4096*k^2) ∨
    (b = 26 ∧ e = 167+8*k ∧ B = -799-32*k ∧ G = 11158487+849480*k+16384*k^2))

-- Only seven possible off-row comparisons survive the coarse bounds.
def Off (k l g : Int) : Prop :=
  (k = 2 ∧ l = 30 ∧ g = -224) ∨
  (k = 3 ∧ l = 58 ∧ g = -24) ∨
  (k = 4 ∧ l = 86 ∧ g = 176) ∨
  (k = 4 ∧ l = 90 ∧ g = -384) ∨
  (k = 5 ∧ l = 114 ∧ g = 376) ∨
  (k = 5 ∧ l = 118 ∧ g = -184) ∨
  (k = 6 ∧ l = 146 ∧ g = 16)

private theorem off_filter {k l g : Int}
    (hl : Interior (173+4*k) l)
    (hg : g = -8464+4120*k-140*(l-30)) (h : -446 ≤ g ∧ g ≤ 446) :
    Off k l g := by
  unfold Interior at hl
  have ks : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  unfold Off
  rcases ks with hk | hk | hk | hk | hk <;> subst k
  · left; omega
  · right; left; omega
  · right; right
    have ls : l = 86 ∨ l = 90 := by omega
    rcases ls with hl' | hl'
    · left; omega
    · right; left; omega
  · right; right; right; right
    have ls : l = 114 ∨ l = 118 := by omega
    rcases ls with hl' | hl'
    · left; omega
    · right; left; omega
  · right; right; right; right; right; right; omega

theorem mixed_filter {n l b e k B G : Int}
    (hi : Interior n l) (he : SWTail b e k B G)
    (h : Near (B - iB n) (iG n l - G)) :
    (e = 21 ∧ n = b+21 ∧ B - iB n = 0 ∧ (iG n l - G) % 8 = 4) ∨
    (e = 21 ∧ n = b+23 ∧ B - iB n = 8 ∧ Off k l (iG n l - G)) := by
  unfold Interior at hi
  unfold Near iB at h
  rcases he with ⟨hk, h25 | h21 | h27 | h26⟩
  · omega
  · rcases h21 with ⟨rfl,rfl,rfl,rfl⟩
    have rows : n = 169+4*k ∨ n = 171+4*k ∨ n = 173+4*k := by omega
    rcases rows with hn | hn | hn <;> subst n
    · unfold iG at h
      grind
    · left
      refine ⟨rfl, by omega, by unfold iB; omega, ?_⟩
      have gap : iG (171+4*k) l - (9006147+377536*k+4096*k^2) =
          -198268+24*k-140*(l-30) := by unfold iG; grind
      omega
    · right
      refine ⟨rfl, by omega, by unfold iB; omega, ?_⟩
      exact off_filter hi (by unfold iG; grind) h.2.2
  · rcases h27 with ⟨rfl,rfl,rfl,rfl⟩
    have rows : n = 175+4*k ∨ n = 177+4*k ∨ n = 179+4*k := by omega
    rcases rows with hn | hn | hn <;> subst n <;> unfold iG at h <;> grind
  · rcases h26 with ⟨rfl,rfl,rfl,rfl⟩
    have rows : n = 191+8*k ∨ n = 193+8*k := by omega
    rcases rows with hn | hn <;> subst n <;> unfold iG at h <;> grind

-- For any prescribed lower bound on k, construct an admissible pair
-- realizing g.  In the variables l = 30+4a, b = 150+4k the equation is
-- 3k - 70a = (g-4)/8 + 24784.  Increase (k,a) by (70,3) as needed.
theorem mixed_realize (g lower : Int) (hg : g % 8 = 4) :
    ∃ n l b k B G : Int, lower ≤ k ∧ Interior n l ∧ SWTail b 21 k B G ∧
      n = b+21 ∧ B - iB n = 0 ∧ iG n l - G = g := by
  let s := (g-4)/8 + 24784
  let w := max s (-s) + max lower 0
  let k := 70*w - 23*s
  let a := 3*w - s
  have sw : s ≤ w ∧ -s ≤ w ∧ lower ≤ w := by unfold w; omega
  have ka : lower ≤ k ∧ 0 ≤ k ∧ 0 ≤ a ∧ a ≤ k ∧ 3*k - 70*a = s := by
    unfold k a
    omega
  refine ⟨171+4*k,30+4*a,150+4*k,k,-715-16*k,9006147+377536*k+4096*k^2,
    ka.1, by unfold Interior; omega, ⟨ka.2.1, Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)⟩,
    by omega, by unfold iB; omega, ?_⟩
  have gap : iG (171+4*k) (30+4*a) - (9006147+377536*k+4096*k^2) =
      -198268+8*(3*k-70*a) := by unfold iG; grind
  rw [gap, ka.2.2.2.2]
  unfold s
  omega

end Reunion

#print axioms Reunion.interior_filter
#print axioms Reunion.mixed_filter
#print axioms Reunion.mixed_realize
