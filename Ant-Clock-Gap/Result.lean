/-
  No synchronization in the clock model of family 124.
  The reduction from the actual trajectories is the external, computer-assisted
  merger classification. All absolute offsets here refer to the canonical phase.
-/
import Ordered
import Mixed
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Gap
open Family124

set_option maxHeartbeats 3000000 in
theorem verifiedRays : checkR tails = true := by decide +kernel

theorem verifiedBox : checkB box tails = true := by
  apply certify
  · decide +kernel
  · decide +kernel

theorem exterior_gap {p q : Point}
    (hp : Exterior box tails p) (hq : Exterior box tails q)
    (hk : p.key = q.key) (hne : p.id ≠ q.id) :
    p.g + 284 ≤ q.g ∨ q.g + 284 ≤ p.g := by
  have sep := all_exterior verifiedRays verifiedBox hp hq hk hne
  omega

theorem exterior_sharp_only {p q : Point}
    (hp : Exterior box tails p) (hq : Exterior box tails q)
    (hk : p.key = q.key) (hne : p.id ≠ q.id) (hs : p.g = q.g+284) :
    p.id = (82,15) ∧ q.id = (82,17) := by
  have sep := all_exterior verifiedRays verifiedBox hp hq hk hne
  rcases sep with h | h | ⟨a,b,_⟩ | ⟨_,_,h⟩
  · omega
  · omega
  · exact ⟨a,b⟩
  · omega

theorem exterior_sharp :
    (⟨82,15,-2,2,1,-6,3174625⟩ : Point) ∈ box ∧
    (⟨82,17,-2,2,1,-6,3174341⟩ : Point) ∈ box := by decide +kernel

-- Inputs are ordered with the interior board first for a mixed pair.
-- A lag is the first clock minus the second.
inductive Classified : (Int × Int) → (Int × Int) → Int → Prop where
  | interior (n l k : Int) (hl : l%4 = 2) (hk : k%4 = 2) (ne : l ≠ k) :
      Classified (l,n-l) (k,n-k) (onset n l - onset n k)
  | cross (n l b e D i j : Int) (h : mixed n l b e D i j) :
      Classified (l,n-l) (b,e) (lag n l b e D i j)
  | exterior (p q : Point) (hp : Exterior box tails p) (hq : Exterior box tails q)
      (hk : p.key = q.key) (ne : p.id ≠ q.id) :
      Classified p.id q.id (p.g-q.g)

theorem gap {a b : Int × Int} {δ : Int} (h : Classified a b δ) :
    δ ≤ -4 ∨ 4 ≤ δ := by
  cases h with
  | interior n _ _ h₁ h₂ ne =>
    have e := (interior_gap (n := n) h₁ h₂ ne).2.2
    omega
  | cross _ _ _ _ _ _ _ hm => exact (mixed_gap hm).2
  | exterior _ _ hp hq hk ne =>
    have e := exterior_gap hp hq hk ne
    omega

theorem no_sync {a b : Int × Int} : ¬ Classified a b 0 := by
  intro h
  have := gap h
  omega

theorem only_four {a b : Int × Int} {δ : Int} (h : Classified a b δ)
    (eq : δ = -4 ∨ δ = 4) : sharp (a.1+a.2) a.1 b.1 b.2 δ := by
  cases h with
  | interior n _ _ h₁ h₂ ne =>
    have e := (interior_gap (n := n) h₁ h₂ ne).2.2
    omega
  | cross n l b e D i j hm =>
    change sharp (l+(n-l)) l b e _
    rw [show l+(n-l) = n by omega]
    exact sharp_only hm eq
  | exterior _ _ hp hq hk ne =>
    have e := exterior_gap hp hq hk ne
    omega

theorem realize_four {n l b e δ : Int} (h : sharp n l b e δ) :
    Classified (l,n-l) (b,e) δ := by
  obtain ⟨hm,hδ⟩ := sharp_realized h
  rw [← hδ]
  exact .cross _ _ _ _ _ _ _ hm

end Gap
#print axioms Gap.verifiedRays
#print axioms Gap.verifiedBox
#print axioms Gap.exterior_sharp
#print axioms Gap.exterior_sharp_only
#print axioms Gap.exterior_gap
#print axioms Gap.gap
#print axioms Gap.no_sync
#print axioms Gap.only_four
#print axioms Gap.realize_four
