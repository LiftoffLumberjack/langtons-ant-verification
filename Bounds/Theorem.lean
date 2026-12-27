import Corridor
import Replay

namespace Exclusion

/-- Every proper subset of W reaches a highway. Arbitrarily many additional
    changes confined to an appropriate backward half-plane preserve it. -/
theorem proper_highway (s : List Pt) (h : Proper s) : Excludes s := by
 have hi : mask s W ∈ allBlocks.map Prod.snd := by
   rw [indices_ok, List.mem_range]
   exact proper_idx h
 obtain ⟨z,hz,he⟩ := List.mem_map.mp hi
 have hc : checked z.2 z.1 = true := List.all_eq_true.mp full_ok z hz
 rw [he] at hc
 exact use_check h hc

/-- No proper subset of the specific thirteen-cell board W covers the grid. -/
theorem proper_subset_cannot_cover
   (s : List Pt) (sub : ∀ p, p ∈ s → p ∈ W) (miss : ∃ q, q ∈ W ∧ q ∉ s) :
   ¬ covers (initial s) :=
 (proper_highway s ⟨sub,miss⟩).itself

theorem times_bound : allBlocks.all (fun z => decide (104 * (z.1 / 40000) ≤ 93912)) = true := by
 native_decide

/-- All proper subsets share this protected region. An arbitrary finite
    recoloring outside it, even with no size cap, preserves noncoverage. -/
theorem corridor_exclusion (s b : List Pt) (h : Proper s)
  (hg : ∀ p, guarded p → (p ∈ b ↔ p ∈ s)) :
  (∃ t h, t ≤ 93912 ∧ Highway (initial b) t h) ∧ ¬covers (initial b) := by
 have hi : mask s W ∈ allBlocks.map Prod.snd := by
   rw [indices_ok, List.mem_range]
   exact proper_idx h
 obtain ⟨z,hz,he⟩ := List.mem_map.mp hi
 have hc : checked z.2 z.1 = true := List.all_eq_true.mp full_ok z hz
 rw [he] at hc
 have ht : 104 * (z.1 / 40000) ≤ 93912 :=
   of_decide_eq_true (List.all_eq_true.mp times_bound z hz)
 have hs := strips h hc ht hg
 exact ⟨⟨_,_,ht,hs.1⟩,hs.2⟩

#print axioms check_sound
#print axioms proper_idx
#print axioms region
#print axioms use_check
#print axioms proper_highway
#print axioms proper_subset_cannot_cover
#print axioms corridor_exclusion
end Exclusion
