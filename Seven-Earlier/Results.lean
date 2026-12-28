import Case18
import Case17
import Case16
import Case15
import Case14
import Case13
import Case4

namespace Earlier
def indices : List Int := [-18,-17,-16,-15,-14,-13,-4]

theorem all_seven (n : Int) (h : n ∈ indices) : Covers n := by
 simp only [indices,List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact Case18.result
 · exact Case17.result
 · exact Case16.result
 · exact Case15.result
 · exact Case14.result
 · exact Case13.result
 · exact Case4.result

def fitsBox (n R : Int) := ∀ p ∈ marks n, -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R
theorem exact_radius {n : Int} (h : n ∈ indices) (R : Int) :
    fitsBox n R ↔ 71+2*n ≤ R := by
 have hn : -18 ≤ n ∧ n ≤ -4 := by simp [indices] at h; omega
 constructor
 · intro f
   exact (f (17+2*n,71+2*n) (by simp [marks])).2.2.2
 · intro hr p hp
   simp [marks,base] at hp
   rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega
end Earlier
