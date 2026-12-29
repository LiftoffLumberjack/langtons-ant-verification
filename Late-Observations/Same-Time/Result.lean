import Information
/-! Main statements. A board is a function from integer pairs to Bool. -/
namespace Sync
open Ant
set_option maxHeartbeats 3000000

def boards (n : Nat) := (family n).map start

theorem many (n : Nat) :
    (boards n).length = 2*(n+1)*(n+2) ∧ (boards n).Nodup ∧
    (∀ B ∈ boards n,
      (∃ l : List Pt, l.length = 16 ∧ l.Nodup ∧ B = fun q => decide (q ∈ l)) ∧
      Covers B ∧ Bounded B ∧ ∀ t ≥ 55209 + 7592*n + 256*(n*n), Same B seed t) := by
  refine ⟨by rw [boards,List.length_map,how_many]; rfl,map_inj (family_ok n),?_⟩
  intro B h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨sites a,(sixteen a).1,(sixteen a).2,rfl⟩,full a,visit_bounds a,
    fun t ht => after_eight a t (Nat.le_trans (in_time n a ha) ht)⟩

theorem arbitrary (m : Nat) :
    ∃ (l : List Board) (T : Nat), l.length = m ∧ l.Nodup ∧
    (∀ B ∈ l, (∃ L : List Pt, L.length = 16 ∧ L.Nodup ∧ B = fun q => decide (q ∈ L)) ∧
      Covers B ∧ Bounded B) ∧
    (∀ A ∈ l, ∀ B ∈ l, ∀ t ≥ T, Same A B t) := by
  obtain ⟨c,nd,g⟩ := many m
  have enough : m ≤ (boards m).length := by
    rw [c,Nat.mul_add]; omega
  refine ⟨(boards m).take m,cutoff m,List.length_take_of_le enough,List.Pairwise.take nd,?_,?_⟩
  · intro B hb
    have f := g B (List.mem_of_mem_take hb)
    exact ⟨f.1,f.2.1,f.2.2.1⟩
  · intro A ha B hb t ht
    have f := (g A (List.mem_of_mem_take ha)).2.2.2 t ht
    have k := (g B (List.mem_of_mem_take hb)).2.2.2 t ht
    exact ⟨f.1.trans k.1.symm,f.2.trans k.2.symm⟩

theorem exact_turn_cutoff (n T : Nat) :
    (∀ A ∈ boards n, ∀ B ∈ boards n, agrees A B T) ↔ cutoff n ≤ T := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro no
    have inList (b : Bool) : start (last n b) ∈ boards n := by
      apply List.mem_map.mpr
      exact ⟨last n b,by rw [family_mem]; simp [last],rfl⟩
    have hh := g _ (inList false) _ (inList true) (entrance (last n false) + 7)
        (by rw [late_time];omega)
    exact (ready (last n false)).split hh
  · intro h A hA B hB t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
    exact ((sharp n T).mpr h a ha b hb t ht).2

theorem pairwise_eventual (a b : Index) :
    ∀ t ≥ max (rejoin a) (rejoin b), Same (start a) (start b) t := by
  intro t ht
  have f := same_time a t (by omega)
  have g := same_time b t (by omega)
  exact ⟨f.1.trans g.1.symm,f.2.trans g.2.symm⟩

theorem sharp_counts (a : Index) :
    ∃ T, ∀ t ≥ T, (run (start a) t).hits (-3,3) = 1 ∧ (run (start a) t).hits (-1,-4) = 12 := by
  have outside (z : Pt) (hz : z.2 ≤ 3) (t : Nat) (ht : entrance a + 8 ≤ t) :
      (run (start a) t).hits z = (run seed t).hits z := by
    have bound : cells.all (fun p => decide (-1 ≤ p.2)) = true := by decide
    have lo : 52 ≤ (origin a).2 := by simpa [lower,add] using high a
    have no : sub (origin a) z ∉ cells := by
      intro hc
      have k := of_decide_eq_true (List.all_eq_true.mp bound _ hc)
      simp only [sub] at k
      omega
    have eq := ((ready a).outside (some a.right) z no).1
    have g := ((ready a).permanent (some a.right) t ht).2.1 z
    rw [eq] at g
    exact Nat.add_right_cancel g
  obtain ⟨u,hu⟩ := once_attained
  obtain ⟨v,hv⟩ := sharp_attained
  refine ⟨max (entrance a+8) (max u v),fun t ht => ?_⟩
  rw [outside (-3,3) (by decide) t (by omega),outside (-1,-4) (by decide) t (by omega)]
  exact ⟨hu t (by omega),hv t (by omega)⟩

theorem example_values :
    lower ⟨2,6,false,false⟩ = (32,84) ∧ lower ⟨2,6,false,true⟩ = (33,84) ∧
    rejoin ⟨2,6,false,false⟩ = 126533 ∧ rejoin ⟨2,6,false,true⟩ = 126532 ∧
    size 21 = 1012 ∧ cutoff 21 = 327537 := by decide +kernel
end Sync
