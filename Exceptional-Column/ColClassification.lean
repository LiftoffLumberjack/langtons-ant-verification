import ColCombine
import FnPartition
import CvAligned
import ColPeriod
/-!
The assembly theorem has two inputs, both discharged in Column.lean.
The finite interval is allowed to overlap the infinite tails.
-/
namespace Earlier.Column

def Middle := ∀ {y : Int}, -1028 ≤ y → y ≤ 1816 →
    ¬ Exceptional y → tail? y = false → Escapes y

theorem other_escapes (middle : Middle) (rays : AllEscape tails)
    {y : Int} (hne : ¬ Exceptional y) : Escapes y := by
 cases h : tail? y with
 | true =>
   obtain ⟨z,hz,k,hk⟩ := (tail_iff y).mp h
   rw [hk]
   exact rays _ hz k
 | false =>
   have b : ¬ (y < -1028 ∨ 1816 < y) := fun g => by
     have a := outside_tail y g
     rw [h] at a
     contradiction
   exact middle (by omega) (by omega) hne h

def IsClassified (y : Int) :=
   (Covers y ↔ y = 10 ∨ y = 22 ∨ y = 38) ∧
   (highway y ↔ y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38) ∧
   (Covers y → VisitBounds y) ∧
   (∀ P : Nat, 0 < P →
      ((∃ T, turns y T P) ↔ (y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38) ∧ 104 ∣ P))

theorem assemble (middle : Middle) (rays : AllEscape tails) (y : Int) :
    IsClassified y := by
 by_cases e : Exceptional y
 · have c := covers_cases e
   have no : ¬ highway y := fun g => missed ((highway_iff y).mpr g) c
   have n : ¬ (y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38) := by unfold Exceptional at e; omega
   refine ⟨iff_of_true c e,iff_of_false no n,fun _ => sharp_bounds e,?_⟩
   intro P hp
   exact iff_of_false (fun ⟨_,h⟩ => turns.not_cover h hp c) (fun h => n h.1)
 · have g := other_escapes middle rays e
   have n : y ≠ 10 ∧ y ≠ 22 ∧ y ≠ 38 := by unfold Exceptional at e; omega
   refine ⟨iff_of_false (missed g) e,iff_of_true ((highway_iff y).mp g) n,
           fun h => False.elim (missed g h),?_⟩
   intro P _
   rw [periods g P, and_iff_right n]

/-- This executable classifier operates on unbounded signed integers. -/
def covers? (y : Int) := decide (y = 10 ∨ y = 22 ∨ y = 38)

theorem distinct (y : Int) :
    (sites y).length = 16 ∧ ((sites y).Nodup ↔ y ≠ -4 ∧ y ≠ -1 ∧ y ≠ 6) := by
 constructor
 · rfl
 · simp [sites,extra,base,List.nodup_cons]; omega
end Earlier.Column
