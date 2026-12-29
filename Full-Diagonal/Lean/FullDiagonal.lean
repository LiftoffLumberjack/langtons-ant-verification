import OddAll
import OddExact
import TurnPeriod
/-!
Full integer diagonal. Every assertion uses the horizontal coordinate x
of the first of the three additional marks. The functions first and
direction have meaning only on noncovering boards.
-/
namespace Earlier.FullDiagonal
open Diagonal (atX)
set_option maxHeartbeats 4000000

def covers (x : Int) : Prop :=
 ∀ p : Pt, ∃ t : Nat, (run (atX x) t).p = p

def first (x : Int) : Int :=
 if x%2=0 then Diagonal.first ((x-12)/2) else (OddTiming.answer x).1

def direction (x : Int) : Pt :=
 if x%2=0 then Diagonal.direction ((x-12)/2) else (OddTiming.answer x).2

theorem even_eq (x : Int) (he : x%2=0) :
 (OddSetup.added x ++ base = marks ((x-12)/2)) ∧ (atX x = seed ((x-12)/2)) := by
 let n := (x-12)/2
 have h : OddSetup.added x ++ base = marks n := by
   unfold OddSetup.added marks
   rw [show 12+2*n=x by unfold n;omega,show 13+2*n=x+1 by unfold n;omega,
       show 17+2*n=x+5 by unfold n;omega,show 66+2*n=x+54 by unfold n;omega,
       show 68+2*n=x+56 by unfold n;omega,show 71+2*n=x+59 by unfold n;omega]
 refine ⟨h,?_⟩
 funext p
 change decide (p ∈ OddSetup.added x ++ base) = decide (p ∈ marks n)
 rw [h]

theorem as_index (x : Int) (he : x%2=0) : covers x ↔ Diagonal.coversPlane ((x-12)/2) := by
 unfold covers Diagonal.coversPlane
 rw [(even_eq x he).2]

theorem timing (x : Int) (e : ¬covers x) :
    OddTiming.Exact x (first x) (direction x) := by
 by_cases he : x%2=0
 · obtain ⟨hm,hb⟩ := even_eq x he
   have loss := mt (as_index x he).mpr e
   have k := Diagonal.first_exact loss
   simp only [OddTiming.Exact,OddTiming.byShift,OddTiming.byTurns,OddTiming.initial,first,direction,
     he,if_true,hm,hb]
   exact k
 · simp only [first,direction,he,if_false]
   exact (OddTiming.solve x (by omega)).1

theorem periods (x : Int) (T P : Nat) (hp : 0 < P) :
    OddTiming.turns x T P ↔ ¬covers x ∧ first x ≤ (T:Int) ∧ 104 ∣ P := by
 by_cases he : x%2=0
 · rw [as_index _ he]
   unfold OddTiming.turns
   rw [(even_eq x he).2]
   simp only [first,he,if_true]
   exact Diagonal.periods _ T P hp
 · have e : ¬covers x := OddSetup.missed (OddSetup.odd_escape x (by omega))
   exact (OddTiming.periods (timing x e) T P hp).trans (and_iff_right e).symm

theorem fastest (x : Int) (e : ¬covers x) :
    20480 ≤ first x ∧ (first x = 20480 ↔ x = -38) := by
 unfold first
 split
 next he =>
   have ⟨lower,equal⟩ := Diagonal.earliest (mt (as_index x he).mpr e)
   exact ⟨lower,by omega⟩
 next he =>
   have lo := (OddTiming.solve x (by omega)).2.1
   omega

theorem full (x : Int) :
    OddSetup.Combined x ∧
    (¬covers x → OddTiming.Exact x (first x) (direction x) ∧
       20480 ≤ first x ∧ (first x = 20480 ↔ x = -38)) ∧
    (∀ T P : Nat, 0 < P →
      (OddTiming.turns x T P ↔ ¬covers x ∧ first x ≤ (T:Int) ∧ 104 ∣ P)) :=
 ⟨OddSetup.complete x,fun e => ⟨timing x e,fastest x e⟩,periods x⟩

/-- Beyond x=11 a unit translation always changes the outcome. -/
theorem alternate (x : Int) (h : 12 ≤ x) : covers x ↔ ¬ covers (x+1) := by
 unfold covers
 rw [OddSetup.coverage,OddSetup.coverage]
 omega
end Earlier.FullDiagonal
#check Earlier.FullDiagonal.full
#print axioms Earlier.FullDiagonal.full
#print axioms Earlier.FullDiagonal.alternate
