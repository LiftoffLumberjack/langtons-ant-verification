import OddSetup
import OddExit

/-!
For any proposed onset the finite checker requires a complete ray certificate
starting at that step and a pair of unequal reads one step earlier, 104 moves
apart. Together they characterize all valid cuts for the position and turns.
-/
namespace Earlier.OddTiming
open Density.Highway (HighwayFrom fromList Echo Diagonal)
open Diagonal (atX)
open OddSetup (added Branch)

def delay (b : Branch) (m : Nat) : Int :=
 match b with
 | .neA => 69417 + 660*(m:Int)
 | .neB => 55349 + 500*(m:Int)
 | .swA => 259309 + 2712*(m:Int)
 | .swB => 82385 + 752*(m:Int)

abbrev Entry := Nat × Pt
def test (x : Int) (e : Entry) : Bool :=
 let p := Sprint.drive (e.1-1) (Sprint.init (added x ++ base))
 decide (0 < e.1) &&
 decide ((Sprint.state p).read ≠ (Sprint.state (Sprint.drive 104 p)).read) &&
 Sprint.verifyAt (Sprint.next p) (128+x.natAbs) e.2

def initial (x : Int) := fromList (added x ++ base)

def byTurns (x : Int) (T : Nat) : Prop :=
 ∀ t : Nat, T ≤ t → (run (atX x) t).read (atX x) = (run (atX x) (t+104)).read (atX x)

def byShift (x : Int) (T : Nat) (d : Pt) : Prop :=
 Diagonal d ∧ ∀ t, T ≤ t → Echo d (Density.Highway.run (initial x) t) (Density.Highway.run (initial x) (t+104))

theorem translateRead (x : Int) (t : Nat) :
    (Density.Highway.run (initial x) t).read = (run (atX x) t).read (atX x) := by
 rw [initial,← OddPatch.view_eq,← run_eq]
 exact (read_eq (atX x) (run (atX x) t)).symm

theorem turns_of_highway {x : Int} {T : Nat} (h : HighwayFrom (initial x) T) : byTurns x T := by
 obtain ⟨d,_,g⟩ := h
 intro t ht
 rw [← translateRead,← translateRead]
 exact (g t ht).color.symm

theorem exact_test {x : Int} {e : Entry} (ok : test x e) :
    0 < e.1 ∧ byShift x e.1 e.2 ∧
    ¬byTurns x (e.1-1) := by
 simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨hp,miss⟩,cert⟩ := ok
 have e1 : (e.1-1).succ=e.1 := by omega
 have aux := Sprint.at_sound cert
 rw [Sprint.next_eq,Sprint.drive_eq,Sprint.init_eq,← Density.Highway.run,e1] at aux
 refine ⟨hp,⟨aux.1,?_⟩,?_⟩
 · intro t ht
   obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
   unfold initial
   rw [Nat.add_assoc,Density.Highway.run_add _ e.1 u,Density.Highway.run_add _ e.1 (u+104)]
   exact aux.2.repeats u
 · intro wrong
   apply miss
   have eq := wrong (e.1-1) (Nat.le_refl _)
   rw [← translateRead,← translateRead,initial,Density.Highway.run_add _ (e.1-1) 104] at eq
   rw [Sprint.drive_eq 104,Sprint.drive_eq,Sprint.init_eq]
   exact eq

theorem onset_test {x : Int} {e : Entry} (ok : test x e) (T : Nat) :
    (HighwayFrom (initial x) T ↔ e.1 ≤ T) ∧ (byTurns x T ↔ e.1 ≤ T) := by
 obtain ⟨h,⟨d,g⟩,fail⟩ := exact_test ok
 have upper (le : e.1 ≤ T) : HighwayFrom (initial x) T :=
    ⟨e.2,d,fun t ht => g _ (Nat.le_trans le ht)⟩
 have lower (b : byTurns x T) : e.1 ≤ T := by
    by_cases u : e.1 ≤ T
    · exact u
    · exact False.elim (fail (fun t ht => b t (by omega)))
 exact ⟨⟨fun q => lower (turns_of_highway q),upper⟩,⟨lower,fun q => turns_of_highway (upper q)⟩⟩

theorem onset_of_mismatch {x : Int} {t : Nat} (hw : HighwayFrom (initial x) (t+1))
    (diff : (run (atX x) t).read (atX x) ≠ (run (atX x) (t+104)).read (atX x)) (T : Nat) :
    (HighwayFrom (initial x) T ↔ t+1 ≤ T) ∧ (byTurns x T ↔ t+1 ≤ T) := by
 have lower (b : byTurns x T) : t+1 ≤ T := by
   by_cases h : T ≤ t
   · exact (diff (b t h)).elim
   · omega
 have upper (le : t+1 ≤ T) : HighwayFrom (initial x) T := by
   obtain ⟨d,diag,c⟩ := hw
   exact ⟨d,diag,fun s hs => c _ (Nat.le_trans le hs)⟩
 exact ⟨⟨fun q => lower (turns_of_highway q),upper⟩,⟨lower,fun q => turns_of_highway (upper q)⟩⟩

def Exact (x t : Int) (d : Pt) :=
  0 < t ∧ byShift x t.toNat d ∧
    ∀ T : Nat, (HighwayFrom (initial x) T ↔ t ≤ (T:Int)) ∧
                (byTurns x T ↔ t ≤ (T:Int))

theorem entry_exact {x : Int} {e : Entry} (ok : test x e) :
    Exact x (e.1:Int) e.2 := by
  obtain ⟨hp,g,_⟩ := exact_test ok
  refine ⟨by omega, g, ?_⟩
  intro T
  simpa only [Int.ofNat_le] using onset_test ok T

end Earlier.OddTiming
#print axioms Earlier.OddTiming.entry_exact
#print axioms Earlier.OddTiming.onset_of_mismatch
