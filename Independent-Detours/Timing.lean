import Family
/-! The three exact turn words, and the sharp time of synchronization. -/
namespace Sync
open Ant
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
def word : Option Bool → List Bool
 | none => [false,false,false,false,true,true,true,true]
 | some false => [false,true,true,true,true,false,false,false]
 | some true => [true,true,true,false,false,false,false,true]
def tape (B : Board) (s : Nat) :=
  (List.range 8).map fun k => (run B (s+k)).read B

theorem Ready.transfer (R : Ready o s) (a : Option Bool) (k : Nat) (hk : k < 8) :
    (run (board o a) (s+k)).read (board o a) = (sim a k).read (bits a) := by
  obtain ⟨px,_,cnt,_⟩ := R.window a k (by omega)
  have f := local_run a k hk
  rw [State.read,px,cnt _ f,R.input a _ f]
  rfl

theorem Ready.letters (R : Ready o s) (a : Option Bool) :
    tape (board o a) s = word a := by
  have h : (List.range 8).map (fun k => (sim a k).read (bits a)) = word a := by
    cases a with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  rw [← h]
  apply List.map_congr_left
  intro k hk
  exact R.transfer a k (List.mem_range.mp hk)

theorem Ready.seventh (R : Ready o s) :
    Same (board o (some true)) seed (s+7) := by
  have a := R.window (some true) 7 (by decide)
  have b := R.window none 7 (by decide)
  have c := R.transfer none 7 (by decide)
  rw [ref_board] at b c
  have f : (sim (some true) 7).p = (sim none 7).p ∧
      (sim (some true) 7).d = (sim none 7).d ∧
      (sim (some true) 7).read (bits (some true)) = (sim none 7).read (bits none) := by
    decide +kernel
  exact ⟨by rw [Here,Here,a.1,b.1,a.2.1,b.2.1,f.1,f.2.1],
    by rw [R.transfer _ _ (by decide),c,f.2.2]⟩

theorem Ready.split (R : Ready o s) :
    (run (board o (some false)) (s+7)).read (board o (some false)) ≠
    (run (board o (some true)) (s+7)).read (board o (some true)) := by
  rw [R.transfer _ 7 (by decide),R.transfer _ 7 (by decide)]
  decide +kernel

theorem same_time (a : Index) (t : Nat) (h : rejoin a ≤ t) : Same (start a) seed t := by
  by_cases g : entrance a + 8 ≤ t
  · exact after_eight a t g
  unfold rejoin at h
  have e : a.right = true := by split at h <;> first | assumption | omega
  have f : t = entrance a + 7 := by rw [e] at h; simp at h; omega
  rw [f,start,e]
  exact (ready a).seventh

def contact (a : Index) := entrance a + if a.right then 0 else 1
theorem seven (a : Index) : rejoin a = contact a + 7 := by
  simp only [rejoin,contact]
  split <;> omega

theorem first_difference (a : Index) :
    (∀ t < contact a, Same (start a) seed t) ∧
    (run (start a) (contact a)).read (start a) ≠ (run seed (contact a)).read seed := by
  have R := ready a
  constructor
  · intro t ht
    by_cases e : t < entrance a
    · have f := R.prefix (some a.right) t (by omega)
      have g := R.prefix (some a.right) (t+1) e
      change run (start a) t = _ at f
      change run (start a) (t+1) = _ at g
      have d := congrArg State.d g
      simp only [run,step,f] at d
      refine ⟨by rw [Here,Here,f],?_⟩
      rw [f]
      cases h : (run seed t).d <;> cases j : (run seed t).read (start a) <;>
        cases k : (run seed t).read seed <;> simp [h,j,k,turn] at d ⊢
    unfold contact at ht
    split at ht
    · omega
    next ne =>
      have r : a.right = false := by cases h : a.right <;> simp_all
      have p : t = entrance a + 0 := by omega
      have z := R.transfer none 0 (by decide)
      rw [ref_board] at z
      rw [p,start,r]
      exact ⟨by rw [Here,Here,Nat.add_zero,R.prefix _ _ (by omega)],
        by rw [R.transfer _ 0 (by decide),z]; decide +kernel⟩
  · rw [contact,start]
    cases e : a.right
    · have z := R.transfer none 1 (by decide)
      rw [ref_board] at z
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [R.transfer _ 1 (by decide),z]
      decide +kernel
    · have z := R.transfer none 0 (by decide)
      rw [ref_board] at z
      simp only [↓reduceIte]
      rw [R.transfer _ 0 (by decide),z]
      decide +kernel

theorem last_difference (a : Index) :
    (run (start a) (rejoin a - 1)).read (start a) ≠ (run seed (rejoin a - 1)).read seed := by
  have R := ready a
  unfold rejoin start
  cases e : a.right
  · have g : entrance a + (if false = true then 7 else 8) - 1 = entrance a + 7 := by simp
    rw [g,← R.seventh.2]
    exact R.split
  · have g : entrance a + (if true = true then 7 else 8) - 1 = entrance a + 6 := by simp
    have z := R.transfer none 6 (by decide)
    rw [ref_board] at z
    rw [g,R.transfer _ 6 (by decide),z]
    decide +kernel
end Sync
