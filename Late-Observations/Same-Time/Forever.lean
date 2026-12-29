import Window
/-! Turning one local eight-step check into permanent agreement and full coverage. -/
namespace Sync
open Ant
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {o : Pt} {s : Nat}

theorem Ready.endPose (R : Ready o s) (a : Option Bool) :
    Here (board o a) (s+8) = (add o (1,0), Dir.w) := by
  obtain ⟨h,d,_⟩ := R.window a 8 (Nat.le_refl _)
  rw [Here,h,d,(checked a).2.1,(checked a).2.2.1]

theorem Ready.outside (R : Ready o s) (a : Option Bool) (z : Pt) (hz : sub o z ∉ cells) :
    (run (board o a) (s+8)).hits z = (run seed (s+8)).hits z ∧
    color (board o a) (s+8) z = color seed (s+8) z := by
  have g := (R.window a 8 (Nat.le_refl _)).2.2.2 z hz
  have f := (R.window none 8 (Nat.le_refl _)).2.2.2 z hz
  rw [ref_board] at f
  have k := same_away o a (z:=z) (fun v => hz (fresh a v).1)
  exact ⟨g.trans f.symm,by rw [color,color,g,f,k]⟩

theorem Ready.output (R : Ready o s) (a : Option Bool) (p : Pt) (hp : p ∈ cells) :
    color (board o a) (s+8) (add o p) = finalInk a p := by
  rw [color, R.input a p hp, (R.window a 8 (Nat.le_refl _)).2.2.1 p hp]
  rfl

theorem Ready.local_check (R : Ready o s) (a : Option Bool) (p : Pt) (h : p ∈ cells) :
    let u := (run seed (s+8)).hits (add o p)
    let v := (run (board o a) (s+8)).hits (add o p)
    let l := (chart atlas (add o p)).length
    u ≤ l ∧ u < l + v ∧ l + v ≤ u + 12 ∧
      (color (board o a) (s+8) (add o p) ≠ color seed (s+8) (add o p) → u = l) := by
  have ref := (R.window none 8 (Nat.le_refl _)).2.2.1 p h
  have c := R.output none p h
  rw [ref_board] at ref c
  dsimp only
  rw [ref, (R.window a 8 (Nat.le_refl _)).2.2.1 p h, R.number p h, c, R.output a p h]
  exact of_decide_eq_true (List.all_eq_true.mp (checked a).2.2.2.1 p h)

theorem Ready.permanent (R : Ready o s) (a : Option Bool) (t : Nat) (ht : s+8 ≤ t) :
    Same (board o a) seed t ∧
    (∀ z, (run (board o a) t).hits z + (run seed (s+8)).hits z =
      (run seed t).hits z + (run (board o a) (s+8)).hits z) ∧
    (∀ z, color (board o a) t z ≠ color seed t z ↔
      color (board o a) (s+8) z ≠ color seed (s+8) z) := by
  apply lockstep
  · exact (R.endPose a).trans (R.endPose none).symm
  · intro z diff
    by_cases hz : sub o z ∈ cells
    · have f := (R.local_check a _ hz).2.2.2
      rw [add_sub] at f
      exact last_pass z _ (f diff)
    · exact False.elim (diff (R.outside a z hz).2)
  · exact ht

theorem Ready.bounds (R : Ready o s) (a : Option Bool) : Bounded (board o a) := by
  intro z
  let n := (chart atlas z).length
  let u := (run seed (s+8)).hits z
  let v := (run (board o a) (s+8)).hits z
  have bound : u < n + v ∧ n + v ≤ u + 12 := by
    by_cases hz : sub o z ∈ cells
    · have f := R.local_check a _ hz
      rw [add_sub] at f
      exact ⟨f.2.1,f.2.2.1⟩
    · have eq : v = u := (R.outside a z hz).1
      have g : 1 ≤ n ∧ n ≤ 12 := base_count z
      omega
  obtain ⟨T,e⟩ := correctness.eventually z
  refine ⟨n + v - u, by omega, by omega, max T (s+8), ?_⟩
  intro t ht
  have f : (run (board o a) t).hits z + u = (run seed t).hits z + v :=
    (R.permanent a t (by omega)).2.1 z
  have eq : (run seed t).hits z = n := e t (by omega)
  omega

theorem Ready.cover (R : Ready o s) (a : Option Bool) : Covers (board o a) :=
  bounded_covers (R.bounds a)

end Sync
