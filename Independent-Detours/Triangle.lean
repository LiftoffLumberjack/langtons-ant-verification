import Catalogue
/-! Place k independent choices in the first n+1 rows. Use the highest row
first and start it at i = 0 so every positive prefix has a sharp cutoff. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3500000

def line : Nat → Nat → List Slot
  | 0,i => [(i,0)]
  | j+1,i => (i,j+1) :: line j (i+1)

def triangle : Nat → List Slot
  | 0 => line 0 0
  | n+1 => line (n+1) 0 ++ triangle n

def layout (k n : Nat) := (triangle n).take k
def endTime (n : Nat) := 51525 + 7336*n + 256*(n*n)
def deadline (k n : Nat) := if k = 0 then 0 else endTime n

theorem line_mem (j i : Nat) (p : Slot) :
    p ∈ line j i ↔ p.1+p.2 = i+j ∧ i ≤ p.1 := by
  rcases p with ⟨x,y⟩
  induction j generalizing i with
  | zero => simp [line]; omega
  | succ j ih =>
    rw [line,List.mem_cons,ih]
    simp only [Prod.mk.injEq]
    omega

theorem line_length (j i : Nat) : (line j i).length = j+1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [line,List.length_cons,ih]

theorem line_unique (j i : Nat) : (line j i).Nodup := by
  induction j generalizing i with
  | zero => simp [line]
  | succ j ih =>
    rw [line,List.nodup_cons,line_mem]
    exact ⟨fun h => Nat.not_succ_le_self _ h.2,ih _⟩

theorem triangle_mem (n : Nat) (p : Slot) :
    p ∈ triangle n ↔ p.1+p.2 ≤ n := by
  induction n with
  | zero => rw [triangle,line_mem]; omega
  | succ n ih => rw [triangle,List.mem_append,line_mem,ih];omega

theorem triangle_unique (n : Nat) : (triangle n).Nodup := by
  induction n with
  | zero => exact line_unique _ _
  | succ n ih =>
    rw [triangle,List.nodup_append]
    refine ⟨line_unique _ _,ih,?_⟩
    intro a ha b hb e
    subst b
    rw [line_mem] at ha
    rw [triangle_mem] at hb
    omega

theorem capacity (n : Nat) : 2*(triangle n).length = (n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,List.length_append,line_length]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih ⊢
    omega

theorem enough {k n : Nat} (room : 2*k ≤ (n+1)*(n+2)) :
    (layout k n).length = k := by
  have c := capacity n
  exact List.length_take_of_le (by omega)

theorem layout_unique (k n : Nat) : (layout k n).Nodup :=
  (triangle_unique n).sublist (List.take_sublist _ _)

theorem slowest {k : Nat} (pos : 0 < k) (n : Nat) : (0,n) ∈ layout k n := by
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_self

theorem before_end (p : Slot) (n : Nat) (mem : p ∈ triangle n) :
    finish p ≤ endTime n := by
  have h := (triangle_mem n p).mp mem
  have g := Nat.mul_le_mul h h
  unfold finish begins endTime
  omega

theorem exact_time (k n T : Nat) : allDone (layout k n) T ↔ deadline k n ≤ T := by
  by_cases z : k = 0
  · simp [z,allDone,layout,deadline]
  rw [deadline,ite_eq_right z]
  constructor
  · intro d
    have g := d _ (slowest (by omega : 0 < k) n)
    simp only [finish,begins,Nat.mul_zero,Nat.zero_add] at g
    unfold endTime
    omega
  · intro h p hp
    exact Nat.le_trans (before_end p n (List.mem_of_mem_take hp)) h

theorem sharp_time (k n T : Nat) :
    (allTurns (catalogue (layout k n)) T ↔ deadline k n ≤ T) ∧
    (allMoves (catalogue (layout k n)) T ↔ deadline k n ≤ T) := by
  have g := common_clock (layout_unique k n) T
  exact ⟨g.1.trans (exact_time k n T),g.2.trans (exact_time k n T)⟩

def level : Nat → Nat
  | 0 => 0
  | k+1 => let n := level k
           if 2*(k+1) ≤ (n+1)*(n+2) then n else n+1

theorem level_bounds (k : Nat) :
    (level k)*(level k+1) ≤ 2*k ∧ 2*k ≤ (level k+1)*(level k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [level]
    dsimp only
    split
    · omega
    · constructor
      · change (level k+1)*(level k+2) ≤ 2*(k+1)
        omega
      · simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih ⊢
        omega

theorem time_bound (k : Nat) :
    deadline k (level k) ≤ 51525 + 512*k + 7080*(level k) ∧
    51525 + 512*k + 7080*(level k) ≤ 51525 + 7592*k := by
  have h := (level_bounds k).1
  have g : level k ≤ level k * level k := by
    by_cases e : level k = 0
    · simp [e]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (level k) (show 1 ≤ level k by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold deadline endTime
  split <;> omega

end Sync.Multi
