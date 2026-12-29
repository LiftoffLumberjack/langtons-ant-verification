import Timing
/-! A triangular array with four choices per entry and a sharp common clock. -/
namespace Sync
open Ant
set_option maxHeartbeats 3000000

def block (i j : Nat) : List Index :=
  [⟨i,j,false,false⟩,⟨i,j,false,true⟩,⟨i,j,true,false⟩,⟨i,j,true,true⟩]
def rowAt : Nat → Nat → List Index
  | 0,j => block 0 j
  | i+1,j => block (i+1) j ++ rowAt i (j+1)
def family : Nat → List Index
  | 0 => rowAt 0 0
  | n+1 => rowAt (n+1) 0 ++ family n
def size (n : Nat) := 2*(n+1)*(n+2)
def cutoff (n : Nat) := 55209 + 7592*n + 256*(n*n)
def common (l : List Index) (T : Nat) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ t ≥ T, Same (start a) (start b) t

theorem block_ok (i j : Nat) : (block i j).Nodup := by simp [block]
theorem block_mem (i j : Nat) (a : Index) : a ∈ block i j ↔ a.i = i ∧ a.j = j := by
  rcases a with ⟨u,v,b,c⟩
  cases b <;> cases c <;> simp [block]

theorem row_mem (i j : Nat) (a : Index) :
    a ∈ rowAt i j ↔ a.i+a.j = i+j ∧ a.i ≤ i := by
  induction i generalizing j with
  | zero => rw [rowAt,block_mem]; omega
  | succ i ih => rw [rowAt,List.mem_append,block_mem,ih]; omega

theorem row_ok (i j : Nat) : (rowAt i j).Nodup := by
  induction i generalizing j with
  | zero => exact block_ok _ _
  | succ i ih =>
    rw [rowAt,List.nodup_append]
    refine ⟨block_ok _ _,ih _,?_⟩
    intro a h b g e
    subst b
    rw [block_mem] at h
    rw [row_mem] at g
    omega

theorem row_length (i j : Nat) : (rowAt i j).length = 4*(i+1) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [rowAt,List.length_append,ih,show (block (i+1) j).length = 4 from rfl]; omega

theorem family_mem (n : Nat) (a : Index) : a ∈ family n ↔ a.i+a.j ≤ n := by
  induction n with
  | zero => rw [family,row_mem]; omega
  | succ n ih => rw [family,List.mem_append,row_mem,ih]; omega

theorem family_ok (n : Nat) : (family n).Nodup := by
  induction n with
  | zero => exact row_ok _ _
  | succ n ih =>
    rw [family,List.nodup_append]
    refine ⟨row_ok _ _,ih,?_⟩
    intro a h b g e
    subst b
    rw [row_mem] at h
    rw [family_mem] at g
    omega

theorem how_many (n : Nat) : (family n).length = size n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [family,List.length_append,row_length,ih]
    simp only [size,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem map_inj {l : List Index} (h : l.Nodup) : (l.map start).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro ha
    obtain ⟨b,hb,g⟩ := List.mem_map.mp ha
    exact h.1 ((inj g) ▸ hb)

theorem fits_box (n : Nat) (a : Index) (h : a ∈ family n) (q : Pt) (hq : q ∈ sites a) :
    -9 ≤ q.1 ∧ q.1 ≤ 28+4*(n:Int) ∧ -8 ≤ q.2 ∧ q.2 ≤ 55+4*(n:Int) := by
  rw [family_mem] at h
  rw [site_list] at hq
  simp only [List.mem_cons] at hq
  have hh : 24 ≤ (lower a).1 ∧ (lower a).1 ≤ 27+4*(n:Int) ∧
      52 ≤ (lower a).2 ∧ (lower a).2 ≤ 54+4*(n:Int) := by
    rw [coords]; simp only
    split <;> split <;> omega
  rcases hq with rfl | rfl | rfl | hm
  · omega
  · simp only [add]; omega
  · simp only [add]; omega
  · have bounds : marks.all (fun p => decide (-9 ≤ p.1 ∧ p.1 ≤ 4 ∧ -8 ≤ p.2 ∧ p.2 ≤ 9)) := by decide
    have g := List.all_eq_true.mp bounds _ hm
    simp only [decide_eq_true_eq] at g
    omega

theorem entrance_formula (a : Index) : entrance a =
    (if a.phase then 55201 + 7560*a.i + 7592*a.j else 51517 + 7304*a.i + 7336*a.j) +
    256*((a.i+a.j)*(a.i+a.j)) := by
  have e : (entrance a : Int) = (clock a.phase).atP (args a) := clock_nat _ _
  cases h : a.phase <;> rw [h] at e <;>
    simp only [clock,Q.atP,args,Bool.false_eq_true,↓reduceIte] at e ⊢ <;>
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm a.j a.i] <;>
    omega

theorem in_time (n : Nat) (a : Index) (h : a ∈ family n) :
    entrance a + 8 ≤ cutoff n := by
  rw [family_mem] at h
  have hsq := Nat.mul_le_mul h h
  rw [entrance_formula,cutoff]
  split <;> omega

theorem common_up (n : Nat) : common (family n) (cutoff n) := by
  intro a ha b hb t ht
  have f := after_eight a t (Nat.le_trans (in_time n a ha) ht)
  have g := after_eight b t (Nat.le_trans (in_time n b hb) ht)
  exact ⟨f.1.trans g.1.symm,f.2.trans g.2.symm⟩

def last (n : Nat) (b : Bool) : Index := ⟨0,n,true,b⟩

theorem late_time (n : Nat) : entrance (last n false) + 7 = cutoff n - 1 := by
  rw [entrance_formula]; simp [last,cutoff,Nat.add_assoc] <;> omega

theorem sharp (n T : Nat) : common (family n) T ↔ cutoff n ≤ T := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    have hm (b : Bool) : last n b ∈ family n := by rw [family_mem]; simp [last]
    have hh := h _ (hm false) _ (hm true) _ (show T ≤ entrance (last n false) + 7 by
      rw [late_time]; omega)
    exact (ready (last n false)).split hh.2
  · intro h a ha b hb t ht
    exact common_up n a ha b hb t (Nat.le_trans h ht)

theorem no_global_cut (T : Nat) : ¬ ∀ a b t, T ≤ t → Same (start a) (start b) t := by
  intro g
  have h := (sharp T T).mp (fun a _ b _ t ht => g a b t ht)
  unfold cutoff at h
  omega

end Sync
