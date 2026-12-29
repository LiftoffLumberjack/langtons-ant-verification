import Agreement
/-!
At adjacent anchors in the alternating regime the first different
turn has an exact quadratic time. No fixed initial observation length
can distinguish coverage from escape on this family.
-/
namespace Earlier.Agreement
open Diagonal (atX)
open FullDiagonal (covers)
set_option maxHeartbeats 4000000

def read (x : Int) (t : Nat) := (run (atX x) t).read (atX x)

theorem base_color (x : Int) (hx : 11 ≤ x) (t : Nat) (ht : (t:Int) < start x) :
    atX x (run Thirteen.seed t).p = Thirteen.seed (run Thirteen.seed t).p := by
 let p := (run Thirteen.seed t).p
 have h : p ∉ OddSetup.added x := (exact_contact x hx).2.1 t ht
 change decide (p ∈ OddSetup.added x ++ base) = decide (p ∈ base)
 simp only [List.mem_append,h,false_or]

theorem prefix_eq (x : Int) (hx : 11 ≤ x) (t : Nat) (ht : (t:Int) ≤ start x) :
    run (atX x) t = run Thirteen.seed t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [run,run,ih (by omega)]
   unfold step State.read
   rw [base_color x hx t (by omega)]

theorem ten (x : Int) (he : x%2=0) :
    start (x-1) = start x + 10 := by
 unfold start linear constantTerm
 simp only [he,if_true,show (x-1)%2 ≠ 0 by omega,if_false]
 split <;> split <;>
   simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_assoc] <;> omega

theorem later (x : Int) (he : x%2=0) (hx : 12 ≤ x) (y : Int)
    (hn : y = x-1 ∨ y = x+1) : start x < start y := by
 rcases hn with rfl|rfl
 · rw [ten x he];omega
 · unfold start linear constantTerm
   simp only [he,if_true,show (x+1)%2 ≠ 0 by omega,if_false]
   split <;> split <;>
     simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.mul_assoc] <;> omega

private theorem opposite (k : Nat) : ink true k ≠ ink false k := by
 induction k with
 | zero => decide
 | succ k ih =>
   intro eq
   apply ih
   have e := congrArg Bool.not eq
   simpa only [ink,Bool.not_not] using e

theorem first_difference (x y : Int) (hx : 12 ≤ x) (he : x%2=0)
    (hn : y=x-1 ∨ y=x+1) :
    covers x ∧ OddSetup.Escapes y ∧
    (∀ t : Nat, (t:Int) ≤ start x → run (atX x) t = run (atX y) t) ∧
    (∀ t : Nat, (t:Int) < start x → read x t = read y t) ∧
    read x (start x).toNat ≠ read y (start x).toNat := by
 have hy : 11 ≤ y := by omega
 have ax : 11 ≤ x := by omega
 have gt := later x he hx y hn
 have co := exact_contact x ax
 have eq : ((start x).toNat:Int) = start x := Int.toNat_of_nonneg co.1
 refine ⟨(OddSetup.coverage x).mpr ⟨he,Or.inl hx⟩,OddSetup.odd_escape y (by omega),?_,?_,?_⟩
 · intro t ht
   rw [prefix_eq x ax _ ht,prefix_eq y hy _ (by omega)]
 · intro t ht
   unfold read
   rw [prefix_eq x ax _ (by omega),prefix_eq y hy _ (by omega)]
   unfold State.read
   rw [base_color x ax t ht,base_color y hy t (by omega)]
 · unfold read
   rw [prefix_eq x ax _ (by omega),prefix_eq y hy _ (by omega)]
   have black : atX x (x,x+54) = true := by simp [atX]
   have white : atX y (x,x+54) = false := by
     simp [atX,base]
     omega
   unfold State.read
   rw [co.2.2.1,black,white]
   exact opposite _

def initialTurns (n : Nat) (x : Int) : Fin n → Bool := fun i => read x i.val

theorem arbitrary_delay (n : Nat) :
    ∃ x : Int, (n:Int) < x ∧ covers x ∧ OddSetup.Escapes (x+1) ∧
      initialTurns n x = initialTurns n (x+1) := by
 let x := 12+2*(n:Int)
 have hx : 12 ≤ x := by unfold x;omega
 have he : x%2=0 := by unfold x;omega
 have nn : 0 ≤ x*x := Int.mul_nonneg (by omega) (by omega)
 have big : (n:Int) < start x := by
   simp only [start,linear,constantTerm,he,if_true]
   have bn : (n:Int) < x := by unfold x;omega
   split <;> omega
 have f := first_difference x (x+1) hx he (Or.inr rfl)
 refine ⟨x,by unfold x;omega,f.1,f.2.1,?_⟩
 funext i
 exact f.2.2.2.1 i.val (by omega)

theorem no_fixed_recording (n : Nat) :
    ¬ ∃ judge : (Fin n → Bool) → Bool,
        ∀ x : Int, (judge (initialTurns n x) = true ↔ covers x) := by
 rintro ⟨judge,h⟩
 obtain ⟨x,_,a,b,eq⟩ := arbitrary_delay n
 have hx := (h x).mpr a
 rw [eq] at hx
 exact OddSetup.missed b ((h (x+1)).mp hx)

theorem million :
    covers 1000000 ∧ OddSetup.Escapes 1000001 ∧
    (∀ t : Nat, t < 16001826051720 → read 1000000 t = read 1000001 t) ∧
    read 1000000 16001826051720 ≠ read 1000001 16001826051720 := by
 have f := first_difference 1000000 1000001 (by decide) (by decide) (by decide)
 have v : start 1000000 = 16001826051720 := by decide
 rw [v] at f
 refine ⟨f.1,f.2.1,fun t ht => f.2.2.2.1 _ (by omega),?_⟩
 exact f.2.2.2.2

end Earlier.Agreement
#check Earlier.Agreement.first_difference
#check Earlier.Agreement.no_fixed_recording
#check Earlier.Agreement.million
#print axioms Earlier.Agreement.first_difference
#print axioms Earlier.Agreement.no_fixed_recording
#print axioms Earlier.Agreement.million
