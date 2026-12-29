import Nonnegative
import Observation

/-!
Three consecutive gaps cannot suffice for every late cut. On boards
0 and 2, the gap after the final start of a batch and the next two gaps
agree at the same batch number, however large that number is.
This obstruction is specific to the gaps alone.
-/
namespace Earlier.Readout
set_option maxHeartbeats 4000000

def threeGaps (s : Nat → Nat) : Int × Int × Int :=
  ((s 1 : Int) - s 0, (s 2 : Int) - s 1, (s 3 : Int) - s 2)

private theorem step_growth {f : Nat → Int} (inc : ∀ i, f i < f (i+1))
    {i j : Nat} (h : i ≤ j) : f i + j ≤ f j + i := by
  induction j with
  | zero => rw [show i = 0 by omega]; omega
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; omega
    have u := ih (by omega)
    have v := inc j
    omega

/-- Begin the cut exactly at the final start within a batch. -/
private theorem at_fifth {n : Int} {f : Nat → Int} (e : Enumerates n f) (N : Nat) :
    ∃ B : Nat, ∀ l ≥ B, ∃ s : Nat → Nat, N ≤ s 0 ∧ FirstTen n (s 0) s ∧
      ∀ j : Nat, (s j : Int) = f (6*l+5+j) := by
  obtain ⟨inc,M,exactAt⟩ := e
  refine ⟨N+M+(f 0).natAbs,?_⟩
  intro l hl
  let s := fun j : Nat => (f (6*l+5+j)).toNat
  have ge (j : Nat) : (N:Int)+M ≤ f (6*l+5+j) := by
    have := step_growth inc (Nat.zero_le (6*l+5+j))
    omega
  have eq (j : Nat) : (s j : Int) = f (6*l+5+j) :=
    Int.toNat_of_nonneg (by have := ge j; omega)
  have bound (j : Nat) : N + M ≤ s j := by have := eq j; have := ge j; omega
  refine ⟨s,by have := bound 0;omega,⟨Nat.le_refl _,by intros;omega,?_,?_⟩,eq⟩
  · intro j _
    exact (exactAt _ (by have := bound j;omega)).mpr ⟨6*l+5+j,(eq j).symm⟩
  · intro j _
    have a := eq j
    have b := eq (j+1)
    rw [←Nat.add_assoc] at b
    have c := inc (6*l+5+j)
    refine ⟨by omega,?_⟩
    intro t ht lt
    cases u : Mark.flag n t with
    | false => rfl
    | true =>
      obtain ⟨k,hk⟩ := (exactAt _ (by have := bound j;omega)).mp u
      by_cases q : k ≤ 6*l+5+j
      · have := step_growth inc q
        omega
      have := step_growth inc (show 6*l+5+j+1 ≤ k by omega)
      omega

private def common (k : Int) : Int × Int × Int :=
  (256*k+712, 128*(k+1)+134, 64*(k+1)+161)

private theorem phase_five {z : Int} {s : Nat → Nat} {l : Nat}
    (eq : ∀ j : Nat, (s j : Int) = series (evenBatch z) 2100 (6*l+5+j)) :
    threeGaps s = common (2100+(l:Int)) := by
  let k := 2100+(l:Int)
  have a : (s 0 : Int) = (evenBatch z k).f := by
    rw [eq,series,show (6*l+5+0)/6 = l by omega,show (6*l+5+0)%6 = 5 by omega];rfl
  have b (i : Nat) (hi : i ≤ 2) :
      (s (i+1) : Int) = (evenBatch z (k+1)).nth i := by
    rw [eq,series,show (6*l+5+(i+1))%6=i by omega,
        show 2100 + (((6*l+5+(i+1))/6:Nat):Int) = k+1 by unfold k;omega]
  change threeGaps s = common k
  unfold threeGaps
  rw [a,b 0 (by decide),b 1 (by decide),b 2 (by decide)]
  simp only [common,evenBatch,Six.nth,Ant.Mark.time,Int.mul_add,Int.add_mul,
    Int.mul_one,Int.one_mul,Prod.mk.injEq]
  omega

private theorem pair_stream (j : Nat) (hj : j = 0 ∨ j = 2) :
    ∃ z : Int, Enumerates (j:Int) (series (evenBatch z) 2100) := by
  obtain ⟨z,o,hz,he,law⟩ := late_positive j
  unfold Ant.param at he
  cases o
  · simp only [Bool.false_eq_true,if_false] at he
    omega
  · simp only [if_true] at he
    have zu : z ≤ 11 := by omega
    refine ⟨z,enumerate (law 2100 (by omega)) ?_ ?_⟩
    · intro k t
      simp [evenBatch,Six.mem,Ant.Mark.times,or_assoc,or_left_comm,or_comm]
    · intro k hk
      simp only [Six.positive,intervals,evenBatch,Ant.Mark.time,
        Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
      omega

/-- Arbitrarily late, genuine observations with identical first three gaps. -/
theorem collision (N : Nat) :
    ∃ s r : Nat → Nat, N ≤ s 0 ∧ N ≤ r 0 ∧
      FirstTen 0 (s 0) s ∧ FirstTen 2 (r 0) r ∧ threeGaps s = threeGaps r := by
  obtain ⟨z,hz⟩ := pair_stream 0 (Or.inl rfl)
  obtain ⟨w,hw⟩ := pair_stream 2 (Or.inr rfl)
  obtain ⟨a,ha⟩ := at_fifth hz N
  obtain ⟨b,hb⟩ := at_fifth hw N
  obtain ⟨s,us,hs,es⟩ := ha (a+b) (by omega)
  obtain ⟨r,ur,hr,er⟩ := hb (a+b) (by omega)
  exact ⟨s,r,us,ur,hs,hr,(phase_five es).trans (phase_five er).symm⟩

/-- Even allowing a separate threshold for each board, no rule relying
only on the first three gaps at an arbitrary late cut always succeeds. -/
theorem no_three :
    ¬ ∃ D : (Int × Int × Int) → Option Int,
      ∀ n : Int, Mark.domain n → ∃ N : Nat, ∀ cut ≥ N, ∀ s,
        FirstTen n cut s → D (threeGaps s) = some n := by
  rintro ⟨D,h⟩
  obtain ⟨a,ha⟩ := h 0 (Or.inr (by decide))
  obtain ⟨b,hb⟩ := h 2 (Or.inr (by decide))
  obtain ⟨s,r,us,ur,hs,hr,e⟩ := collision (a+b)
  have u := ha _ (by omega) s hs
  have v := hb _ (by omega) r hr
  rw [e,v] at u
  contradiction

end Earlier.Readout
#print axioms Earlier.Readout.no_three
