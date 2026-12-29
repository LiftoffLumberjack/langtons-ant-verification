import DecoderCore

/-!
A cut can be made at any sufficiently late move. Observation starts at
the cut, not at a prescribed phase. Only the first ten occurrence times
at or after the cut are used. All times are measured before a read.
-/
namespace Earlier.Readout
set_option maxHeartbeats 3000000

/-- Exactly the first ten starts of RLRLRRLL at or after cut.
Entries of s beyond index 9 are irrelevant. Consecutive starts can
overlap, since every intermediate move is checked. -/
def FirstTen (n : Int) (cut : Nat) (s : Nat → Nat) : Prop :=
  cut ≤ s 0 ∧
  (∀ t, cut ≤ t → t < s 0 → Mark.flag n t = false) ∧
  (∀ i, i ≤ 9 → Mark.flag n (s i) = true) ∧
  (∀ i, i < 9 → s i < s (i+1) ∧
    ∀ t, s i < t → t < s (i+1) → Mark.flag n t = false)

variable {n : Int} {f : Nat → Int} {cut : Nat}

theorem firstTen_unique {s r : Nat → Nat} (a : FirstTen n cut s) (b : FirstTen n cut r) :
    ∀ i, i ≤ 9 → s i = r i := by
 intro i
 induction i with
 | zero =>
   intro hi
   rcases Nat.lt_trichotomy (s 0) (r 0) with h|h|h
   · exact Bool.noConfusion ((a.2.2.1 0 hi).symm.trans (b.2.1 _ a.1 h))
   · exact h
   · exact Bool.noConfusion ((b.2.2.1 0 hi).symm.trans (a.2.1 _ b.1 h))
 | succ i ih =>
   intro hi
   have eq := ih (by omega)
   obtain ⟨u,v⟩ := a.2.2.2 i (by omega)
   obtain ⟨w,z⟩ := b.2.2.2 i (by omega)
   rcases Nat.lt_trichotomy (s (i+1)) (r (i+1)) with h|h|h
   · exact Bool.noConfusion ((a.2.2.1 _ hi).symm.trans (z _ (by omega) h))
   · exact h
   · exact Bool.noConfusion ((b.2.2.1 _ hi).symm.trans (v _ (by omega) h))

private theorem growth (inc : ∀ i, f i < f (i+1)) {i j : Nat} (h : i ≤ j) :
    f i + j ≤ f j + i := by
 induction j with
 | zero => rw [show i = 0 by omega]; omega
 | succ j ih =>
   by_cases e : i = j+1
   · rw [e]; omega
   have u := ih (by omega)
   have v := inc j
   omega

private theorem first_index (inc : ∀ i, f i < f (i+1)) (cut : Nat) :
    ∃ i : Nat, (cut : Int) ≤ f i ∧ ∀ k, k < i → f k < (cut : Int) := by
 suffices ∀ j : Nat, (cut : Int) ≤ f j →
     ∃ i : Nat, (cut : Int) ≤ f i ∧ ∀ k, k < i → f k < (cut : Int) by
   let j := cut + (f 0).natAbs
   apply this j
   have u := growth inc (Nat.zero_le j)
   unfold j at *
   omega
 intro j
 induction j with
 | zero =>
   intro h
   exact ⟨0,h,by intro k hk; omega⟩
 | succ j ih =>
   intro h
   by_cases e : (cut : Int) ≤ f j
   · exact ih e
   refine ⟨j+1,h,?_⟩
   intro k hk
   have := growth inc (show k ≤ j by omega)
   omega

private theorem observe (inc : ∀ i, f i < f (i+1))
    (exactAt : ∀ t ≥ cut, Mark.flag n t = true ↔ ∃ k, f k = (t : Int)) :
    ∃ i s, FirstTen n cut s ∧ ∀ j : Nat, (s j : Int) = f (i+j) := by
 obtain ⟨i,lo,before⟩ := first_index inc cut
 let s := fun j : Nat => (f (i+j)).toNat
 have tl (j : Nat) : (cut : Int) ≤ f (i+j) := by
   have := growth inc (Nat.le_add_right i j)
   omega
 have eq (j : Nat) : (s j : Int) = f (i+j) :=
   Int.toNat_of_nonneg (by have := tl j; omega)
 have lower (j : Nat) : cut ≤ s j := by have := eq j; have := tl j; omega
 refine ⟨i,s,⟨lower 0,?_,?_,?_⟩,eq⟩
 · intro t ht lt
   cases e : Mark.flag n t with
   | false => rfl
   | true =>
     obtain ⟨k,hk⟩ := (exactAt _ ht).mp e
     by_cases h : k < i
     · have := before k h
       omega
     have x := growth inc (show i ≤ k by omega)
     have y := eq 0
     rw [Nat.add_zero] at y
     omega
 · intro j _
   exact (exactAt _ (lower j)).mpr ⟨i+j,(eq j).symm⟩
 · intro j _
   have a := eq j
   have b := eq (j+1)
   rw [←Nat.add_assoc] at b
   have c := inc (i+j)
   refine ⟨by omega,?_⟩
   intro t ht lt
   cases e : Mark.flag n t with
   | false => rfl
   | true =>
     obtain ⟨k,hk⟩ := (exactAt _ (Nat.le_trans (lower j) (Nat.le_of_lt ht))).mp e
     by_cases h : k ≤ i+j
     · have := growth inc h
       omega
     have := growth inc (show i+j+1 ≤ k by omega)
     omega

/-- The observation may begin at any sufficiently late cut. There is
no assumption of a start exactly at the cut or a bound on waiting time. -/
theorem ten_correct (sol : Solved n) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstTen n cut s) ∧
      ∀ s, FirstTen n cut s → readTen (fun i => (s i : Int)) = some n := by
 obtain ⟨f,⟨inc,N,exactAt⟩,dec⟩ := sol
 refine ⟨N,?_⟩
 intro cut hc
 obtain ⟨i,r,hr,eq⟩ := observe (n:=n) (cut:=cut) inc
   (fun t ht => exactAt t (Nat.le_trans hc ht))
 refine ⟨⟨r,hr⟩,?_⟩
 intro s hs
 apply Eq.trans _ (dec i)
 apply readTen_congr
 intro j hj
 have u := firstTen_unique hs hr j hj
 exact (congrArg Int.ofNat u).trans (eq j)

end Earlier.Readout
#print axioms Earlier.Readout.ten_correct
