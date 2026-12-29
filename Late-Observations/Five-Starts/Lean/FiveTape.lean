import Recording
/-!
Recover the board and absolute cut from a finite recording. The arithmetic
decoder D is supplied four consecutive differences, never the actual time.
It recovers the board and the absolute time of the first word. Subtracting
the length of the recording before that word yields the original cut.
-/
namespace Earlier.Readout
set_option maxHeartbeats 3000000

def SolvedFive (n : Int) (D : Int → Int → Int → Int → Option (Int × Int)) : Prop :=
 ∃ f : Nat → Int, Enumerates n f ∧ ∀ i : Nat,
    D (gap f i) (gap f (i+1)) (gap f (i+2)) (gap f (i+3)) = some (n,f i)

/-- Decode a finite list of turns. False is R and true is L. -/
def locate (D : Int → Int → Int → Int → Option (Int × Int)) (tape : List Bool) :
    Option (Int × Int) :=
 let a := tape.toArray
 let r := offsets a
 if r 4 + 8 ≤ a.size then
   match D ((r 1 : Int)-r 0) ((r 2 : Int)-r 1) ((r 3 : Int)-r 2) ((r 4 : Int)-r 3) with
   | some (n,time) => some (n,time-r 0)
   | none => none
 else none

variable {D : Int → Int → Int → Int → Option (Int × Int)}
/-- Exactly the first five starts of RLRLRRLL at or after cut.
Entries of s beyond index 4 are irrelevant. Consecutive starts can
overlap, since every intermediate move is checked. -/
def FirstFive (n : Int) (cut : Nat) (s : Nat → Nat) : Prop :=
  cut ≤ s 0 ∧
  (∀ t, cut ≤ t → t < s 0 → Mark.flag n t = false) ∧
  (∀ i, i ≤ 4 → Mark.flag n (s i) = true) ∧
  (∀ i, i < 4 → s i < s (i+1) ∧
    ∀ t, s i < t → t < s (i+1) → Mark.flag n t = false)

variable {n : Int} {f : Nat → Int} {cut : Nat}

theorem firstFive_unique {s r : Nat → Nat} (a : FirstFive n cut s) (b : FirstFive n cut r) :
    ∀ i, i ≤ 4 → s i = r i := by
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

private theorem growthFive (inc : ∀ i, f i < f (i+1)) {i j : Nat} (h : i ≤ j) :
    f i + j ≤ f j + i := by
 induction j with
 | zero => rw [show i = 0 by omega]; omega
 | succ j ih =>
   by_cases e : i = j+1
   · rw [e]; omega
   have u := ih (by omega)
   have v := inc j
   omega

private theorem first_index_five (inc : ∀ i, f i < f (i+1)) (cut : Nat) :
    ∃ i : Nat, (cut : Int) ≤ f i ∧ ∀ k, k < i → f k < (cut : Int) := by
 suffices ∀ j : Nat, (cut : Int) ≤ f j →
     ∃ i : Nat, (cut : Int) ≤ f i ∧ ∀ k, k < i → f k < (cut : Int) by
   let j := cut + (f 0).natAbs
   apply this j
   have u := growthFive inc (Nat.zero_le j)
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
   have := growthFive inc (show k ≤ j by omega)
   omega

private theorem observeFive (inc : ∀ i, f i < f (i+1))
    (exactAt : ∀ t ≥ cut, Mark.flag n t = true ↔ ∃ k, f k = (t : Int)) :
    ∃ i s, FirstFive n cut s ∧ ∀ j : Nat, (s j : Int) = f (i+j) := by
 obtain ⟨i,lo,before⟩ := first_index_five inc cut
 let s := fun j : Nat => (f (i+j)).toNat
 have tl (j : Nat) : (cut : Int) ≤ f (i+j) := by
   have := growthFive inc (Nat.le_add_right i j)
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
     have x := growthFive inc (show i ≤ k by omega)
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
     · have := growthFive inc h
       omega
     have := growthFive inc (show i+j+1 ≤ k by omega)
     omega


/-- The gap tuple recovers the board and first absolute word start. -/
theorem five_times (sol : SolvedFive n D) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstFive n cut s) ∧
      ∀ s, FirstFive n cut s →
        D ((s 1:Int)-s 0) ((s 2:Int)-s 1) ((s 3:Int)-s 2) ((s 4:Int)-s 3) = some (n,(s 0:Int)) := by
 obtain ⟨f,⟨inc,N,exactAt⟩,dec⟩ := sol
 refine ⟨N,?_⟩
 intro cut hc
 obtain ⟨i,r,hr,eq⟩ := observeFive (n:=n) (cut:=cut) inc
   (fun t ht => exactAt t (Nat.le_trans hc ht))
 refine ⟨⟨r,hr⟩,?_⟩
 intro s hs
 have u (j : Nat) (h : j ≤ 4) : (s j : Int) = f (i+j) := by
    rw [firstFive_unique hs hr j h,eq]
 rw [u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide)]
 exact dec i

variable {a : Array Bool} {s : Nat → Nat}
private theorem wordAt_five (h : Captured n cut a) (bs : List Bool) (i : Nat)
    (fit : i+bs.length ≤ a.size) :
    wordAt a i bs = Mark.matchesAt (seed n) (cut+i) bs := by
 induction bs generalizing i with
 | nil => rfl
 | cons b bs ih =>
   simp only [List.length_cons] at fit
   rw [wordAt,Mark.matchesAt,h i (by omega),ih (i+1) (by omega),Nat.add_assoc]

private theorem seek_five (h : Captured n cut a) {t : Nat}
    (fit : t+8 ≤ cut+a.size) (hit : Mark.flag n t = true)
    (fuel i : Nat) (start : cut+i ≤ t) (enough : t < cut+i+fuel)
    (between : ∀ u, cut+i ≤ u → u < t → Mark.flag n u = false) :
    cut + seek a fuel i = t := by
 induction fuel generalizing i with
 | zero => omega
 | succ fuel ih =>
   have fits : i+8 ≤ a.size := by omega
   have eq : wordAt a i Mark.letters = Mark.flag n (cut+i) :=
     wordAt_five h _ i fits
   rw [seek, if_pos fits, eq]
   by_cases e : cut+i = t
   · rw [e,hit,if_pos rfl]
     exact e
   rw [between _ (Nat.le_refl _) (by omega),if_neg (by decide)]
   exact ih (i+1) (by omega) (by omega) (fun u hu => between u (by omega))

private theorem five_mono (obs : FirstFive n cut s) {i j : Nat}
    (le : i ≤ j) (hj : j ≤ 4) : s i ≤ s j := by
 induction j with
 | zero => rw [show i = 0 by omega]; omega
 | succ j ih =>
   by_cases h : i = j+1
   · rw [h]; omega
   have x := ih (by omega) (by omega)
   have y := (obs.2.2.2 j (by omega)).1
   omega

theorem offsetsFive_ok (h : Captured n cut a) (obs : FirstFive n cut s)
    (fit : s 4 + 8 ≤ cut+a.size) :
    ∀ i : Nat, i ≤ 4 → cut + offsets a i = s i := by
 intro i
 induction i with
 | zero =>
   intro hi
   rw [offsets]
   have := five_mono obs hi (Nat.le_refl _)
   exact seek_five h (by omega) (obs.2.2.1 _ hi) _ _ (by simpa using obs.1)
     (by omega) (by simpa using obs.2.1)
 | succ i ih =>
   intro hi
   have e := ih (by omega)
   obtain ⟨up,empty⟩ := obs.2.2.2 i (by omega)
   have := five_mono obs hi (Nat.le_refl _)
   rw [offsets]
   exact seek_five h (by omega) (obs.2.2.1 _ hi) _ _ (by omega)
     (by omega) (fun u hu => empty _ (by omega))


/-- Once the fifth word is fully visible, all remaining turns are immaterial. -/
theorem five_tape (sol : SolvedFive n D) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstFive n cut s) ∧
      ∀ s, FirstFive n cut s → ∀ tape : List Bool,
        Captured n cut tape.toArray → s 4 + 8 ≤ cut+tape.length →
          locate D tape = some (n,(cut:Int)) := by
 obtain ⟨N,g⟩ := five_times sol
 refine ⟨N,?_⟩
 intro c hc
 obtain ⟨ex,ok⟩ := g c hc
 refine ⟨ex,?_⟩
 intro s hs tape h fit
 let r := offsets tape.toArray
 have e := offsetsFive_ok h hs (by simpa using fit)
 have z : c + r 0 = s 0 := e 0 (by decide)
 have l : c + r 4 = s 4 := e 4 (by decide)
 have gap_eq (j : Nat) (hj : j < 4) :
      (r (j+1) : Int)-r j = (s (j+1) : Int)-s j := by
    have p : c + r j = s j := e j (by omega)
    have q : c + r (j+1) = s (j+1) := e _ (by omega)
    omega
 change (if r 4 + 8 ≤ tape.toArray.size then
    match D ((r 1:Int)-r 0) ((r 2:Int)-r 1) ((r 3:Int)-r 2) ((r 4:Int)-r 3) with
    | some (m,u) => some (m,u-r 0)
    | none => none
   else none) = _
 rw [if_pos (by simp only [List.size_toArray]; omega)]
 have ga := gap_eq 0 (by decide)
 have gb := gap_eq 1 (by decide)
 have gc := gap_eq 2 (by decide)
 have gd := gap_eq 3 (by decide)
 simp only [Nat.reduceAdd] at ga gb gc gd
 rw [ga,gb,gc,gd,ok s hs]
 change some (n,(s 0:Int)-r 0) = _
 rw [show (s 0:Int)-r 0 = (c:Int) by omega]

/-- With a sufficiently late start, a finite prefix identifies both the
board and the absolute cut. The necessary length can depend on that cut. -/
theorem five_recording (sol : SolvedFive n D) :
    ∃ N : Nat, ∀ cut ≥ N, ∃ L : Nat, ∀ len ≥ L,
      locate D (record n cut len) = some (n,(cut:Int)) := by
 obtain ⟨N,g⟩ := five_tape sol
 refine ⟨N,?_⟩
 intro c hc
 obtain ⟨⟨s,hs⟩,ok⟩ := g c hc
 refine ⟨s 4+8-c,?_⟩
 intro len hlen
 apply ok s hs _ (record_captured _ _ _)
 simp only [record,List.length_ofFn]
 omega

end Earlier.Readout
#print axioms Earlier.Readout.five_times
#print axioms Earlier.Readout.five_tape
#print axioms Earlier.Readout.five_recording
