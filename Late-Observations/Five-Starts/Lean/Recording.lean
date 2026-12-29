import Observation

/-!
A decoder on an ordinary list of raw turns in temporal order. The program
is told neither the board nor the time at which recording began. It checks
every possible start, allowing overlaps. An incomplete final word does not
count as an occurrence. False represents R and true represents L.
-/
namespace Earlier.Readout
set_option maxHeartbeats 3000000

def wordAt (a : Array Bool) (i : Nat) : List Bool → Bool
 | [] => true
 | b::bs => decide (a[i]?.getD false = b) && wordAt a (i+1) bs

/-- Scan forward from a given position, returning the array size on failure. -/
def seek (a : Array Bool) : Nat → Nat → Nat
 | 0, _ => a.size
 | fuel+1, i =>
   if i+8 ≤ a.size then
     if wordAt a i Mark.letters then i else seek a fuel (i+1)
   else a.size

def offsets (a : Array Bool) : Nat → Nat
 | 0 => seek a a.size 0
 | j+1 => seek a a.size (offsets a j+1)

/-- Executable decoder. An answer is guaranteed only on sufficiently late
recordings of a covered board, once ten complete word starts are visible. -/
def identifyTurns (tape : List Bool) : Option Int :=
 let a := tape.toArray
 let r := offsets a
 if r 9 + 8 ≤ a.size then readTen (fun i => (r i : Int)) else none

def Captured (n : Int) (cut : Nat) (a : Array Bool) : Prop :=
 ∀ i : Nat, i < a.size →
   a[i]?.getD false = (run (seed n) (cut+i)).read (seed n)

/-- Mathematical input to the correctness theorem. Only identifyTurns
is needed to decode an external recording. -/
def record (n : Int) (cut len : Nat) : List Bool :=
 List.ofFn fun i : Fin len => (run (seed n) (cut+i.val)).read (seed n)

variable {n : Int} {cut : Nat} {a : Array Bool} {s : Nat → Nat}

theorem record_captured (n : Int) (cut len : Nat) :
    Captured n cut (record n cut len).toArray := by
 intro i hi
 rw [Array.getElem?_eq_getElem hi]
 simp [record]

private theorem wordAt_ok (h : Captured n cut a) (bs : List Bool) (i : Nat)
    (fit : i+bs.length ≤ a.size) :
    wordAt a i bs = Mark.matchesAt (seed n) (cut+i) bs := by
 induction bs generalizing i with
 | nil => rfl
 | cons b bs ih =>
   simp only [List.length_cons] at fit
   rw [wordAt,Mark.matchesAt,h i (by omega),ih (i+1) (by omega),Nat.add_assoc]

private theorem seek_ok (h : Captured n cut a) {t : Nat}
    (fit : t+8 ≤ cut+a.size) (hit : Mark.flag n t = true)
    (fuel i : Nat) (start : cut+i ≤ t) (enough : t < cut+i+fuel)
    (between : ∀ u, cut+i ≤ u → u < t → Mark.flag n u = false) :
    cut + seek a fuel i = t := by
 induction fuel generalizing i with
 | zero => omega
 | succ fuel ih =>
   have fits : i+8 ≤ a.size := by omega
   have eq : wordAt a i Mark.letters = Mark.flag n (cut+i) :=
     wordAt_ok h _ i fits
   rw [seek, if_pos fits, eq]
   by_cases e : cut+i = t
   · rw [e,hit,if_pos rfl]
     exact e
   rw [between _ (Nat.le_refl _) (by omega),if_neg (by decide)]
   exact ih (i+1) (by omega) (by omega) (fun u hu => between u (by omega))

private theorem ten_mono (obs : FirstTen n cut s) {i j : Nat}
    (le : i ≤ j) (hj : j ≤ 9) : s i ≤ s j := by
 induction j with
 | zero => rw [show i = 0 by omega]; omega
 | succ j ih =>
   by_cases h : i = j+1
   · rw [h]; omega
   have x := ih (by omega) (by omega)
   have y := (obs.2.2.2 j (by omega)).1
   omega

theorem offsets_ok (h : Captured n cut a) (obs : FirstTen n cut s)
    (fit : s 9 + 8 ≤ cut+a.size) :
    ∀ i : Nat, i ≤ 9 → cut + offsets a i = s i := by
 intro i
 induction i with
 | zero =>
   intro hi
   rw [offsets]
   have := ten_mono obs hi (Nat.le_refl _)
   exact seek_ok h (by omega) (obs.2.2.1 _ hi) _ _ (by simpa using obs.1)
     (by omega) (by simpa using obs.2.1)
 | succ i ih =>
   intro hi
   have e := ih (by omega)
   obtain ⟨up,empty⟩ := obs.2.2.2 i (by omega)
   have := ten_mono obs hi (Nat.le_refl _)
   rw [offsets]
   exact seek_ok h (by omega) (obs.2.2.1 _ hi) _ _ (by omega)
     (by omega) (fun u hu => empty _ (by omega))

/-- Relabeling the first ten hit times by a common shift cannot change the answer. -/
theorem shift_invariant {r s : Nat → Int} {c : Int}
    (eq : ∀ i, i ≤ 9 → c + r i = s i) : readTen r = readTen s := by
 apply decode_congr
 intro i hi
 unfold gap
 have := eq i (by omega)
 have := eq (i+1) (by omega)
 omega

theorem tape_agrees (tape : List Bool) (h : Captured n cut tape.toArray)
    (obs : FirstTen n cut s) (fit : s 9 + 8 ≤ cut+tape.length) :
    identifyTurns tape = readTen (fun i => (s i : Int)) := by
 have eq := offsets_ok h obs (by simpa using fit)
 have e := eq 9 (by decide)
 unfold identifyTurns
 dsimp only
 rw [if_pos (by simp only [List.size_toArray]; omega)]
 apply shift_invariant (c:=(cut : Int))
 intro i hi
 have := eq i hi
 omega

/-- Ten complete occurrences suffice. The required number of raw turns
depends on the recording cut. Any additional recorded turns are harmless. -/
theorem tape_correct (sol : Solved n) :
    ∃ N : Nat, ∀ cut ≥ N, (∃ s, FirstTen n cut s) ∧
      ∀ s, FirstTen n cut s → ∀ tape : List Bool,
        Captured n cut tape.toArray → s 9 + 8 ≤ cut+tape.length →
          identifyTurns tape = some n := by
 obtain ⟨N,g⟩ := ten_correct sol
 refine ⟨N,?_⟩
 intro c hc
 obtain ⟨ex,ok⟩ := g c hc
 exact ⟨ex,fun s hs tape a b => (tape_agrees tape a hs b).trans (ok s hs)⟩

/-- No absolute time, schedule, or board index is supplied to the decoder. -/
theorem recording_correct (sol : Solved n) :
    ∃ N : Nat, ∀ cut ≥ N, ∃ L : Nat, ∀ len ≥ L,
      identifyTurns (record n cut len) = some n := by
 obtain ⟨N,g⟩ := tape_correct sol
 refine ⟨N,?_⟩
 intro c hc
 obtain ⟨⟨s,hs⟩,ok⟩ := g c hc
 refine ⟨s 9+8-c,?_⟩
 intro len hlen
 apply ok s hs _ (record_captured _ _ _)
 simp only [record,List.length_ofFn]
 omega

end Earlier.Readout
#print axioms Earlier.Readout.tape_correct
#print axioms Earlier.Readout.recording_correct
