import DecoderCore
namespace Earlier.Readout

theorem shifted (f : Nat → Int) (i j : Nat) :
    tryAt (gap (fun r => f (i+r))) j = tryAt (gap f) (i+j) := by
 simp only [tryAt, gap, Nat.add_assoc]

theorem noSmall {p g h q : Int} (a : 44 < g) (b : 44 < h) :
    trial p g h q = none := by
 rw [trial,if_neg (by omega)]

theorem wide {f : Nat → Int} (h : ∀ i, 44 < gap f i) (i : Nat) :
    readTen (fun j => f (i+j)) = some (-4) := by
 have z (j : Nat) : tryAt (gap (fun r => f (i+r))) j = none := by
   rw [shifted]; exact noSmall (h _) (h _)
 have a : (List.range 9).any (fun j => gap (fun r => f (i+r)) j == 44) = false := by
   apply Bool.eq_false_iff.mpr
   rw [ne_eq,List.any_eq_true]
   rintro ⟨j,_,e⟩
   have u := h (i+j)
   have v := beq_iff_eq.mp e
   simp only [gap,Nat.add_assoc] at u v
   omega
 simp only [readTen,decode,z,pick,fallback,a,Bool.false_eq_true,if_false]

/-- Six possible offsets in the reading are enough to encounter any phase. -/
theorem scan {f : Nat → Int} {n : Int} {r : Nat} (hr : r < 6)
    (pat : ∀ i, tryAt (gap f) i = if i%6=r then some n else none)
    (i : Nat) : readTen (fun j => f (i+j)) = some n := by
 have test (j : Nat) (v : Option Int) (h :
     pick (tryAt (gap (fun r => f (i+r))) j) v ≠ some n) :
     (i+j)%6 ≠ r ∧ v ≠ some n := by
   rw [shifted,pat] at h
   split at h
   · exact False.elim (h rfl)
   · exact ⟨by assumption,h⟩
 unfold readTen decode
 apply Classical.byContradiction
 intro fail
 obtain ⟨a,h⟩ := test _ _ fail
 obtain ⟨b,h⟩ := test _ _ h
 obtain ⟨c,h⟩ := test _ _ h
 obtain ⟨d,h⟩ := test _ _ h
 obtain ⟨e,h⟩ := test _ _ h
 have z := (test _ _ h).1
 omega
end Earlier.Readout
