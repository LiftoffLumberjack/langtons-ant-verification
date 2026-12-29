import OddExit

/-! The translated template gives every position, direction and read
after handoff, including the first 104 steps. -/
namespace Earlier.OddPatch
open OddSetup (Branch startBoard added)
open Density.Highway (fromList ray radius Certificate Matches Rays shift)
theorem exit_run {x : Int} {t : Nat} {b : Branch} {mask : List Pt} {dir : Dir}
    (hd : (run (startBoard x) t).d = dir) (ok : exitOK b dir mask)
    (colors : ∀ p : Pt, -12 ≤ front b p →
       ink (startBoard x (goAdd (run (startBoard x) t).p p))
         ((run (startBoard x) t).hits (goAdd (run (startBoard x) t).p p)) = decide (p ∈ mask)) :
    Density.Highway.Diagonal (drift b) ∧ ∀ i : Nat,
      let v := Density.Highway.run (template dir mask) i
      let u := Density.Highway.run (Density.Highway.fromList (added x ++ base)) (t+i)
      u.pos = goAdd (run (startBoard x) t).p v.pos ∧ u.heading = v.heading ∧ u.read = v.read := by
 simp only [exitOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
 obtain ⟨check,band⟩ := ok
 have bnd : Density.Highway.Bounded (template dir mask) (radius mask) :=
   ⟨(Density.Highway.fromList_bounded mask).here,(Density.Highway.fromList_bounded mask).black⟩
 have diag : Density.Highway.Diagonal (drift b) := by cases b <;> decide
 have cert := Density.Highway.check_sound bnd diag check
 have first : Matches (Rays (template dir mask) 104 (drift b)) (run (startBoard x) t).p
      (template dir mask) (Density.Highway.run (fromList (added x ++ base)) t) := by
   rw [← view_eq,← run_eq]
   constructor
   · simp [template,copyState,Fast.view,shift]
   · simp only [template,copyState,Fast.view,hd]
   · rintro _ ⟨i,hi,k,rfl⟩
     let p := ray (Density.Highway.run (template dir mask) i).pos (drift b) k
     have hp : -12 ≤ front b p := Int.le_trans (band i hi) (front_mono b _ k)
     have eq : shift p (run (startBoard x) t).p = goAdd (run (startBoard x) t).p p := by
       simp only [shift,goAdd,Int.add_comm]
     change Ant.ink (startBoard x (shift p (run (startBoard x) t).p)) ((run (startBoard x) t).hits (shift p (run (startBoard x) t).p)) = decide (p ∈ mask)
     rw [eq,← ink_eq]
     exact colors p hp
 refine ⟨diag,?_⟩
 intro i
 dsimp only
 rw [Density.Highway.run_add]
 have m := cert.compare first i
 refine ⟨?_,m.heading,m.read (cert.induction i).2⟩
 rw [m.pos]
 simp only [shift,goAdd,Int.add_comm]
end Earlier.OddPatch

#print axioms Earlier.OddPatch.exit_run
