import Proof
namespace Exclusion

/-- A 104-step sample suffices when it stays in the matched half-plane. -/
theorem extend {h k a} (hs : stays h k a 104 = true)
    (hs0 : MatchOn h k a (walk a 104)) (i : Nat) :
    MatchOn h k (walk a i) (walk a (i+104)) ∧ k ≤ proj h (walk a i).pos := by
 induction i using Nat.strongRecOn with
 | ind i ih =>
   constructor
   · cases i with
     | zero => exact hs0
     | succ j =>
       have hj := ih j (by omega)
       rw [show j+1+104 = (j+104)+1 by omega, walk_succ, walk_succ]
       exact next hj.1 hj.2
   · by_cases hi : i < 104
     · exact stays_ok hs hi
     · have hp := ih (i-104) (by omega)
       have hp' := hp.1.pos
       rw [Nat.sub_add_cancel (by omega : 104 ≤ i)] at hp'
       rw [hp', proj_move]
       have := hp.2
       omega

def Highway (a : State) (t : Nat) (h : Heading) : Prop :=
 ∀ i, (walk a (t+i+104)).pos = move h (walk a (t+i)).pos ∧
        (walk a (t+i+104)).dir = (walk a (t+i)).dir

theorem check_sound {a t h k} (hc : check a t h k = true) :
    Highway a t h ∧ ∀ i, k ≤ proj h (walk a (t+i)).pos := by
 simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
 have hm : MatchOn h k (walk a t) (walk (walk a t) 104) :=
   ⟨hc.1.1.1, hc.1.1.2, planes hc.2⟩
 constructor
 · intro i
   have z := (extend hc.1.2 hm i).1
   rw [Nat.add_assoc, walk_add a t, walk_add a t]
   exact ⟨z.pos,z.dir⟩
 · intro i
   rw [walk_add]
   exact (extend hc.1.2 hm i).2

/-- Just one unit of change in either diagonal coordinate per step. -/
theorem distance (h : Heading) (a : State) (t : Nat) :
 proj h a.pos - t ≤ proj h (walk a t).pos := by
 induction t with
 | zero => simp
 | succ t ih =>
   rw [walk_succ]
   have aux (u : State) : proj h u.pos - 1 ≤ proj h (step u).pos := by
     simp only [step]
     cases h <;> cases turn u.dir (u.black.contains u.pos) <;> simp [proj,go] <;> omega
   have haux := aux (walk a t)
   omega

/-- In fact an entire backward half-plane is never read. -/
theorem halfplane {a t h k} (hc : check a t h k = true) :
    ∀ i, min (proj h a.pos - t) k ≤ proj h (walk a i).pos := by
 intro i
 by_cases e : i < t
 · have := distance h a i
   omega
 · have q := (check_sound hc).2 (i-t)
   rw [Nat.add_sub_cancel' (by omega : t ≤ i)] at q
   omega

theorem avoids {h : Heading} {k : Int} {a : State}
 (hk : ∀ i, k ≤ proj h (walk a i).pos) : ¬covers a := by
 intro hc
 have ex : ∃ p : Pt, proj h p < k := by
   cases h with
   | ne | se => exact ⟨(k-1,0),by simp [proj] <;> omega⟩
   | nw | sw => exact ⟨(1-k,0),by simp [proj] <;> omega⟩
 obtain ⟨p,hp⟩ := ex
 obtain ⟨i,hi⟩ := hc p
 have hki := hk i
 rw [hi] at hki
 omega

theorem not_cover {a t h k} (hc : check a t h k = true) : ¬covers a :=
 avoids (halfplane hc)

end Exclusion
