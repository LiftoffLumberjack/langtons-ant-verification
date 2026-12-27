import Region
namespace Exclusion
open Heading

/-- The common agreement set is the union of two diagonal strips. -/
def guarded (p : Pt) : Prop :=
  (p.1+p.2).natAbs ≤ 94016 ∨ (p.1-p.2).natAbs ≤ 94016

/-- The diagonal transverse to the highway. -/
def cross : Heading → Heading
| ne | sw => se
| nw | se => ne

theorem unchanged (h : Heading) (p : Pt) :
 proj (cross h) (move h p) = proj (cross h) p := by
 cases h <;> simp only [cross,move,proj] <;> omega

theorem distance_upper (h : Heading) (a : State) (t : Nat) :
 proj h (walk a t).pos ≤ proj h a.pos + t := by
 induction t with
 | zero => simp
 | succ t ih =>
   rw [walk_succ]
   have aux (u : State) : proj h (step u).pos ≤ proj h u.pos + 1 := by
     simp only [step]
     cases h <;> cases turn u.dir (u.black.contains u.pos) <;> simp [proj,go] <;> omega
   have haux := aux (walk a t)
   omega

theorem in_strip {a : State} {t : Nat} {h : Heading}
  (hp : a.pos = (0,0)) (hw : Highway a t h) (ht : t ≤ 93912) (j : Nat) :
  (proj (cross h) (walk a j).pos).natAbs ≤ 94016 := by
 induction j using Nat.strongRecOn with
 | ind j ih =>
   by_cases hj : j < t+104
   · have z : proj (cross h) a.pos = 0 := by rw [hp]; cases h <;> rfl
     have hi := distance_upper (cross h) a j
     have lo := distance (cross h) a j
     omega
   · let i := j-t-104
     have eq : j = t+i+104 := by unfold i; omega
     have smaller : t+i < j := by omega
     rw [eq,(hw i).1,unchanged]
     exact ih (t+i) smaller

theorem avoids_outside {a : State} {t : Nat} {h : Heading}
  (hp : a.pos = (0,0)) (hw : Highway a t h) (ht : t ≤ 93912) (j : Nat) :
 guarded (walk a j).pos := by
 have := in_strip hp hw ht j
 cases h <;> simp only [cross,proj,guarded] at * <;> omega

/-- Agreement on the two infinite strips suffices for identical trajectories. -/
theorem agreement {a b : State} {t : Nat} {h : Heading}
  (hp : a.pos = (0,0)) (hw : Highway a t h) (ht : t ≤ 93912)
  (p : b.pos = a.pos) (d : b.dir = a.dir)
  (ink : ∀ x, guarded x → b.black.contains x = a.black.contains x) (i : Nat) :
  (walk b i).pos = (walk a i).pos ∧ (walk b i).dir = (walk a i).dir ∧
  ∀ x, guarded x → (walk b i).black.contains x = (walk a i).black.contains x := by
 induction i with
 | zero => exact ⟨p,d,ink⟩
 | succ i ih =>
   rw [walk_succ, walk_succ]
   have hb := avoids_outside hp hw ht i
   obtain ⟨p',d',ink'⟩ := ih
   refine ⟨?_,?_,?_⟩
   · simp only [step,p',d',ink' _ hb]
   · simp only [step,p',d',ink' _ hb]
   · intro x hx
     rw [step_color,step_color,p',ink' _ hx]

theorem strips {s b : List Pt} {r : Nat} (h : Proper s)
  (hc : checked (mask s W) r = true) (ht : 104 * (r / 40000) ≤ 93912)
  (hg : ∀ p, guarded p → (p ∈ b ↔ p ∈ s)) :
  Highway (initial b) (104 * (r / 40000)) (decode r) ∧ ¬covers (initial b) := by
 unfold checked at hc
 have hw := (check_sound hc).1
 have hi (p : Pt) (hp : guarded p) :
   (initial b).black.contains p = (initialMask (mask s W)).black.contains p := by
   rw [← matchesMask h p]
   simp only [initial, Std.HashSet.contains_ofList]
   apply Bool.eq_iff_iff.mpr
   simp only [List.contains_iff_mem]
   exact hg p hp
 have eq := agreement (b := initial b) rfl hw ht rfl rfl hi
 constructor
 · intro i
   rw [(eq _).1,(eq _).1,(eq _).2.1,(eq _).2.1]
   exact hw i
 · intro cover
   apply not_cover hc
   intro p
   obtain ⟨i,he⟩ := cover p
   exact ⟨i, (eq i).1.symm.trans he⟩

end Exclusion
