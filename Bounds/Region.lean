import Sound
namespace Exclusion

/-- Recoloring any cells behind an avoided line cannot change the trajectory. -/
theorem invisible {h : Heading} {k : Int} {a b : State}
    (bound : ∀ i, k ≤ proj h (walk a i).pos)
    (p : b.pos = a.pos) (d : b.dir = a.dir)
    (ink : ∀ x, k ≤ proj h x → b.black.contains x = a.black.contains x) (i : Nat) :
    (walk b i).pos = (walk a i).pos ∧ (walk b i).dir = (walk a i).dir ∧
    ∀ x, k ≤ proj h x → (walk b i).black.contains x = (walk a i).black.contains x := by
 induction i with
 | zero => exact ⟨p,d,ink⟩
 | succ i ih =>
   rw [walk_succ, walk_succ]
   obtain ⟨p',d',ink'⟩ := ih
   refine ⟨?_,?_,?_⟩
   · simp only [step,p',d',ink' _ (bound i)]
   · simp only [step,p',d',ink' _ (bound i)]
   · intro x hx
     rw [step_color,step_color,p',ink' _ hx]

theorem region {a : State} {t h k} (hc : check a t h k = true) :
 ∃ r : Int, ∀ b : State, b.pos = a.pos → b.dir = a.dir →
 (∀ x, r ≤ proj h x → b.black.contains x = a.black.contains x) →
       Highway b t h ∧ ¬covers b := by
 refine ⟨min (proj h a.pos - t) k, ?_⟩
 intro b p d ink
 have eq := invisible (halfplane hc) p d ink
 constructor
 · intro i
   rw [(eq (t+i+104)).1,(eq (t+i)).1,(eq (t+i+104)).2.1,(eq (t+i)).2.1]
   exact (check_sound hc).1 i
 · apply avoids (h := h) (k := min (proj h a.pos - t) k)
   intro i
   rw [(eq i).1]
   exact halfplane hc i

def mask (s : List Pt) : List Pt → Nat
| [] => 0
| a::l => 2 * mask s l + if a ∈ s then 1 else 0

theorem mask_bound (s l : List Pt) : mask s l < 2 ^ l.length := by
 induction l with
 | nil => simp [mask]
 | cons a l ih =>
   simp only [mask,List.length_cons,Nat.pow_succ]
   split <;> omega

theorem mask_spec (s l : List Pt) (p : Pt) :
  p ∈ picked l (mask s l) ↔ p ∈ l ∧ p ∈ s := by
 induction l with
 | nil => simp [picked]
 | cons a l ih =>
   simp only [mask,picked]
   by_cases z : a ∈ s
   · rw [if_pos z, if_pos (by omega : (2*mask s l+1)%2 = 1),
         show (2*mask s l+1)/2 = mask s l by omega]
     simp only [List.mem_cons,ih]
     by_cases b : p = a
     · subst p; simp [z]
     · simp [b]
   · rw [if_neg z,if_neg (by omega : (2*mask s l+0)%2 ≠ 1),
         show (2*mask s l+0)/2 = mask s l by omega]
     simp only [List.mem_cons,ih]
     by_cases b : p = a
     · subst p; simp [z]
     · simp [b]

def Proper (s : List Pt) : Prop :=
  (∀ p, p ∈ s → p ∈ W) ∧ ∃ q, q ∈ W ∧ q ∉ s

theorem proper_idx {s : List Pt} (h : Proper s) : mask s W < 8191 := by
 have hi := mask_bound s W
 have hn : 2 ^ W.length = (8192 : Nat) := by decide
 rw [hn] at hi
 apply Decidable.byContradiction; intro hf
 have eq : mask s W = 8191 := by omega
 have hw : picked W 8191 = W := by decide
 obtain ⟨q,hq,hq'⟩ := h.2
 have a := mask_spec s W q
 rw [eq,hw] at a
 exact hq' ((a.mp hq).2)

theorem matchesMask {s : List Pt} (h : Proper s) (x : Pt) :
 (initial s).black.contains x = (initialMask (mask s W)).black.contains x := by
 simp only [initial,initialMask,Std.HashSet.contains_ofList]
 apply Bool.eq_iff_iff.mpr
 simp only [List.contains_iff_mem,mask_spec]
 exact ⟨fun a => ⟨h.1 x a,a⟩,fun a => a.2⟩

/-- A geometric exclusion, also valid for arbitrary finite edits to one side. -/
def Excludes (s : List Pt) : Prop :=
 ∃ (t : Nat) (h : Heading) (r : Int), ∀ b : List Pt,
   (∀ p, r ≤ proj h p → (p ∈ b ↔ p ∈ s)) →
   Highway (initial b) t h ∧ ¬covers (initial b)

theorem use_check {s : List Pt} {r : Nat} (h : Proper s) (hc : checked (mask s W) r = true) :
 Excludes s := by
 unfold checked at hc
 obtain ⟨k,hk⟩ := region hc
 refine ⟨104 * (r / 40000),decode r,k,?_⟩
 intro b hb
 apply hk (initial b) rfl rfl
 intro p hp
 rw [← matchesMask h p]
 simp only [initial, Std.HashSet.contains_ofList]
 apply Bool.eq_iff_iff.mpr
 simp only [List.contains_iff_mem]
 exact hb p hp

theorem Excludes.itself {s : List Pt} (h : Excludes s) : ¬ covers (initial s) := by
 obtain ⟨t,d,r,h⟩ := h
 exact (h s (fun _ _ => Iff.rfl)).2

end Exclusion
