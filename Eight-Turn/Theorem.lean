import Distinct
import Marks
namespace Ant
set_option maxHeartbeats 2500000

def Covers (B : Board) := ∀ p : Pt, ∃ t, (run B t).p = p
def BoundedVisits (B : Board) :=
 ∀ p : Pt, ∃ n : Nat, 1 ≤ n ∧ n ≤ 12 ∧ ∃ t, ∀ s ≥ t, (run B s).hits p = n
def Different (B C : Board) :=
 ∀ a b : Nat, ∃ j : Nat, readAt B (a+j) ≠ readAt C (b+j)
def Family (f : Nat → List Pt) : Prop :=
 (∀ i, (f i).length = 16 ∧ (f i).Nodup ∧
    Covers (fun p => decide (p ∈ f i)) ∧ BoundedVisits (fun p => decide (p ∈ f i))) ∧
 (∀ i j, i ≠ j → Different (fun p => decide (p ∈ f i)) (fun p => decide (p ∈ f j)))

/-- A single space parameter allows comparison across the two tables. -/
def Certified (w : Int) : Prop :=
 ∃ F : Chart, Valid (seed w) F ∧ ∀ p, Local (seed w) F p w

def Good (A : Atlas) (d : Int) : Prop :=
 (List.range 15).all (checks (siteTest A d)) = true ∧ starts A = true

def five (f : L → Bool) := f (.const 10) && f (.const 11) && f (.const 12) &&
 f (.const 13) && f ⟨14,1,0,0⟩

theorem five_cases {f : L → Bool} {z : Int} (h : five f) (hz : 10 ≤ z) :
    ∃ v : L, ∃ r : Args, f v ∧ v.atP r = z := by
 simp only [five,Bool.and_eq_true] at h
 let a : Args := ⟨0,0,by decide,by decide,0,by decide⟩
 by_cases big : 14 ≤ z
 · exact ⟨⟨14,1,0,0⟩,⟨z-14,0,by omega,by decide,0,by decide⟩,h.2,by simp [L.atP]; omega⟩
 have e : z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 := by omega
 rcases e with rfl|rfl|rfl|rfl
 · exact ⟨_,a,h.1.1.1.1,by simp⟩
 · exact ⟨_,a,h.1.1.1.2,by simp⟩
 · exact ⟨_,a,h.1.1.2,by simp⟩
 · exact ⟨_,a,h.1.2,by simp⟩

variable {A : Atlas} {d z w w' : Int}
theorem Good.localAt (g : Good A d) (hz : 10 ≤ z) (p : Pt) :
    Local (seed (4*z+d)) (chart A z) p (4*z+d) :=
 global_sound (A:=A) (d:=d) (fun a ha => List.all_eq_true.mp g.1 a (List.mem_range.mpr ha)) hz p

theorem Good.valid (g : Good A d) (hz : 10 ≤ z) : Valid (seed (4*z+d)) (chart A z) := by
 refine ⟨?_,fun p => (g.localAt hz p).chain,fun p => (g.localAt hz p).prev,
    fun p => (g.localAt hz p).next⟩
 obtain ⟨v,r,h,hv⟩ := five_cases (f:=startTest A) g.2 hz
 simp only [startTest,Bool.and_eq_true] at h
 have eq := forms_ok A h.1 r
 rw [L.const_ev,hv] at eq
 rw [eq]
 obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp h.2
 refine ⟨project r a,List.mem_map_of_mem ha,?_⟩
 simp [project,of_decide_eq_true ht]

theorem Good.certified (g : Good A d) (hz : 10 ≤ z) : Certified (4*z+d) :=
 ⟨_,g.valid hz,g.localAt hz⟩

theorem Certified.full (g : Certified w) : Covers (seed w) := by
 obtain ⟨F,h,l⟩ := g
 intro p
 have pos := (l p).size.1
 cases e : F p with
 | nil => simp [e] at pos
 | cons a tail => exact ⟨a.t.toNat,h.locate (a:=a) (by simp [e])⟩

theorem Certified.bounded (g : Certified w) : BoundedVisits (seed w) := by
 obtain ⟨F,h,l⟩ := g
 intro p
 exact ⟨_,(l p).size.1,(l p).size.2,h.eventually p⟩

theorem Certified.unique (g : Certified w) (k : Certified w') (hw : 38 ≤ w) (hw' : 38 ≤ w')
    {a b : Nat} (same : Same (seed w) (seed w') a b) : w = w' := by
 obtain ⟨_,h,l⟩ := g
 obtain ⟨_,h',l'⟩ := k
 exact identify hw hw' h h' (fun p => (l p).rays) (fun p => (l' p).rays) same

theorem Certified.separate (g : Certified w) (k : Certified w') (hw : 38 ≤ w)
    (hw' : 38 ≤ w') (ne : w ≠ w') : Different (seed w) (seed w') := by
 intro a b
 apply Classical.byContradiction
 intro he
 apply ne
 apply g.unique k hw hw' (a:=a) (b:=b)
 intro j
 exact Classical.byContradiction (fun h => he ⟨j,h⟩)

theorem family_of_certificates (f : Nat → Int) (hf : ∀ i, 38 ≤ f i)
    (cert : ∀ i, Certified (f i)) (inj : ∀ i j, i ≠ j → f i ≠ f j) :
    Family (fun i => marks (f i)) := by
 constructor
 · intro i
   have h := sixteen _ (hf i)
   exact ⟨h.1,h.2,(cert i).full,(cert i).bounded⟩
 · exact fun i j ne => (cert i).separate (cert j) (hf i) (hf j) (inj i j ne)
end Ant
