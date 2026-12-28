import Distinct
import Marks
namespace Ant

def Good (A : Atlas) : Prop :=
 (List.range 15).all (checks (siteTest A)) = true ∧
 stable (.const 0) (.const 0) ⟨14,1,0,0⟩ = true ∧
 ((forms A (.const 0) (.const 0) ⟨14,1,0,0⟩).any fun a => decide (a.t = Q.const 0)) = true

variable {A : Atlas} {z z' : Int}
theorem Good.localAt (g : Good A) (hz : 14 ≤ z) (p : Pt) :
    Local (seed z) (chart A z) p z :=
 global_sound (A:=A) (fun a ha => List.all_eq_true.mp g.1 a (List.mem_range.mpr ha)) hz p

theorem Good.valid (g : Good A) (hz : 14 ≤ z) : Valid (seed z) (chart A z) := by
 refine ⟨?_,fun p => (g.localAt hz p).chain,fun p => (g.localAt hz p).prev,
    fun p => (g.localAt hz p).next⟩
 let r : Args := ⟨z-14,0,by omega,by decide,0,by decide⟩
 have eq := forms_ok A g.2.1 r
 have hv : (L.mk 14 1 0 0).atP r = z := by simp [L.atP,r]; omega
 rw [L.const_ev,hv] at eq
 rw [eq]
 obtain ⟨a,ha,ht⟩ := List.any_eq_true.mp g.2.2
 refine ⟨project r a,List.mem_map_of_mem ha,?_⟩
 simp [project,of_decide_eq_true ht]

def Covers (B : Board) := ∀ p : Pt, ∃ t, (run B t).p = p
def BoundedVisits (B : Board) :=
 ∀ p : Pt, ∃ n : Nat, 1 ≤ n ∧ n ≤ 12 ∧ ∃ t, ∀ s ≥ t, (run B s).hits p = n
def Different (B C : Board) :=
 ∀ a b : Nat, ∃ j : Nat, readAt B (a+j) ≠ readAt C (b+j)

theorem Good.full (g : Good A) (hz : 14 ≤ z) : Covers (seed z) := by
 intro p
 have pos := (g.localAt hz p).size.1
 cases e : chart A z p with
 | nil => simp [e] at pos
 | cons a l => exact ⟨a.t.toNat,(g.valid hz).locate (a:=a) (by simp [e])⟩
theorem Good.bounded (g : Good A) (hz : 14 ≤ z) : BoundedVisits (seed z) := by
 intro p
 have h := (g.localAt hz p).size
 exact ⟨_,h.1,h.2,(g.valid hz).eventually p⟩

theorem Good.separate (g : Good A) (hz : 14 ≤ z) (hz' : 14 ≤ z') (ne : z ≠ z') :
    Different (seed z) (seed z') := by
 intro a b
 apply Classical.byContradiction
 intro he
 apply ne
 apply identify hz hz' (g.valid hz) (g.valid hz') (fun p => (g.localAt hz p).rays)
    (fun p => (g.localAt hz' p).rays) (a:=a) (b:=b)
 intro j
 exact Classical.byContradiction (fun h => he ⟨j,h⟩)

/-- The general family. Every integer parameter z from 14 on is allowed. -/
def Family (f : Nat → List Pt) : Prop :=
 (∀ i, (f i).length = 16 ∧ (f i).Nodup ∧
    Covers (fun p => decide (p ∈ f i)) ∧ BoundedVisits (fun p => decide (p ∈ f i))) ∧
 (∀ i j, i ≠ j → Different (fun p => decide (p ∈ f i)) (fun p => decide (p ∈ f j)))

theorem Good.family (g : Good A) (f : Nat → Int) (hf : ∀ i, 14 ≤ f i)
    (inj : ∀ i j, i ≠ j → f i ≠ f j) : Family (fun i => marks (f i)) := by
 constructor
 · intro i
   have h := sixteen _ (hf i)
   exact ⟨h.1,h.2,g.full (hf i),g.bounded (hf i)⟩
 · exact fun i j ne => g.separate (hf i) (hf j) (inj i j ne)
end Ant
