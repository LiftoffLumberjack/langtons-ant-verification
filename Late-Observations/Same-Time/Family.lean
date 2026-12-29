import Region
/-! Indexing the collection by distinct three-square additions. -/
namespace Sync
open Ant
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Index where
  i : Nat
  j : Nat
  phase : Bool
  right : Bool
  deriving DecidableEq, Repr

def args (a : Index) : Args := ⟨a.i, a.j, by omega, by omega⟩
def origin (a : Index) : Pt := anchor a.phase (args a)
def lower (a : Index) : Pt := add (origin a) (if a.right then 1 else 0, 0)
def sites (a : Index) := marksAt (origin a) (some a.right)
def start (a : Index) : Board := board (origin a) (some a.right)
def entrance (a : Index) := ((clock a.phase).atP (args a)).toNat
def rejoin (a : Index) := entrance a + if a.right then 7 else 8
theorem ready (a : Index) : Ready (origin a) (entrance a) := region _ _

theorem coords (a : Index) :
    lower a = (24+4*(a.i : Int)+(if a.phase then 2 else 0)+(if a.right then 1 else 0),
               52+4*(a.i : Int)+4*(a.j : Int)+(if a.phase then 2 else 0)) := by
  cases a with
  | mk i j b c => cases b <;> cases c <;>
      simp [lower,add,origin,anchor,args,left,low,L.atP] <;> omega

theorem site_list (a : Index) : sites a =
    lower a :: add (lower a) (0,1) :: add (lower a) (1,1) :: marks := by
  cases a with
  | mk i j b c => cases c <;> simp [sites,marksAt,shape,lower,add,Int.add_assoc]

theorem high (a : Index) : 52 ≤ (lower a).2 := by
  rw [coords]
  simp only
  split <;> omega

theorem marks_low (p : Pt) (hp : p ∈ marks) : p.2 ≤ 9 := by
  have h : marks.all (fun z => decide (z.2 ≤ 9)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ hp)

theorem sixteen (a : Index) : (sites a).length = 16 ∧ (sites a).Nodup := by
  rw [site_list]
  have h := high a
  have out (p : Pt) (e : 9 < p.2) : p ∉ marks := fun g => (Int.not_le.mpr e) (marks_low p g)
  have m0 := out (lower a) (by omega)
  have m1 := out (add (lower a) (0,1)) (by simp [add]; omega)
  have m2 := out (add (lower a) (1,1)) (by simp [add]; omega)
  have u : lower a ≠ add (lower a) (0,1) := fun e => by
    have := congrArg Prod.snd e; simp [add] at this; omega
  have v : lower a ≠ add (lower a) (1,1) := fun e => by
    have := congrArg Prod.snd e; simp [add] at this; omega
  simp [List.nodup_cons,thirteen.1,thirteen.2,u,v,m0,m1,m2]

theorem start_iff (a : Index) (p : Pt) : start a p = true ↔ p ∈ sites a := by
  exact decide_eq_true_iff

theorem low_member (a : Index) : start a (lower a) = true := by
  rw [start_iff,site_list]; simp

theorem ordered (a b : Index) (h : start b (lower a) = true) :
    lower a = lower b ∨ (lower b).2 < (lower a).2 := by
  rw [start_iff,site_list] at h
  simp only [List.mem_cons] at h
  have hi := high a
  rcases h with eq|eq|eq|hm
  · exact Or.inl eq
  · right; rw [eq]; simp [add]; omega
  · right; rw [eq]; simp [add]; omega
  · have := marks_low _ hm; omega

theorem inj {a b : Index} (h : start a = start b) : a = b := by
  have l := ordered a b (h ▸ low_member a : start b (lower a) = true)
  have r := ordered b a (h.symm ▸ low_member b : start a (lower b) = true)
  have e : lower a = lower b := by
    rcases l with l|l
    · exact l
    rcases r with r|r
    · exact r.symm
    omega
  rw [coords,coords,Prod.mk.injEq] at e
  clear l r h
  rcases a with ⟨i,j,p,f⟩
  rcases b with ⟨u,v,r,c⟩
  cases p <;> cases r <;> cases f <;> cases c <;> simp at e ⊢ <;> omega

theorem full (a : Index) : Covers (start a) := (ready a).cover _
theorem visit_bounds (a : Index) : Bounded (start a) := (ready a).bounds _

theorem after_eight (a : Index) (t : Nat) (h : entrance a + 8 ≤ t) :
    Same (start a) seed t :=
  ((ready a).permanent (some a.right) t h).1

end Sync
