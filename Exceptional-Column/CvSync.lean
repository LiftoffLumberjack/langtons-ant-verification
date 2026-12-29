-- SPDX-License-Identifier: MIT
import ColSetup
/-!
A one-way comparison suffices. Every read in the source trajectory
has a visit record, hence a matching record on the target trajectory
forces its position, heading and read at the required target time.
-/
namespace Earlier.Column

def observe (y : Int) (t : Nat) : Pt × Dir × Bool :=
 let s := run (board y) t
 (s.p,s.d,s.read (board y))

def Aligned (y z : Int) (u v : Nat) : Prop :=
 ∀ i : Nat, observe y (u+i) = observe z (v+i)

namespace Sync

def linked (A B : Atlas) (u v : Nat) (x y : L) : Bool :=
 stable x y && (forms A x y).all fun e =>
    (e.t.shift 1).le (Q.const u) ||
    (forms B x y).any fun f =>
      decide (e.t.shift v = f.t.shift u ∧ e.d = f.d ∧ e.b = f.b)

theorem pair {A B : Atlas} {u v : Nat} (ok : checks (linked A B u v))
   {p : Pt} {e : E} (he : e ∈ chart A p) (ht : u ≤ e.t) :
   ∃ f ∈ chart B p, e.t + v = f.t + u ∧ e.d = f.d ∧ e.b = f.b := by
 obtain ⟨x,y,r,h,hp⟩ := exhaustive ok p
 subst p
 simp only [linked,Bool.and_eq_true] at h
 rw [forms_ok A h.1 r] at he
 obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
 have g := List.all_eq_true.mp h.2 a ha
 simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at g
 rcases g with g|⟨b,hb,hg,hd,hc⟩
 · have lower := Q.le_ev _ _ r g
   simp only [Q.shift_ev,Q.const_ev] at lower
   simp only [project] at ht
   omega
 · rw [forms_ok B h.1 r]
   refine ⟨project r b,List.mem_map_of_mem hb,?_,hd,hc⟩
   simpa only [Q.shift_ev,project] using congrArg (fun q : Q => q.atP r) hg

theorem atVisit {y : Int} {A : Atlas} (valid : Valid (board y) (chart A))
   {p : Pt} {e : E} {t : Nat} (he : e ∈ chart A p) (ht : e.t = t) :
   observe y t = (p,e.d,e.b) := by
 obtain ⟨hp,hd,hb⟩ := (valid.fits t).matching valid he ht
 simp only [observe,hp,hd,hb]

theorem aligned {A B : Atlas} {u v : Nat} {y z : Int}
   (left : Valid (board y) (chart A)) (right : Valid (board z) (chart B))
   (ok : checks (linked A B u v)) : Aligned y z u v := by
 intro i
 obtain ⟨e,he,ht⟩ := (left.fits (u+i)).existsHere
 obtain ⟨f,hf,eq,hd,hb⟩ := pair ok he (by omega)
 have hu := atVisit left he ht
 have hv := atVisit right (t:=v+i) hf (by omega)
 rw [hu,hv,hd,hb]

def has (A : Atlas) (t : Nat) (p : Pt) (d : Dir) (b : Bool) :=
 (chart A p).any fun a => decide (a.t = t ∧ a.d = d ∧ a.b = b)

theorem atChecked {y : Int} {A : Atlas} {t : Nat} {p : Pt} {d : Dir} {b : Bool}
    (valid : Valid (board y) (chart A)) (h : has A t p d b) :
    observe y t = (p,d,b) := by
 simp only [has,List.any_eq_true,decide_eq_true_eq] at h
 obtain ⟨a,ha,ht,rfl,rfl⟩ := h
 exact atVisit valid ha ht

end Sync
end Earlier.Column
