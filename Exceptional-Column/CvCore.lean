-- SPDX-License-Identifier: MIT
import ColSetup
/-!
Coverage certificates for the three exceptional placements. This extends
the site verifier from Seven to the boards defined in ColSetup and allows
different visit bounds. The unbounded partition, event geometry and
soundness of a certified infinite visit list are all inherited from Seven.
-/
namespace Earlier.Column

def peak (y : Int) : Nat := if y = 10 then 16 else 23
def peakSite (y : Int) : Pt := if y = 10 then (-2,13) else if y = 22 then (5,7) else (-2,42)

def VisitBounds (y : Int) : Prop :=
  (∀ p : Pt, ∃ k : Nat, 1 ≤ k ∧ k ≤ peak y ∧
    ∃ T : Nat, ∀ t ≥ T, (run (board y) t).hits p = k) ∧
  (∃ T : Nat, ∀ t ≥ T, (run (board y) t).hits (-8,-5) = 1) ∧
  (∃ T : Nat, ∀ t ≥ T, (run (board y) t).hits (peakSite y) = peak y)

def CoverDetails (y : Int) : Prop :=
  Covers y ∧ VisitBounds y ∧ (sites y).length = 16 ∧ (sites y).Nodup

namespace Certificate

def Bounded (n : Int) : Prop :=
 ∀ p ∈ sites n, -63 ≤ p.1 ∧ p.1 ≤ 63 ∧ -63 ≤ p.2 ∧ p.2 ≤ 63

theorem bounded {n : Int} (h : 10 ≤ n ∧ n ≤ 38) : Bounded n := by
 intro p hp
 simp only [sites,extra,base,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp <;> omega

theorem clear_mark {n : Int} (hb : Bounded n) {x y : Int} (h : x < -63 ∨ x > 63 ∨ y < -63 ∨ y > 63) :
    board n (x,y) = false ∧ (x,y) ≠ ((0,0) : Pt) := by
 have hx : (x,y) ∉ sites n := fun he => by
   have := hb (x,y) he
   simp only at this
   omega
 simp [board,hx]
 <;> omega

theorem fixed_ok {n : Int} (hb : Bounded n) {x y : L} (r : Args) (h : fixedSite x y) :
    board n (x.atP r,y.atP r) = board n (x.c,y.c) ∧
    ((x.atP r,y.atP r) = ((0,0) : Pt) ↔ x.c = 0 ∧ y.c = 0) := by
 simp only [fixedSite,Bool.and_eq_true,Bool.or_eq_true] at h
 rcases h with (⟨f,g⟩ | h) | h
 · rw [x.constant_ev r f,y.constant_ev r g]; simp
 · have := outside h r
   obtain ⟨a,b⟩ := clear_mark hb (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear_mark hb (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
 · have := outside h r
   obtain ⟨a,b⟩ := clear_mark hb (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear_mark hb (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
def siteTest (n : Int) (A : Atlas) (x y : L) :=
 let l := forms A x y
 stable x y && fixedSite x y &&
    decide (0 < l.length ∧ l.length ≤ peak n) &&
    chains l (Q.const 0) (board n (x.c,y.c)) &&
    l.all (fun a => comesFrom A x y a && goesTo A x y a)

structure Local (n : Int) (F : Chart) (p : Pt) : Prop where
 size : 0 < (F p).length ∧ (F p).length ≤ peak n
 chain : Chain (F p) 0 (board n p)
 prev : ∀ a ∈ F p, (a.t = 0 ∧ p = (0,0) ∧ a.d = Dir.n) ∨
   ∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d
 next : ∀ a ∈ F p, ∃ v ∈ F (go p a.out), v.t = a.t+1 ∧ v.d = a.out

theorem site_sound {n : Int} (hb : Bounded n) {A : Atlas} {x y : L} (r : Args) (h : siteTest n A x y) :
    Local n (chart A) (x.atP r,y.atP r) := by
 simp only [siteTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨hs,hf⟩,len⟩,hc⟩,ht⟩ := h
 have he := forms_ok A hs r
 obtain ⟨hp,_⟩ := fixed_ok hb r hf
 constructor
 · simpa only [he,List.length_map] using len
 · rw [he,hp]
   have g := chains_ok r _ _ _ hc
   simpa using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,comesFrom,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at c
   rcases c.1 with ⟨o,t,d⟩|⟨st,e,hm,t,d⟩
   · left
     exact ⟨by simp [project,t],orig_ok r o,d⟩
   · right
     refine ⟨project r e,?_,?_,d⟩
     · have eq := forms_ok A st r
       simp only [L.shift_ev,← Int.sub_eq_add_neg] at eq
       have hv := List.mem_map_of_mem (f:=project r) hm
       rw [← eq] at hv
       exact hv
     · have g := congrArg (fun q => Q.atP q r) t
       simpa [project] using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,goesTo,List.any_eq_true,decide_eq_true_eq] at c
   obtain ⟨st,e,hm,t,d⟩ := c.2
   refine ⟨project r e,?_,?_,d⟩
   · have eq := forms_ok A st r
     simp only [L.shift_ev] at eq
     have hv := List.mem_map_of_mem (f:=project r) hm
     rw [← eq] at hv
     exact hv
   · simp [project,t]

theorem global_sound {n : Int} (hb : Bounded n) {A : Atlas} (h : checks (siteTest n A)) :
    ∀ p, Local n (chart A) p := by
 intro p
 obtain ⟨x,y,r,hx,hp⟩ := exhaustive h p
 rw [← hp]
 exact site_sound hb r hx

theorem valid_of {n : Int} (hb : Bounded n) {A : Atlas} (i : initial A) (h : checks (siteTest n A)) : Valid (board n) (chart A) := by
 refine ⟨?_,fun p => (global_sound hb h p).chain,fun p => (global_sound hb h p).prev,
    fun p => (global_sound hb h p).next⟩
 simpa [initial,List.any_eq_true] using i


def verify (n : Int) (A : Atlas) :=
 decide ((sites n).length = 16 ∧ (sites n).Nodup) &&
 initial A && checks (siteTest n A) &&
 decide ((chart A (-8,-5)).length = 1 ∧ (chart A (peakSite n)).length = peak n)

theorem sound {n : Int} {A : Atlas} (hn : 10 ≤ n ∧ n ≤ 38)
   (h : verify n A) : CoverDetails n := by
 simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨cnt,nd⟩,i⟩,reg⟩,one,many⟩ := h
 have v := valid_of (bounded hn) i reg
 refine ⟨?_,⟨?_,?_,?_⟩,cnt,nd⟩
 · intro p
   have len := (global_sound (bounded hn) reg p).size
   have ex : ∃ e, e ∈ chart A p := by
     cases hh : chart A p with
     | nil => simp [hh] at len
     | cons a l => exact ⟨a,by simp⟩
   obtain ⟨e,he⟩ := ex
   exact ⟨e.t.toNat,v.locate he⟩
 · intro p
   have len := (global_sound (bounded hn) reg p).size
   exact ⟨_,len.1,len.2,v.eventually p⟩
 · simpa only [one] using v.eventually (-8,-5)
 · simpa only [many] using v.eventually (peakSite n)
end Certificate
end Earlier.Column
