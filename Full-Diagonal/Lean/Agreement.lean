import Classify

/-!
Exact first disagreement with either adjacent placement on the
alternating part of the diagonal. Prior to the differing read the
states (position, heading and the full function of visit counts)
are equal to those for the fixed 13-site board.
-/
namespace Earlier.Agreement
open Thirteen (atlas correctness)
open Diagonal (atX)
open OddSetup (added)
set_option maxHeartbeats 4000000

def linear (x : Int) := if x%2=0 then 1826 else (1858:Int)
def constantTerm (x : Int) :=
 if x%2=0 then (if x%4=0 then 51720 else 51688 : Int)
 else if x%4=1 then 53540 else 53572
def start (x : Int) := 16*(x*x)+linear x*x+constantTerm x
def expr (x : L) :=
  ((L.times 16 x).prod x).plus ((L.times (linear x.c) x).shift (constantTerm x.c)).quad

def late (x : L) (p : Pt) :=
 let a := x.shift p.1
 let b := x.shift p.2
 Thirteen.stable a b && (Thirteen.forms atlas a b).all (fun e => (expr x).le e.t)

def check (x : L) :=
  decide (x.i%4=0 ∧ x.j%4=0) &&
  (late x (0,54) && late x (1,56) && late x (5,59)) &&
  (Thirteen.forms atlas (x.shift 0) (x.shift 54)).any (fun e =>
    decide (e.t = expr x ∧ e.d = Dir.n))

theorem family (x : Int) (hx : 11 ≤ x) :
    ∃ (a : L) (r : Args), check a ∧ a.atP r=x := by
 by_cases hi : x < 24
 · have tab : ∀ i ∈ List.range 13, check (.const (11+(i:Int))) = true := by native_decide
   let i := (x-11).toNat
   exact ⟨_,Thirteen.arg 0,tab i (List.mem_range.mpr (by unfold i;omega)),
     by rw [L.const_ev];unfold i;omega⟩
 have tab : ∀ i ∈ List.range 4, check ⟨24+(i:Int),4,0⟩ = true := by native_decide
 let i := (x%4).toNat
 let r : Args := ⟨(x-24)/4,0,by omega,by decide⟩
 exact ⟨_,r,tab i (List.mem_range.mpr (by unfold i;omega)),by simp [L.atP,r,i];omega⟩

theorem expr_ok {a : L} (v : check a) (r : Args) :
    (expr a).atP r = start (a.atP r) := by
 simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
 obtain ⟨si,sj⟩ := v.1.1
 have eq : a.atP r % 4 = a.c % 4 := by
   simp [L.atP,Int.add_emod,Int.mul_emod,si,sj]
 have eq2 : a.atP r % 2 = a.c % 2 := by omega
 simp only [expr,start,Q.plus_ev,L.prod_ev,L.quad_ev,L.shift_ev,L.times_ev,
    linear,constantTerm,eq,eq2,Int.mul_assoc]
 omega

def point (x : Int) (p : Pt) := (x+p.1,x+p.2)

theorem late_ok {a : L} (v : check a) (r : Args) (p : Pt) (hp : late a p)
    (t : Nat) (ht : (t:Int) < start (a.atP r)) :
    (run Thirteen.seed t).p ≠ point (a.atP r) p := by
 intro eq
 obtain ⟨stable,ord⟩ := Bool.and_eq_true_iff.mp hp
 obtain ⟨e,mem,et⟩ := (correctness.fits t).existsHere
 have atp : point (a.atP r) p = ((a.shift p.1).atP r,(a.shift p.2).atP r) := by simp [point]
 rw [eq,atp,Thirteen.forms_ok atlas stable r] at mem
 obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
 have lb := Q.le_ev _ _ r (List.all_eq_true.mp ord z hz)
 rw [expr_ok v r] at lb
 change z.t.atP r = t at et
 omega

theorem exact_contact (x : Int) (hx : 11 ≤ x) :
    0 ≤ start x ∧
    (∀ t : Nat, (t:Int) < start x → (run Thirteen.seed t).p ∉ added x) ∧
    (run Thirteen.seed (start x).toNat).p = (x,x+54) ∧
    (run Thirteen.seed (start x).toNat).d = Dir.n := by
 obtain ⟨a,r,v,rfl⟩ := family x hx
 have ev := expr_ok v r
 have k := v
 simp only [check,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at k
 obtain ⟨⟨_,⟨⟨p,q⟩,s⟩⟩,z,hz,et,ed⟩ := k
 have st := (Bool.and_eq_true_iff.mp p).1
 have mem : project r z ∈ Thirteen.chart atlas ((a.shift 0).atP r,(a.shift 54).atP r) := by
   rw [Thirteen.forms_ok atlas st r]
   exact List.mem_map_of_mem hz
 simp only [L.shift_ev,Int.add_zero] at mem
 have tm : (project r z).t = start (a.atP r) := by simp [project,et,ev]
 have nn := (correctness.chain _).low mem
 rw [tm] at nn
 have hit := (correctness.fits (start (a.atP r)).toNat).unique _ _ mem (tm.trans (Int.toNat_of_nonneg nn).symm)
 refine ⟨nn,?_,hit.1.symm,hit.2.symm.trans ed⟩
 intro t ht
 have u := late_ok v r _ p t ht
 have w := late_ok v r _ q t ht
 have y := late_ok v r _ s t ht
 simp [point] at u w y
 simp [added,u,w,y]

end Earlier.Agreement
