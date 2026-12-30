/- Link the mixed arithmetic to the 987 points and 32 progressions in Tables. -/
import Interior
import Progressions
open Gap
namespace Reunion
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

abbrev FiniteRow (z : Point) (n : Int) : Prop :=
  (z = ⟨58,27,-2,-2,0,-371,2583039⟩ ∧ n = 85) ∨
  (z = ⟨62,27,-2,-2,0,-387,2786431⟩ ∧ n = 89) ∨
  (z = ⟨66,27,-2,-2,0,-403,2998015⟩ ∧ n = 93)

def finiteTest (z : Point) : Bool :=
  if z.u = -2 ∧ z.v = -2 then
    (List.range 19).all fun i =>
      let n := ((i:Int)-9-31-z.b)/4
      decide (59 ≤ n → n % 2 = 1 → iG n (n-29) ≤ z.g+446 →
              z.g ≤ iG n 30+446 → FiniteRow z n)
  else true

theorem finiteTest_ok : box.all finiteTest = true := by decide +kernel

abbrev Special (l : Int) (z : Point) (g : Int) : Prop :=
  (l = 34 ∧ z.l = 58 ∧ g = 116) ∨ (l = 38 ∧ z.l = 58 ∧ g = -444) ∨
  (l = 50 ∧ z.l = 62 ∧ g = 12)

theorem finite_mixed {n l : Int} {z : Point} (hi : Interior n l)
    (hz : z ∈ box) (hu : z.u = -2) (hv : z.v = -2)
    (hc : Near (z.b-iB n) (iG n l-z.g)) :
    z.p = 0 ∧ z.b = iB n ∧ n = z.l+27 ∧ z.h = 27 ∧ Special l z (iG n l-z.g) := by
  have ht := List.all_eq_true.mp finiteTest_ok z hz
  rw [finiteTest,ite_eq_left ⟨hu,hv⟩] at ht
  unfold Near iB at hc
  unfold Interior at hi
  let i := (z.b - (-31-4*n)+9).toNat
  have h := List.all_eq_true.mp ht i (List.mem_range.mpr (by unfold i; omega))
  have hrow : ((i:Int)-9-31-z.b)/4 = n := by unfold i; omega
  simp only [hrow,decide_eq_true_eq] at h
  have hr : FiniteRow z n := h (by omega) hi.2.2.2
    (by unfold iG at *; omega) (by unfold iG at *; omega)
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [iG,iB,Special] at * <;> grind

def r25 : Ray := ⟨⟨150,25,-2,-2,0,69,9083527⟩,4,0,0,4096,382768,574152,12288⟩
def r21 : Ray := ⟨⟨150,21,-2,-2,0,-715,9006147⟩,4,0,-16,4096,377536,566304,12288⟩
def r27 : Ray := ⟨⟨150,27,-2,-2,0,-739,9333631⟩,4,0,-16,4096,387712,581568,12288⟩
def r26 : Ray := ⟨⟨26,167,-2,-2,0,-799,11158487⟩,0,8,-32,16384,849480,637110,24576⟩

theorem four : (tails.all fun r => decide (r.z.u = -2 → r.z.v = -2 →
    r = r25 ∨ r = r21 ∨ r = r27 ∨ r = r26)) = true := by decide +kernel

theorem sw {r : Ray} (hr : r ∈ tails) (i : Nat)
    (hu : (r.atK i).u = -2) (hv : (r.atK i).v = -2) :
    let z := r.atK i
    z.p = 0 ∧ SWTail z.l z.h i z.b z.g := by
  have h : r = r25 ∨ r = r21 ∨ r = r27 ∨ r = r26 :=
    of_decide_eq_true (List.all_eq_true.mp four r hr) hu hv
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Ray.atK, r25, r21, r27, r26, SWTail] <;> grind

theorem tail21 {r : Ray} (hr : r ∈ tails)
    (hu : r.z.u = -2) (hv : r.z.v = -2) (k : Nat)
    (he : (r.atK k).h = 21) : r = r21 := by
  have h : r = r25 ∨ r = r21 ∨ r = r27 ∨ r = r26 :=
    of_decide_eq_true (List.all_eq_true.mp four r hr) hu hv
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Ray.atK, r25, r21, r27, r26] at * <;> first | rfl | omega

theorem on_line (k : Nat) : Exterior box tails (r21.atK k) :=
  Or.inr ⟨r21, by decide +kernel,k,rfl⟩

theorem line_lag {n l : Int} {k : Nat} (hn : n = (r21.atK k).l+21) :
    iG n l - (r21.atK k).g = 6*(r21.atK k).l-140*l-194968 := by
  rw [hn]
  simp only [iG,r21,Ray.atK]
  grind

end Reunion
#print axioms Reunion.finite_mixed
#print axioms Reunion.sw
