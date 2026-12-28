import Mirror
import Refinements
namespace Ant

theorem white_outside {i R : Nat} (h : 71+2*(i:Int) ≤ (R:Int)) (p : Pt) (hp : Outside p R) :
    seed (param i) p = false := by
 have fit := (radius i R).mpr h
 simp only [seed,decide_eq_false_iff_not]
 intro u
 have t := fit p u
 unfold Outside at hp
 omega

/-- Only record whether each turn agrees with its immediate successor.
    No left or right labels are given. -/
def repeatBit (B : Board) (t : Nat) : Bool := readAt B t == readAt B (t+1)

theorem sync {x y u v : Bool} (h : x = u) (e : (x == y) = (u == v)) : y = v := by
 subst u
 cases x <;> cases y <;> cases v <;> trivial

theorem restore {B C : Board} {a b : Nat}
    (h : ∀ k, repeatBit B (a+k) = repeatBit C (b+k))
    {j : Nat} (matchAt : readAt B (a+j) = readAt C (b+j)) :
    Same B C (a+j) (b+j) := by
 intro k
 induction k with
 | zero => exact matchAt
 | succ k ih =>
   have eq := h (j+k)
   rw [← Nat.add_assoc,← Nat.add_assoc] at eq
   exact sync ih eq

theorem regain (i j a b : Nat) (g : Certified (param i)) :
    ∃ k, readAt (seed (param i)) (a+k) = readAt (seed (param j)) (b+k) :=
 no_mirror g.full (71+2*i+2*j) (white_outside (by omega)) (white_outside (by omega)) a b
end Ant
