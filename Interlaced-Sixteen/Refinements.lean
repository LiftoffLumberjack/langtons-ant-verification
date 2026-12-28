import Period
import DataEven
import DataOdd
namespace Ant

def witness (A : Atlas) (x y : Int) (n : Nat) (z : L) :=
 stable (.const x) (.const y) z &&
 decide ((forms A (.const x) (.const y) z).length = n)

def endpoints (A : Atlas) :=
 five (witness A (-2) 2 1) && five (witness A (-1) (-4) 12)

def Hits (w : Int) (p : Pt) (n : Nat) :=
 ∃ t, ∀ s ≥ t, (run (seed w) s).hits p = n

def Sharp (w : Int) := Hits w (-2,2) 1 ∧ Hits w (-1,-4) 12

theorem witness_ok {x y z d : Int} {n : Nat} {A : Atlas} (h : five (witness A x y n))
    (g : Good A d) (hz : 10 ≤ z) : Hits (4*z+d) (x,y) n := by
 obtain ⟨v,r,t,hv⟩ := five_cases h hz
 simp only [witness,Bool.and_eq_true] at t
 obtain ⟨hs,hn⟩ := t
 have eq := forms_ok A hs r
 rw [L.const_ev,L.const_ev,hv] at eq
 have w := (g.valid hz).eventually (x,y)
 rw [eq,List.length_map,of_decide_eq_true hn] at w
 exact w

theorem Good.sharp {z d : Int} {A : Atlas} (g : Good A d) (h : endpoints A)
    (hz : 10 ≤ z) : Sharp (4*z+d) := by
 simp only [endpoints,Bool.and_eq_true] at h
 exact ⟨witness_ok h.1 g hz,witness_ok h.2 g hz⟩

theorem Even.initial : starts Even.atlas && endpoints Even.atlas := by native_decide
theorem Odd.initial : starts Odd.atlas && endpoints Odd.atlas := by native_decide

def FitsBox (R : Int) (l : List Pt) :=
 ∀ p ∈ l, -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R

def param (i : Nat) : Int := 38 + 2*(i:Int)
def combined (i : Nat) := marks (param i)

theorem triple (i : Nat) : combined i =
    [(12+2*(i:Int),66+2*(i:Int)),(13+2*(i:Int),68+2*(i:Int)),
     (17+2*(i:Int),71+2*(i:Int))] ++ base := by
 unfold combined marks param
 congr 1
 simp only [List.cons.injEq,Prod.mk.injEq]; repeat' first | constructor | omega

theorem radius (i : Nat) (R : Int) : FitsBox R (combined i) ↔ 71+2*(i:Int) ≤ R := by
 constructor
 · intro h
   have t := h (param i - 21, param i + 33) (by simp [combined,marks])
   simp only [param] at t; omega
 · intro h
   have small : ∀ p ∈ base, -9 ≤ p.1 ∧ p.1 ≤ 9 ∧ -9 ≤ p.2 ∧ p.2 ≤ 9 := by simp [base]
   intro p hp
   rw [triple] at hp
   simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hp
   rcases hp with (rfl|rfl|rfl|e)|t
   · simp only; omega
   · simp only; omega
   · simp only; omega
   · exact False.elim e
   · have := small p t; omega

theorem box_count (R : Nat) (i : Nat) :
    FitsBox R (combined i) ↔ i < (R - 69)/2 := by
 rw [radius]; omega

/-- The phase names refer to parity of w/2. -/
theorem phase (i : Nat) : ∃ z : Int, 10 ≤ z ∧
    (param i = 4*z + 0 ∨ param i = 4*z + (-2)) := by
 unfold param
 by_cases he : (i:Int)%2 = 0
 · exact ⟨10 + (i:Int)/2,by omega,Or.inr (by omega)⟩
 · exact ⟨10 + (i:Int)/2,by omega,Or.inl (by omega)⟩
end Ant
