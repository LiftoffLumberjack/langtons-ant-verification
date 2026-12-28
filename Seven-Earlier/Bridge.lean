import Rigidity
namespace Earlier.Mark
/- These two lists transcribe the upper schedules of Eight-Turn at 98a229a.
   The previous development lives in a separate Lean project. -/
def published (o : Bool) (z : Int) : List Row :=
 if o then
  [(728,-626-48*z),(984,-354-48*z),(984,-122-80*z),(984,-78-80*z),
   (856,-492-48*z),(920,-331-48*z)]
 else
  [(728,-682-48*z),(984,-346-48*z),(728,-558-80*z),(728,-514-80*z),
   (856,-548-48*z),(920,-387-48*z)]

theorem different {i j z : Int} {o : Bool} (hi : i ∈ indices) (hz : 10 ≤ z)
    (up : upper j (published o z)) (a b : Nat) : ¬ agrees i j a b := by
 intro e
 have br : boundedRows (published o z) (1000+80*z) := by
   intro x hx
   cases o <;> simp [published] at hx <;>
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega
 have g := transport hi up br e
 have useful : ∀ n ∈ indices, (808,-200) ∈ coeffs n ∨
    ∃ c ∈ [-540,-596,-588,-644,-636,-692], (856,c) ∈ coeffs n ∧
      ((728,c-190) ∈ coeffs n ∨ (984,c+146) ∈ coeffs n) := by decide
 rcases useful i hi with h|⟨c,_,hc,h⟩
 · have m := g _ h
   cases o <;> simp [published,shiftRow] at m
 · have m := g _ hc
   rcases h with l|l <;> have p := g _ l <;>
     cases o <;> simp [published,shiftRow] at m p <;> omega
end Earlier.Mark
