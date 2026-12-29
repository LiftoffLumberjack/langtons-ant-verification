import ColSound
import ColTails
namespace Earlier.Column
open Patch

def AllEscape (l : List (Int × Int)) :=
 ∀ z ∈ l, ∀ k : Nat, Escapes (z.1 + z.2*(k:Int))

theorem onRay {D : Plan} {A : Rows} (verified : check D A = true)
    (exit : exitOK D.a D.heading D.drift D.mask = true) (k : Nat) :
    Escapes (D.S.y0 + D.S.stride * (k:Int)) := by
 have hj : (3:Int) ≤ k + 3 := by omega
 have e := sound verified exit hj
 rw [show height D.S (k+3) = D.S.y0 + D.S.stride*(k:Int) by simp [height]] at e
 exact ⟨_,e⟩

theorem addRay {D : Plan} {A : Rows} {l : List (Int × Int)}
   (verified : check D A = true) (exit : exitOK D.a D.heading D.drift D.mask = true)
   (t : AllEscape l) : AllEscape ((D.S.y0,D.S.stride) :: l) := by
 intro z hz k
 rcases List.mem_cons.mp hz with rfl|h
 · exact onRay verified exit k
 · exact t _ h k

theorem noRays : AllEscape [] := by simp [AllEscape]
end Earlier.Column
