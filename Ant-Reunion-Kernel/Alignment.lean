import AntSurgery.Period
import Semantics

/-!
The input to AntSurgery.Highway is a stream of colours. Our geometry uses
absolute poses at absolute times. The kernel checks the convention change
over one period, then the two displacement lemmas propagate it forever.
-/
namespace Reunion
open AntSurgery AntSurgery.Trail ReunionGeometry

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def letter : Fin 4 → Char
  | 0 => 'N'
  | 1 => 'E'
  | 2 => 'S'
  | 3 => 'W'

theorem letter_injective : ∀ a b : Fin 4, letter a = letter b ↔ a = b := by
  decide +kernel

def orientation : Fin 4 → Drift
  | 0 => .nw
  | 1 => .ne
  | 2 => .se
  | 3 => .sw

/-- Where the initial heading of the reference colour cycle occurs
in the canonical word for the corresponding direction of travel. -/
def offset : Fin 4 → Int
  | 0 => 95
  | 1 => 2
  | 2 => 37
  | 3 => 30

def track (h : Fin 4) (i : Nat) : Pose :=
  highway (orientation h) 0 0 0 (offset h + i)

def encode (s : Square × Fin 4) : Pose :=
  ⟨s.1.1, s.1.2, letter s.2⟩

def translate (x y : Int) (a : Pose) : Pose :=
  ⟨x + a.x, y + a.y, a.heading⟩

private theorem first_cycle : ∀ h : Fin 4, ∀ i : Fin 104,
    track h i.val = translate (track h 0).x (track h 0).y (encode (trail h i.val)) := by
  decide +kernel

private theorem drift_agrees : ∀ h : Fin 4,
    drift h = (u (orientation h), v (orientation h)) := by
  decide +kernel

theorem alignment (h : Fin 4) (n : Nat) :
    track h n = translate (track h 0).x (track h 0).y (encode (trail h n)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases early : n < 104
    · exact first_cycle h ⟨n,early⟩
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 104 := ⟨n - 104, by omega⟩
    have step : track h (m+104) = ReunionGeometry.shift (orientation h) (track h m) := by
      unfold track
      rw [show offset h + ((m+104 : Nat) : Int) = offset h + m + 104 by omega,
          highway_period]
    rw [step, ih m (by omega), trail_add, drift_agrees]
    simp only [ReunionGeometry.shift, translate, encode, plus, Int.add_assoc]

end Reunion

#print axioms Reunion.alignment
