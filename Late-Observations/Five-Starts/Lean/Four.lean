import ScheduleLink
import Scanner

/-!
For the exceptional board −4, the four linear coefficients differ.
The gap crossing to the next batch grows as well. Hence every window
of ten sufficiently late starts lacks a gap of 44.
-/
namespace Earlier.Readout
set_option maxHeartbeats 2000000

def phase4 (k : Int) (r : Nat) : Int :=
  match r with
  | 0 => Mark.value k (808, -200)
  | 1 => Mark.value k (872, -39)
  | 2 => Mark.value k (936, -86)
  | _ => Mark.value k (1192, 602)

def stream4 (i : Nat) : Int :=
  phase4 (40 + ((i/4 : Nat) : Int)) (i%4)

private theorem phases4 (k t : Int) :
    t ∈ Mark.times (-4) k ↔ ∃ r : Nat, r < 4 ∧ phase4 k r = t := by
  have rows : Mark.coeffs (-4) = [(808,-200),(872,-39),(936,-86),(1192,602)] := by decide
  simp only [Mark.times,rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  · rintro ⟨r,h,rfl⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [phase4]

private theorem wide4 (i : Nat) : 44 < gap stream4 i := by
  let k : Int := 40 + ((i/4 : Nat) : Int)
  have ge : 40 ≤ k := by unfold k; omega
  change 44 < phase4 (40 + (((i+1)/4 : Nat) : Int)) ((i+1)%4) - phase4 k (i%4)
  by_cases h : i%4 = 3
  · rw [show 40 + (((i+1)/4 : Nat) : Int) = k+1 by unfold k; omega,
        show (i+1)%4 = 0 by omega,h]
    simp only [phase4,Mark.value,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
    omega
  · rw [show 40 + (((i+1)/4 : Nat) : Int) = k by unfold k; omega,
        show (i+1)%4 = i%4 + 1 by omega]
    have v : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 := by omega
    rcases v with e|e|e <;> rw [e] <;> simp [phase4,Mark.value] <;> omega

theorem enum4 : Enumerates (-4) stream4 := by
  obtain ⟨N,h⟩ := late_seven (n:=-4) (K:=40) (by decide) (by decide)
  refine ⟨?_,N,?_⟩
  · intro i
    have w := wide4 i
    unfold gap at w
    omega
  · intro t ht
    rw [h t ht]
    constructor
    · rintro ⟨k,hk,m⟩
      obtain ⟨r,hr,e⟩ := (phases4 _ _).mp m
      let i := 4*(k-40).toNat + r
      refine ⟨i,?_⟩
      unfold stream4
      rw [show 40 + ((i/4 : Nat) : Int) = k by unfold i;omega,
          show i%4 = r by unfold i;omega]
      exact e
    · rintro ⟨i,e⟩
      exact ⟨40 + ((i/4 : Nat) : Int),by omega,(phases4 _ _).mpr ⟨i%4,by omega,e⟩⟩

theorem four : Solved (-4) :=
  ⟨stream4,enum4,wide wide4⟩

end Earlier.Readout
