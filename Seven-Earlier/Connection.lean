import Seven
import WordSpectrum
/- Translation between the two copies of the dynamics. -/
namespace Earlier
def copyDir : Dir → Ant.Dir
 | .n => .n | .e => .e | .s => .s | .w => .w
def copyState (s : State) : Ant.State := ⟨s.p, copyDir s.d, s.hits⟩

theorem ink_eq (b : Bool) (n : Nat) : ink b n = Ant.ink b n := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [ink,Ant.ink,ih]

theorem read_eq (B : Board) (s : State) : s.read B = (copyState s).read B :=
 ink_eq _ _

theorem step_eq (B : Board) (s : State) :
    copyState (step B s) = Ant.step B (copyState s) := by
 unfold step Ant.step
 rw [← read_eq]
 cases h : s.read B <;> cases s with
 | mk p d hits => cases d <;> rfl

theorem run_eq (B : Board) (t : Nat) : copyState (run B t) = Ant.run B t := by
 induction t with
 | zero => rfl
 | succ t ih => rw [run,Ant.run,step_eq,ih]

theorem seed_eq (j : Nat) : seed j = Ant.seed (Ant.param j) := by
 have h : marks j = Ant.marks (Ant.param j) := by
   unfold marks Ant.marks Ant.param
   change _ = _ :: _ :: _ :: base
   congr 1 <;> first | omega | skip
   all_goals simp <;> omega
 funext p
 simp only [seed,Ant.seed,h]
#check Ant.Mark.family_schedule
end Earlier
