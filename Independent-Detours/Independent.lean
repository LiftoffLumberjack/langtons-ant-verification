import Triangle
/-! Main results. No hypotheses about unknown future behavior are needed. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def starts (k : Nat) : List Board := catalogue (layout k (level k))
def syncTime (k : Nat) := deadline k (level k)

theorem enough_slots (k : Nat) : (layout k (level k)).length = k :=
  enough (level_bounds k).2

theorem level_le {n : Nat} (k : Nat) (room : 2*k ≤ (n+1)*(n+2)) : level k ≤ n := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have le := ih (by omega)
    rw [level]
    dsimp only
    split
    · exact le
    next no =>
      by_cases e : level k = n
      · rw [e] at no; exact False.elim (no room)
      omega

theorem level_eq (k n : Nat) (low : n*(n+1) < 2*k) (high : 2*k ≤ (n+1)*(n+2)) :
    level k = n := by
  have up := level_le k high
  have lo : n ≤ level k := by
    apply Classical.byContradiction
    intro h
    have g := Nat.mul_le_mul (show level k+1 ≤ n by omega)
      (show level k+2 ≤ n+1 by omega)
    have := (level_bounds k).2
    omega
  omega

theorem size_and_count (k : Nat) :
    (starts k).length = 2^k ∧ (starts k).Nodup := by
  unfold starts
  exact ⟨by rw [count,enough_slots],unique (layout_unique _ _)⟩

theorem synchronized (k : Nat) (A : Board) (ha : A ∈ starts k) :
    HasCount A (13+3*k) ∧ Covers A ∧ Bounded A ∧ clockAgree A seed (syncTime k) := by
  have d := (exact_time k (level k) (syncTime k)).mpr (Nat.le_refl _)
  have g := catalogue_valid (layout_unique _ _) d ha
  rwa [enough_slots] at g

theorem different_grids (k : Nat) (A B : Board) (ha : A ∈ starts k) (hb : B ∈ starts k)
    (ne : A ≠ B) (t : Nat) (ht : syncTime k ≤ t) :
    ∃ z, color A t z ≠ color B t z := by
  have s := (sharp_time k (level k) t).2.mpr ht _ ha _ hb t (Nat.le_refl _)
  apply Classical.byContradiction
  intro all
  exact ne (undo A B t s.1 (fun z => Classical.byContradiction (fun e => all ⟨z,e⟩)))

theorem permanent_differences (k : Nat) (A : Board) (ha : A ∈ starts k) :
    ∃ xs : List Pt, xs.length = 3*k ∧ xs.Nodup ∧
      ∀ t ≥ syncTime k, ∀ z, (color A t z ≠ color seed t z ↔ z ∈ xs) ∧
        (z ∈ xs → (run A t).p ≠ z ∧ (run seed t).p ≠ z) := by
  have d := (exact_time k (level k) (syncTime k)).mpr (Nat.le_refl _)
  have g := common_residue (layout_unique _ _) d ha
  rwa [enough_slots] at g

/-- Each binary word of length k has its own board and its own k sampled turns.
This statement does not evaluate an exponentially large list. -/
theorem independent_bits (k : Nat) (w : List Bool) (hw : w.length = k) :
    let ps := layout k (level k)
    encode ps w ∈ starts k ∧ readback ps (encode ps w) = w ∧
      ∀ a ∈ plan ps w, tape (encode ps w) (entrance a) = word (some a.right) := by
  have h := hw.trans (enough_slots k).symm
  exact ⟨catalogue_mem.mpr ⟨w,h,rfl⟩, decode_ok (layout_unique _ _) h,
    fun _ ha => independent_word (plan_safe (layout_unique _ _) w) ha⟩

/-- For each k we construct exactly 2^k distinct boards. The displayed
cutoff is necessary even for turns alone, and sufficient for the full
sequence of absolute poses and square colors read. -/
theorem independent_detours (k : Nat) :
    (starts k).length = 2^k ∧ (starts k).Nodup ∧
    (∀ A ∈ starts k, HasCount A (13+3*k) ∧ Covers A ∧ Bounded A ∧
      clockAgree A seed (syncTime k)) ∧
    (∀ T, (allTurns (starts k) T ↔ syncTime k ≤ T) ∧
      (allMoves (starts k) T ↔ syncTime k ≤ T)) ∧
    syncTime k ≤ 51525 + 7592*k := by
  exact ⟨(size_and_count k).1,(size_and_count k).2,synchronized k,
    sharp_time k (level k), Nat.le_trans (time_bound k).1 (time_bound k).2⟩

/-- Expanded form in terms of Ant.run. The quantifiers mention only actual
initial black cells, visits, headings, positions and colors read. -/
theorem exponential (k : Nat) :
    ∃ (boards : List Board) (T : Nat),
    boards.length = 2^k ∧ boards.Nodup ∧ T ≤ 51525 + 7592*k ∧
    (∀ B ∈ boards,
      (∃ xs : List Pt, xs.length = 13+3*k ∧ xs.Nodup ∧ B = fun z => decide (z ∈ xs)) ∧
      (∀ z : Pt, ∃ t, (run B t).p = z) ∧
      (∀ z : Pt, ∃ c : Nat, 1 ≤ c ∧ c ≤ 12 ∧ ∃ N, ∀ t ≥ N, (run B t).hits z = c)) ∧
    (∀ A ∈ boards, ∀ B ∈ boards, ∀ t ≥ T,
      (run A t).p = (run B t).p ∧ (run A t).d = (run B t).d ∧
        (run A t).read A = (run B t).read B) := by
  obtain ⟨cnt,nd,ok,cut,tm⟩ := independent_detours k
  refine ⟨starts k,syncTime k,cnt,nd,tm,?_,?_⟩
  · intro B h
    obtain ⟨f,g,j,_⟩ := ok B h
    exact ⟨f,g,j⟩
  · intro A ha B hb t ht
    have obs := (cut _).2.mpr ht _ ha _ hb t (Nat.le_refl _)
    exact ⟨congrArg Prod.fst obs.1,congrArg Prod.snd obs.1,obs.2⟩

/-- Numerical checks reduce only small formulas, never the walks. -/
theorem examples :
    syncTime 0 = 0 ∧ syncTime 10 = 75837 ∧ syncTime 50 = 138285 ∧
    syncTime 100 = 190157 ∧ syncTime 300 = 355677 ∧
    (starts 10).length = 1024 ∧ (starts 100).length = 1267650600228229401496703205376 ∧
    10^90 < (starts 300).length := by
  rw [(size_and_count 10).1,(size_and_count 100).1,(size_and_count 300).1]
  unfold syncTime
  rw [level_eq 10 3 (by decide) (by decide),level_eq 50 9 (by decide) (by decide),
      level_eq 100 13 (by decide) (by decide),level_eq 300 23 (by decide) (by decide)]
  decide +kernel

end Sync.Multi
