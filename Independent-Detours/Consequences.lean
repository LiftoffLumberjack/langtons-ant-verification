import Composition
/-! Transfer the infinite behavior, exact local words, and final colors. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

variable {l : List Index} {a : Index}

theorem seed_bound : Bounded seed := by
  intro z
  exact ⟨_,(base_count z).1,(base_count z).2,correctness.eventually z⟩

theorem combined_bounds (h : Safe l) : Bounded (mix l) := by
  intro z
  have g : Bounded (owner l z) := by
    rcases cases_owner l z with e|⟨b,_,_,e⟩
    · rw [e]; exact seed_bound
    · rw [e]; exact visit_bounds b
  obtain ⟨n,lo,hi,T,r⟩ := g z
  exact ⟨n,lo,hi,T,fun t ht => ((compose h t).2 z).trans (r t ht)⟩

theorem combined_cover (h : Safe l) : Covers (mix l) := bounded_covers (combined_bounds h)

theorem untouched (l : List Index) (z : Pt) (low : z.2 ≤ 3) : owner l z = seed := by
  rcases cases_owner l z with e|⟨b,_,hz,_⟩
  · exact e
  have check : cells.all (fun p => decide (-1 ≤ p.2)) = true := by decide
  have hz' := of_decide_eq_true (List.all_eq_true.mp check _ hz)
  have high' := high b
  simp only [lower,add,sub] at hz' high'
  omega

theorem combined_extremes (h : Safe l) :
    ∃ T, ∀ t ≥ T, (run (mix l) t).hits (-3,3) = 1 ∧ (run (mix l) t).hits (-1,-4) = 12 := by
  obtain ⟨u,hu⟩ := once_attained
  obtain ⟨v,hv⟩ := sharp_attained
  refine ⟨max u v,fun t ht => ?_⟩
  rw [(compose h t).2, (compose h t).2, untouched l (-3,3) (by decide),
    untouched l (-1,-4) (by decide)]
  exact ⟨hu t (by omega), hv t (by omega)⟩

theorem agree_trans {A B C : Board} {t : Nat} (f : Same A B t) (g : Same B C t) :
    Same A C t := ⟨f.1.trans g.1,f.2.trans g.2⟩

theorem match_single (h : Safe l) (ha : a ∈ l) (k : Nat) (hk : k < 8) :
    Same (mix l) (start a) (entrance a + k) := by
  have g := (compose h (entrance a + k)).1
  unfold active at g
  rw [selected h ha (reference_in a k hk)] at g
  exact g

theorem independent_word (h : Safe l) (ha : a ∈ l) :
    tape (mix l) (entrance a) = word (some a.right) := by
  rw [← (ready a).letters]
  apply List.map_congr_left
  intro k hk
  exact (match_single h ha k (List.mem_range.mp hk)).2

theorem read_choice (h : Safe l) (ha : a ∈ l) :
    bit (mix l) (entrance a + 7) = a.right := by
  unfold bit
  rw [(match_single h ha 7 (by decide)).2,start,(ready a).transfer _ 7 (by decide)]
  cases a.right <;> decide +kernel

theorem outside_windows (h : Safe l) (t : Nat)
    (clear : ∀ a ∈ l, t < contact a ∨ rejoin a ≤ t) : Same (mix l) seed t := by
  apply agree_trans (compose h t).1
  unfold active
  rcases cases_owner l (run seed t).p with e|⟨a,ha,_,e⟩
  · rw [e];exact ⟨rfl,rfl⟩
  rw [e]
  rcases clear a ha with early|late
  · exact (first_difference a).1 t early
  · exact same_time a t late

theorem combined_after (h : Safe l) (t : Nat)
    (done : ∀ a ∈ l, rejoin a ≤ t) : Same (mix l) seed t :=
  outside_windows h t (fun a ha => .inr (done a ha))

theorem combined_residue (h : Safe l) (t : Nat)
    (done : ∀ a ∈ l, rejoin a ≤ t) (z : Pt) :
    color (mix l) t z ≠ color seed t z ↔
      ∃ a ∈ l, sub (origin a) z ∈ scar a.right := by
  have c : color (mix l) t z = color (owner l z) t z := by
    rw [color,(compose h t).2]; rfl
  rw [c]
  constructor
  · intro ne
    rcases cases_owner l z with e|⟨a,ha,_,e⟩
    · exact False.elim (ne (by rw [e]))
    rw [e] at ne
    exact ⟨a,ha,(residue a t (done a ha) z).mp ne⟩
  · rintro ⟨a,ha,g⟩
    have hz : Inside a z :=
      of_decide_eq_true (List.all_eq_true.mp (scar_checked a.right).2.2.1 _ g)
    rw [selected h ha hz]
    exact (residue a t (done a ha) z).mpr g

theorem never_read (h : Safe l) (t : Nat)
    (done : ∀ a ∈ l, rejoin a ≤ t) (z : Pt)
    (ne : color (mix l) t z ≠ color seed t z) (u : Nat) (hu : t ≤ u) :
    (run (mix l) u).p ≠ z ∧ (run seed u).p ≠ z := by
  have d (a : Index) (ha : a ∈ l) := Nat.le_trans (done a ha) hu
  have g := combined_after h u d
  have e : (run (mix l) u).p = (run seed u).p := congrArg Prod.fst g.1
  have ne' := (combined_residue h u d z).mpr ((combined_residue h t done z).mp ne)
  have r : color (mix l) u (run (mix l) u).p = color seed u (run seed u).p := g.2
  rw [e] at r
  have m : (run seed u).p ≠ z := fun f => ne' (f ▸ r)
  exact ⟨fun f => m (e.symm.trans f),m⟩

end Sync.Multi
