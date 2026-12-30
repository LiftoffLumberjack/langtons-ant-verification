module

public import AntSurgery.Defs
import AntSurgery.Walk
import AntSurgery.Trail
import AntSurgery.Period

/-!
# When a walk is over

Lemma `ending` of the section "When a walk is over", and the two facts on the steady highway of the empty
grid that the section names.
-/

namespace AntSurgery

open Walk Trail

/-- Twice the value along an axis is the level, if the value grows by 4 on the way of one period. -/
theorem level_axis (h : Fin 4) (s : Int) (axis : s = 1 ∨ s = -1) (u : Square → Int)
    (which : u = (fun z => s * (z.1 + z.2)) ∨ u = fun z => s * (z.1 - z.2)) (four : u (drift h) = 4)
    (z : Square) : level h z = 2 * u z := by
  unfold level
  rcases axis with rfl | rfl <;> rcases which with rfl | rfl <;>
    match h with
    | 0 | 1 | 2 | 3 => simp only [drift] at four ⊢; omega

public section

/-- **Lemma 8.1.** Three periods of the highway far away from everything that the ant has visited before, and from the
black squares of the start that it has not visited by the end of these periods: then the ant stays on it. -/
theorem ending (S : List Square) (T p : Nat)
    (turns : ∀ i, i < 312 → reads (start S) (T + i) = reads (start []) (9977 + p + i))
    (s : Int) (axis : s = 1 ∨ s = -1) (u : Square → Int)
    (which : u = (fun z => s * (z.1 + z.2)) ∨ u = fun z => s * (z.1 - z.2))
    (moves : u (run (T + 104) (start S)).pos = u (run T (start S)).pos + 4)
    (old : ∀ z ∈ S, (∀ n, n < T + 312 → (run n (start S)).pos ≠ z) →
      u z + 9 < u (run (T + 312) (start S)).pos)
    (seen : ∀ n, n < T → u (run n (start S)).pos + 9 < u (run (T + 312) (start S)).pos) :
    Highway (start S) := by
  have cols : ∀ i, i < 312 → reads (start S) (T + i) = colour (p + i) := by
    intro i hi
    rw [turns i hi, Nat.add_assoc, empty_colours]
  obtain ⟨h, head⟩ := trail_dir p (run T (start S)).dir
  have way := follow (start S) T p 312 h head cols 104 (by omega)
  rw [trail_add] at way
  unfold plus at way
  have four : u (drift h) = 4 := by
    rcases which with rfl | rfl <;> rcases axis with rfl | rfl <;> simp only at moves way ⊢ <;> omega
  have twice := level_axis h s axis u which four
  have all := stays_unseen S T p 312 h (Nat.le_refl _) head cols
    (fun z hz fresh => by rw [twice, twice]; have := old z hz fresh; omega)
    (fun n hn => by rw [twice, twice]; have := seen n hn; omega)
  refine ⟨T + (104 - p % 104), fun i => ?_⟩
  rw [Nat.add_assoc, all, empty_colours]
  unfold colour
  congr 1
  omega

end

/-- The way of the ant on the empty grid from step 9,977 on. -/
theorem empty_way (n : Nat) :
    (run (9977 + n) (start [])).pos.1 = (run 9977 (start [])).pos.1 + (trail 3 n).1.1 ∧
      (run (9977 + n) (start [])).pos.2 = (run 9977 (start [])).pos.2 + (trail 3 n).1.2 := by
  have head : (trail 3 0).2 = (run 9977 (start [])).dir := by rw [empty_begin.1]; rfl
  have way := follow (start []) 9977 0 n 3 head
    (fun i _ => by rw [Nat.zero_add]; exact empty_colours i) n (Nat.le_refl n)
  have zero : (trail 3 0).1 = (0, 0) := rfl
  rw [Nat.zero_add, zero] at way
  simp only [Int.sub_zero] at way
  exact ⟨way.1, way.2.1⟩

public section

/-- The first fact, on the empty grid: from step 9,977 on the ant never falls back by more than 9 values
along the axis of its shift, which is `-(x + y)` here. -/
theorem reference_falls (i j : Nat) (le : i ≤ j) :
    val (run (9977 + j) (start [])).pos ≤ val (run (9977 + i) (start [])).pos + 9 := by
  have a := empty_way i
  have b := empty_way j
  have back := falls 3 j i le
  have three : ∀ z, level 3 z = -2 * z.1 + -2 * z.2 := fun _ => rfl
  rw [three, three] at back
  unfold val
  omega

/-- The second fact, on the empty grid: from step 10,705 on, a square that was read before was read at
most 116 steps ago. (Shortly after step 9,977 the ant still meets older squares of its first steps.) -/
theorem reference_again (n j : Nat) (late : 728 ≤ j) (before : n < 9977 + j)
    (same : (run n (start [])).pos = (run (9977 + j) (start [])).pos) :
    ∃ k, k < 9977 + j ∧ 9977 + j ≤ k + 116 ∧ (run k (start [])).pos = (run (9977 + j) (start [])).pos := by
  have b := empty_way j
  have move : ∀ l, (run (9977 + l) (start [])).pos = (run (9977 + j) (start [])).pos ↔
      (trail 3 l).1 = (trail 3 j).1 := by
    intro l
    have a := empty_way l
    rw [Prod.ext_iff, Prod.ext_iff]
    omega
  rcases again 3 j (by omega) with ⟨k, hk, near, sq, _, _⟩ | ⟨none, _⟩
  · exact ⟨9977 + k, by omega, by omega, (move k).mpr sq⟩
  · exfalso
    by_cases early : n < 9977
    · have low := empty_begin.2.2.1 n early
      have high := empty_begin.2.2.2
      have back := reference_falls 728 j late
      rw [same] at low
      omega
    · obtain ⟨l, rfl⟩ : ∃ l, n = 9977 + l := ⟨n - 9977, by omega⟩
      rw [move] at same
      by_cases window : j ≤ l + 312
      · exact none l (by omega) window same
      · exact apart 3 l j (by omega) same

end

end AntSurgery
