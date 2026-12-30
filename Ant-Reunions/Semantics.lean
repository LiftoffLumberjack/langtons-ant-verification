import Geometry
/-! ## Relating the finite test to the poses at every integer time

The formula extends a highway to all integer times. For actual ants, only
blocks beginning after both certified onsets use this formula. -/

namespace ReunionGeometry

private def atIndex (w : List Pose) (i : Nat) : Pose :=
  w[i]?.getD ⟨0, 0, 'E'⟩

private def place (h : Drift) (p b k : Int) (a : Pose) : Pose :=
  ⟨p + a.x + k * u h, b + a.y + k * v h, a.heading⟩

/-- The canonical highway with spatial anchor (p,b) and clock G. -/
def highway (h : Drift) (p b G t : Int) : Pose :=
  place h p b ((t-G) / 104) (atIndex (walk h) ((t-G) % 104).toNat)

private def twice (h : Drift) := walk h ++ (walk h).map (shift h)

private def sample (h : Drift) (r i : Nat) :=
  (atIndex (walk h) i, atIndex (twice h) (r+i))

private theorem walk_length (h : Drift) : (walk h).length = 104 :=
  (walk_valid h).2.2.1

private theorem pairs_eq (h : Drift) (r : Nat) (hr : r < 104) :
    pairs h r = (List.range 104).map (sample h r) := by
  apply List.ext_getElem
  · simp only [pairs, List.length_zip, List.length_drop, List.length_append,
               List.length_map, List.length_range, walk_length]
    omega
  · intro i hi hj
    have hi' : i < 104 := by simpa using hj
    have hw : i < (walk h).length := by rw [walk_length]; omega
    have hw' : r+i < (twice h).length := by
      simp only [twice, List.length_append, List.length_map, walk_length]; omega
    dsimp only [pairs] at hi ⊢
    rw [List.getElem_zip, List.getElem_drop, List.getElem_map, List.getElem_range]
    simp only [sample, atIndex, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hw']
    rfl

private theorem place_shift (h : Drift) (p b k : Int) (a : Pose) :
    place h p b (k+1) a = place h p b k (shift h a) := by
  simp [place, shift, Int.add_mul]
  omega

private theorem second_sample (h : Drift) (p b G F : Int) (i : Nat) (hi : i < 104) :
    highway h p b F (G+i) =
    place h p b (winding (F-G)) (atIndex (twice h) (phase (F-G)+i)) := by
  have hr : phase (F-G) < 104 := by unfold phase; omega
  unfold highway
  by_cases hh : phase (F-G) + i < 104
  · have e1 : (G+i-F) / 104 = winding (F-G) := by unfold phase at hh; unfold winding; omega
    have e2 : ((G+i-F) % 104).toNat = phase (F-G)+i := by unfold phase at *; omega
    have hlt : phase (F-G) + i < (walk h).length := by rw [walk_length]; omega
    rw [e1, e2]
    unfold atIndex twice
    rw [List.getElem?_append_left hlt]
  · have e1 : (G+i-F) / 104 = winding (F-G) + 1 := by unfold phase at hh; unfold winding; omega
    have e2 : ((G+i-F) % 104).toNat = phase (F-G)+i-104 := by unfold phase at *; omega
    have hle : (walk h).length ≤ phase (F-G) + i := by rw [walk_length]; omega
    have hlt : phase (F-G) + i - 104 < (walk h).length := by rw [walk_length]; omega
    rw [e1, e2, place_shift]
    unfold atIndex twice
    rw [List.getElem?_append_right hle, walk_length, List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl

private theorem first_sample (h : Drift) (p b G : Int) (i : Nat) (hi : i < 104) :
    highway h p b G (G+i) = place h p b 0 (atIndex (walk h) i) := by
  unfold highway
  rw [show (G+i-G) / 104 = (0:Int) by omega, show ((G+i-G) % 104).toNat = i by omega]

private theorem match_sample (h : Drift) (p b G q c F : Int) (i : Nat) (hi : i < 104) :
    matchPose h (q-p) (c-b) (F-G) (sample h (phase (F-G)) i) = true ↔
    highway h p b G (G+i) = highway h q c F (G+i) := by
  rw [first_sample h p b G i hi, second_sample h q c G F i hi, matchPose, decide_eq_true_eq]
  simp only [place, sample, Pose.mk.injEq, Int.zero_mul, Int.add_zero]
  constructor
  · rintro ⟨he,hx,hy⟩
    exact ⟨by omega, by omega, he⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨he, by omega, by omega⟩

private def block (f : Int → Bool) (t : Int) :=
  (List.range 104).countP (fun i : Nat => f (t+i))

private theorem block_succ (f : Int → Bool) (hf : ∀ t, f (t+104) = f t) (t : Int) :
    block f t = block f (t+1) := by
  unfold block
  conv => lhs; arg 2; rw [show 104 = 103+1 from rfl, List.range_succ_eq_map]
  conv => rhs; arg 2; rw [show 104 = 103+1 from rfl, List.range_succ]
  rw [List.countP_cons, List.countP_map, List.countP_append, List.countP_singleton]
  have he : t+1+(103:Nat) = t+104 := by omega
  rw [he, hf]
  simp only [Function.comp_def, show t+((0:Nat):Int) = t by omega]
  congr 1
  apply List.countP_congr
  intro i _
  rw [show t+(i.succ:Int) = t+1+i by omega]

private theorem block_const (f : Int → Bool) (hf : ∀ t, f (t+104) = f t) (s t : Int) :
    block f s = block f t := by
  have forward (a : Int) (n : Nat) : block f a = block f (a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, block_succ f hf (a+n), show a+n+1 = a+(n.succ:Int) by omega]
  rcases Int.le_total s t with hs | hs
  · simpa only [show s+((t-s).toNat:Int) = t by omega] using forward s (t-s).toNat
  · simpa only [show t+((s-t).toNat:Int) = s by omega] using (forward t (s-t).toNat).symm

theorem highway_period (h : Drift) (p b G t : Int) :
    highway h p b G (t+104) = shift h (highway h p b G t) := by
  unfold highway
  rw [show (t+104-G) / 104 = (t-G) / 104 + 1 by omega,
      show (t+104-G) % 104 = (t-G) % 104 by omega]
  simp [place, shift, Int.add_mul, Int.add_assoc]

private theorem shift_inj (h : Drift) (a b : Pose) :
    shift h a = shift h b ↔ a = b := by
  cases a; cases b
  simp [shift]

/-- Every 104 consecutive equal-time comparisons have the stated count. -/
theorem count_block (h : Drift) (p b G q c F t : Int) :
    count h (q-p) (c-b) (F-G) =
      (List.range 104).countP (fun i : Nat =>
        decide (highway h p b G (t+i) = highway h q c F (t+i))) := by
  let f := fun s => decide (highway h p b G s = highway h q c F s)
  have hf (s : Int) : f (s+104) = f s := by
    simp only [f, highway_period, shift_inj]
  change count h (q-p) (c-b) (F-G) = block f t
  rw [← block_const f hf G t]
  unfold count block
  rw [pairs_eq h _ (by unfold phase; omega), List.countP_map]
  apply List.countP_congr
  intro i hi
  simp only [f, Function.comp_apply, decide_eq_true_eq]
  exact match_sample h p b G q c F i (List.mem_range.mp hi)

end ReunionGeometry

#print axioms ReunionGeometry.count_block
