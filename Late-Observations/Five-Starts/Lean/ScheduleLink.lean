import Join

/-!
The certified schedules list all late starts of RLRLRRLL. We may discard
any finite number of initial batches and move the observation threshold
past their last entries. The threshold can depend on the chosen board.
-/
namespace Earlier.Readout

def Late (n : Int) (times : Int → List Int) (K : Int) : Prop :=
  ∃ N : Nat, ∀ t : Nat, N ≤ t →
    (Mark.flag n t = true ↔ ∃ k : Int, K ≤ k ∧ (t : Int) ∈ times k)

private def past (K : Int) := (256*(K*K) + 1192*K + 1001).toNat

private theorem beyond {K k : Int} {t : Nat} (ht : past K ≤ t) (hk : 0 ≤ k)
    (b : (t : Int) ≤ 256*(k*k) + 1192*k + 1000) : K ≤ k := by
  by_cases h : K ≤ k
  · exact h
  have := Mark.square_mono hk (show k ≤ K by omega)
  unfold past at ht
  omega

theorem late_seven {n K : Int} (hn : n ∈ indices) (hk : 40 ≤ K) :
    Late n (Mark.times n) K := by
  obtain ⟨⟨N, upper⟩, lower⟩ := Mark.all_schedules n hn
  refine ⟨N + past K, ?_⟩
  intro t ht
  constructor
  · intro e
    obtain ⟨k,h0,hm⟩ := upper t (by omega) e
    refine ⟨k, ?_, hm⟩
    obtain ⟨x,hx,hv⟩ := List.mem_map.mp hm
    have w := Mark.window h0 (Mark.bounds n hn x hx)
    exact beyond (t:=t) (by omega) h0 (by omega)
  · rintro ⟨k,h,hm⟩
    obtain ⟨s,hs,he⟩ := lower k (by omega) _ hm
    have e : s = t := by omega
    exact e ▸ he

theorem late_positive (j : Nat) :
    ∃ (z : Int) (o : Bool), 10 ≤ z ∧ Ant.param j = 4*z + (if o then -2 else 0) ∧
      ∀ K : Int, z+60 ≤ K → Late (j:Int) (fun k => Ant.Mark.times o k z) K := by
  obtain ⟨z,o,hz,eq,N,hs⟩ := Ant.Mark.family_schedule j
  refine ⟨z,o,hz,eq,?_⟩
  intro K hk
  refine ⟨N + past K, ?_⟩
  intro t ht
  rw [Mark.flags_eq, hs t (by omega)]
  constructor
  · rintro ⟨k,h,hm⟩
    have w := Ant.Mark.window hz (by omega) hm
    exact ⟨k, beyond (t:=t) (by omega) (by omega) (by omega), hm⟩
  · rintro ⟨k,h,hm⟩
    exact ⟨k,by omega,hm⟩

end Earlier.Readout
