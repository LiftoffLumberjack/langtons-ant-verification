import Residue
/-! A converse valid for arbitrary covers. Direction changes alone suffice
for recovering the entire initial board when recorded from time zero. -/
namespace Sync
open Ant
set_option maxHeartbeats 2000000
def bit (B : Board) (t : Nat) := (run B t).read B

theorem states_of_turns (A B : Board) (h : ∀ t, bit A t = bit B t) (t : Nat) :
    run A t = run B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have r : (run A t).read A = (run B t).read B := h t
    rw [ih] at r
    simp only [run,step,r,ih]

theorem ink_inj {b c : Bool} (n : Nat) (h : ink b n = ink c n) : b = c := by
  induction n with
  | zero => exact h
  | succ k ih =>
    simp [ink] at h
    exact ih h

theorem recover {A B : Board} (cover : Covers A) (h : ∀ t, bit A t = bit B t) : A = B := by
  apply funext
  intro q
  obtain ⟨t,v⟩ := cover q
  have u := h t
  rw [bit,bit,← states_of_turns A B h t,State.read,State.read,v] at u
  exact ink_inj _ u

def tapes : Nat → List (List Bool)
 | 0 => [[]]
 | n+1 => ((tapes n).map (false :: ·)) ++ ((tapes n).map (true :: ·))

theorem n_tapes (n : Nat) : (tapes n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tapes,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

/- Read the first n turns backwards, purely for ease of recursion. -/
def code : Nat → Board → List Bool
 | 0,_ => []
 | n+1,B => bit B n :: code n B

theorem in_tapes (T : Nat) (B : Board) : code T B ∈ tapes T := by
  induction T with
  | zero => simp [code,tapes]
  | succ n ih =>
    rw [tapes,code,List.mem_append]
    cases bit B n
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem code_eq {A B : Board} {T : Nat} (h : code T A = code T B) :
    ∀ t < T, bit A t = bit B t := by
  induction T with
  | zero => intro t ht; omega
  | succ n ih =>
    simp only [code,List.cons.injEq] at h
    intro t ht
    by_cases e : t = n
    · rw [e]; exact h.1
    · exact ih h.2 t (by omega)

def agrees (A B : Board) (T : Nat) := ∀ t ≥ T, bit A t = bit B t

theorem code_unique {A B W : Board} {T : Nat} (cover : Covers A)
    (ha : agrees A W T) (hb : agrees B W T) (e : code T A = code T B) : A = B := by
  apply recover cover
  intro t
  by_cases k : t < T
  · exact code_eq e _ k
  exact (ha _ (by omega)).trans (hb _ (by omega)).symm

theorem different_codes {l : List Board} {T : Nat} {W : Board} (nd : l.Nodup)
    (h : ∀ B ∈ l, Covers B ∧ agrees B W T) : (l.map (code T)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    have hr (b) (m : b ∈ l) := h b (List.mem_cons_of_mem _ m)
    refine ⟨?_,ih nd.2 hr⟩
    intro m
    obtain ⟨b,hb,he⟩ := List.mem_map.mp m
    have eq := code_unique (hr _ hb).1 (hr _ hb).2 (h a (by simp)).2 he
    exact nd.1 (eq ▸ hb)

theorem fixed_time_bound (l : List Board) (T : Nat) (W : Board)
    (nd : l.Nodup) (h : ∀ B ∈ l, Covers B ∧ agrees B W T) :
    l.length ≤ 2^T := by
  have sublist : l.map (code T) ⊆ tapes T := by
    intro z hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    exact in_tapes _ _
  have le := (different_codes nd h).length_le_of_subset sublist
  rw [List.length_map,n_tapes] at le
  exact le
end Sync
