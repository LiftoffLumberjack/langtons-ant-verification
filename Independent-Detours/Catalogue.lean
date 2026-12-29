import PairClock
/-! Enumerate all binary assignments without identifying any two boards. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem words_mem (k : Nat) (w : List Bool) : w ∈ tapes k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [tapes]
  | succ k ih =>
    cases w with
    | nil => simp [tapes]
    | cons b u => cases b <;> simp [tapes,ih]

theorem words_unique (k : Nat) : (tapes k).Nodup := by
  induction k with
  | zero => simp [tapes]
  | succ k ih =>
    rw [tapes,List.nodup_append]
    have g (b : Bool) : ((tapes k).map (b :: ·)).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} ne eq => ne (List.cons.inj eq).2) ih
    refine ⟨g false,g true,?_⟩
    intro a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    simp

def catalogue (ps : List Slot) : List Board := (tapes ps.length).map (encode ps)
def allTurns (l : List Board) (T : Nat) := ∀ A ∈ l, ∀ B ∈ l, agrees A B T
def allMoves (l : List Board) (T : Nat) := ∀ A ∈ l, ∀ B ∈ l, clockAgree A B T
def allDone (ps : List Slot) (T : Nat) := ∀ p ∈ ps, finish p ≤ T

variable {ps : List Slot} {A : Board} {T : Nat}

theorem catalogue_mem : A ∈ catalogue ps ↔ ∃ w, w.length = ps.length ∧ encode ps w = A := by
  simp only [catalogue,List.mem_map,words_mem]

theorem count (ps : List Slot) : (catalogue ps).length = 2^ps.length := by
  rw [catalogue,List.length_map,n_tapes]

theorem unique (nd : ps.Nodup) : (catalogue ps).Nodup := by
  rw [catalogue,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (words_unique _)
  intro u v hu hv ne eq
  exact ne (injective nd ((words_mem _ _).mp hu) ((words_mem _ _).mp hv) eq)

theorem uniform_read (nd : ps.Nodup) (b : Bool) (p : Slot) (hp : p ∈ ps) :
    sample p (encode ps (List.replicate ps.length b)) = b := by
  have e := decode_ok nd (List.length_replicate (a:=b) (n:=ps.length))
  have hm : sample p (encode ps (List.replicate ps.length b)) ∈
      readback ps (encode ps (List.replicate ps.length b)) := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [e] at hm
  exact (List.mem_replicate.mp hm).2

theorem uniform_in (ps : List Slot) (b : Bool) :
    encode ps (List.replicate ps.length b) ∈ catalogue ps :=
  catalogue_mem.mpr ⟨_,List.length_replicate,rfl⟩

theorem common_needed (nd : ps.Nodup) (h : allTurns (catalogue ps) T) :
    allDone ps T := by
  intro p hp
  have d := h _ (uniform_in ps false) _ (uniform_in ps true)
  apply necessary d p hp
  rw [uniform_read nd false p hp, uniform_read nd true p hp]
  decide

theorem common_suffices (nd : ps.Nodup) (h : allDone ps T) :
    allMoves (catalogue ps) T := by
  intro A ha B hb t ht
  obtain ⟨u,_,rfl⟩ := catalogue_mem.mp ha
  obtain ⟨v,_,rfl⟩ := catalogue_mem.mp hb
  exact together (joined ps nd u h t ht) (joined ps nd v h t ht)

theorem common_clock (nd : ps.Nodup) (T : Nat) :
    (allTurns (catalogue ps) T ↔ allDone ps T) ∧
    (allMoves (catalogue ps) T ↔ allDone ps T) := by
  have g (h : allMoves (catalogue ps) T) : allTurns (catalogue ps) T :=
    fun _ ha _ hb t ht => (h _ ha _ hb t ht).2
  exact ⟨⟨common_needed nd,fun d => g (common_suffices nd d)⟩,
    ⟨fun m => common_needed nd (g m),common_suffices nd⟩⟩

theorem common_residue (nd : ps.Nodup) (d : allDone ps T) (ha : A ∈ catalogue ps) :
    ∃ xs : List Pt, xs.length = 3*ps.length ∧ xs.Nodup ∧
      ∀ t ≥ T, ∀ z, (color A t z ≠ color seed t z ↔ z ∈ xs) ∧
        (z ∈ xs → (run A t).p ≠ z ∧ (run seed t).p ≠ z) := by
  obtain ⟨w,hw,rfl⟩ := catalogue_mem.mp ha
  have done (a : Index) (ha : a ∈ plan ps w) : rejoin a ≤ T := by
    obtain ⟨p,hp,b,rfl⟩ := in_plan ha
    have g := d p hp
    unfold finish at g
    rw [rejoin,place_time]
    split <;> omega
  have e := exact_residual_count (plan_safe nd w) T done
  rw [plan_size hw] at e
  exact e

theorem catalogue_valid (nd : ps.Nodup) (d : allDone ps T) (ha : A ∈ catalogue ps) :
    HasCount A (13+3*ps.length) ∧ Covers A ∧ Bounded A ∧ clockAgree A seed T := by
  obtain ⟨w,hw,rfl⟩ := catalogue_mem.mp ha
  have safe := plan_safe nd w
  have sz := black_count safe
  rw [plan_size hw] at sz
  exact ⟨sz,combined_cover safe,combined_bounds safe,joined ps nd w d⟩

end Sync.Multi
