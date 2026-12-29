import Consequences
/-! Count the changed sites twice, at time zero and after synchronization. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def added (b : Bool) := shape (some b)
def offsets (f : Bool → List Pt) (l : List Index) : List Pt :=
  l.flatMap fun a => (f a.right).map (add (origin a))

def Good (f : Bool → List Pt) : Prop :=
  ∀ b, (f b).length = 3 ∧ (f b).Nodup ∧ ∀ z ∈ f b, z ∈ cells

theorem good_added : Good added := by
  intro b
  refine ⟨?_,?_,fun z hz => (fresh (some b) hz).1⟩ <;> cases b <;> decide
theorem good_scar : Good scar := by
  intro b
  have s := scar_checked b
  exact ⟨s.1,s.2.1,fun z hz => of_decide_eq_true (List.all_eq_true.mp s.2.2.1 z hz)⟩

variable {l : List Index} {f : Bool → List Pt}

theorem translated_mem (a : Index) (z : Pt) :
    z ∈ (f a.right).map (add (origin a)) ↔ sub (origin a) z ∈ f a.right := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    rwa [sub_add]
  · exact fun h => List.mem_map.mpr ⟨_,h,add_sub _ _⟩

theorem offsets_mem (f : Bool → List Pt) (l : List Index) (z : Pt) :
    z ∈ offsets f l ↔ ∃ a ∈ l, sub (origin a) z ∈ f a.right := by
  simp only [offsets,List.mem_flatMap,translated_mem]

theorem offsets_size (g : Good f) (l : List Index) :
    (offsets f l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((_ ++ offsets f l) : List Pt).length = _
    rw [List.length_append,List.length_map,ih,(g _).1,List.length_cons]; omega

theorem offsets_distinct (g : Good f) (h : Safe l) : (offsets f l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨apart,ok⟩ := List.pairwise_cons.mp h
    rw [offsets,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih ok,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} ne eq => ne ((add_eq _ x y).mp eq)) (g _).2.1
    · intro x hx y hy eq
      subst y
      obtain ⟨b,hb,g'⟩ := (offsets_mem f l x).mp hy
      exact apart b hb x ((g _).2.2 _ ((translated_mem a x).mp hx)) ((g _).2.2 _ g')

theorem patch_white {a : Index} {z : Pt} (hz : Inside a z) : z ∉ marks := by
  have b := (ready a).blank _ hz
  rw [add_sub] at b
  exact of_decide_eq_false b

def initial (l : List Index) := offsets added l ++ marks
def HasCount (B : Board) (n : Nat) :=
  ∃ xs : List Pt, xs.length = n ∧ xs.Nodup ∧ B = fun z => decide (z ∈ xs)

theorem initial_iff (h : Safe l) (z : Pt) :
    mix l z = true ↔ z ∈ initial l := by
  unfold mix initial
  rw [List.mem_append,offsets_mem]
  constructor
  · intro v
    rcases cases_owner l z with e|⟨a,ha,_,e⟩
    · rw [e] at v
      exact .inr (of_decide_eq_true v)
    rw [e,start_iff,sites,mem_at] at v
    exact v.imp_left fun hz => ⟨a,ha,hz⟩
  · rintro (⟨a,ha,hz⟩|hm)
    · rw [selected h ha ((good_added _).2.2 _ hz),start_iff,sites,mem_at]
      exact .inl hz
    · rcases cases_owner l z with e|⟨a,_,hz,_⟩
      · rw [e];exact decide_eq_true hm
      · exact False.elim (patch_white hz hm)

theorem black_count (h : Safe l) : HasCount (mix l) (13+3*l.length) := by
  refine ⟨initial l,?_,?_,?_⟩
  · rw [initial,List.length_append,offsets_size good_added,thirteen.1,Nat.add_comm]
  · rw [initial,List.nodup_append]
    refine ⟨offsets_distinct good_added h,thirteen.2,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨a,_,hz⟩ := (offsets_mem _ _ _).mp hx
    exact patch_white ((good_added a.right).2.2 _ hz) hy
  · funext z
    exact Bool.eq_iff_iff.mpr ((initial_iff h z).trans decide_eq_true_iff.symm)

theorem exact_residual_count (h : Safe l) (T : Nat) (done : ∀ a ∈ l, rejoin a ≤ T) :
    ∃ xs : List Pt, xs.length = 3*l.length ∧ xs.Nodup ∧
      ∀ t ≥ T, ∀ z, (color (mix l) t z ≠ color seed t z ↔ z ∈ xs) ∧
        (z ∈ xs → (run (mix l) t).p ≠ z ∧ (run seed t).p ≠ z) := by
  refine ⟨offsets scar l,offsets_size good_scar l,offsets_distinct good_scar h,?_⟩
  intro t ht z
  have d (a : Index) (ha : a ∈ l) := Nat.le_trans (done a ha) ht
  have e := (combined_residue h t d z).trans (offsets_mem scar l z).symm
  exact ⟨e,fun p => never_read h t d z (e.mpr p) t (Nat.le_refl _)⟩

end Sync.Multi
