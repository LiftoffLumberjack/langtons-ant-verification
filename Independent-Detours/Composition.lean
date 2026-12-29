import Result
/-! Disjoint local changes commute. A square sees the history of the single
walk assigned to its patch. No ordering of patches by time is needed. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

abbrev Inside (a : Index) (z : Pt) := sub (origin a) z ∈ cells
def Apart (a b : Index) : Prop := ∀ z, Inside a z → ¬ Inside b z
def Safe (l : List Index) := l.Pairwise Apart

def owner : List Index → Pt → Board
  | [], _ => seed
  | a::l, z => if Inside a z then start a else owner l z

def mix (l : List Index) : Board := fun z => owner l z z
def active (l : List Index) (t : Nat) : Board := owner l (run seed t).p

variable {l : List Index} {a : Index} {t : Nat} {z : Pt}

theorem selected (h : Safe l) (ha : a ∈ l) (hz : Inside a z) :
    owner l z = start a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨apart,ok⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with e|ha
    · subst b; rw [owner,ite_eq_left hz]
    · have no : ¬ Inside b z := fun m => apart a ha z m hz
      rw [owner,ite_eq_right no]
      exact ih ok ha

theorem cases_owner (l : List Index) (z : Pt) :
    owner l z = seed ∨ ∃ a ∈ l, Inside a z ∧ owner l z = start a := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [owner]
    split
    next hz => exact .inr ⟨a,List.mem_cons_self,hz,rfl⟩
    next =>
      rcases ih with h|⟨b,hb,g,e⟩
      · exact .inl h
      · exact .inr ⟨b,List.mem_cons_of_mem _ hb,g,e⟩

theorem reference_in (a : Index) (k : Nat) (hk : k < 8) :
    Inside a (run seed (entrance a + k)).p := by
  have g := ((ready a).window none k (by omega)).1
  rw [ref_board] at g
  unfold Inside
  rw [g,sub_add]
  exact local_run _ k hk

theorem local_or_same (a : Index) (t : Nat) :
    Same (start a) seed t ∨
      (Inside a (run seed t).p ∧ Inside a (run (start a) t).p) := by
  by_cases early : t < entrance a
  · left
    apply (first_difference a).1
    unfold contact
    omega
  by_cases late : entrance a + 8 ≤ t
  · exact .inl (after_eight a t late)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt early)
  have hk : k < 8 := by omega
  right
  refine ⟨reference_in a k hk,?_⟩
  unfold Inside start
  rw [((ready a).window _ k (by omega)).1,sub_add]
  exact local_run _ k hk

theorem unselected (h : Safe l) (ne : owner l z ≠ active l t) :
    Same (owner l z) seed t := by
  rcases cases_owner l z with e|⟨a,ha,_,e⟩
  · rw [e]; exact ⟨rfl,rfl⟩
  rw [e]
  rcases local_or_same a t with g|⟨g,_⟩
  · exact g
  exact False.elim (ne (e.trans (selected h ha g).symm))

theorem follows_owner (h : Safe l) (t : Nat) :
    owner l (run (active l t) t).p = active l t := by
  have same (g : Same (active l t) seed t) : owner l (run (active l t) t).p = active l t := by
    rw [show (run (active l t) t).p = (run seed t).p from congrArg Prod.fst g.1]
    rfl
  rcases cases_owner l (run seed t).p with e|⟨a,ha,_,e⟩
  · apply same; change active l t = seed at e; rw [e]; exact ⟨rfl,rfl⟩
  change active l t = start a at e
  rcases local_or_same a t with g|⟨_,g⟩
  · apply same; rw [e]; exact g
  rw [e]; exact selected h ha g

theorem visits (h : Safe l) (t : Nat) (z : Pt) :
    (run (active l t) t).p = z ↔ (run (owner l z) t).p = z := by
  by_cases e : owner l z = active l t
  · rw [e]
  constructor
  · intro eq
    exact False.elim (e (eq ▸ follows_owner h t))
  · intro eq
    have d : (run (owner l z) t).p = (run seed t).p :=
      congrArg Prod.fst (unselected h e).1
    exact False.elim (e (congrArg (owner l) (eq.symm.trans d)))

theorem advance {A B : Board} (h : Same A B t) : Here A (t+1) = Here B (t+1) := by
  have p : (run A t).p = (run B t).p := congrArg Prod.fst h.1
  have d : (run A t).d = (run B t).d := congrArg Prod.snd h.1
  simp only [Here,run,step,p,d,h.2]

theorem switch_owner (h : Safe l) (t : Nat) :
    Here (active l t) (t+1) = Here (active l (t+1)) (t+1) := by
  by_cases eq : active l t = active l (t+1)
  · rw [eq]
  have old : Same (active l t) seed (t+1) := unselected h eq
  have new : Same (active l (t+1)) seed t := unselected h (Ne.symm eq)
  exact old.1.trans (advance new).symm

theorem read_match (h : Safe l) (p : Here (mix l) t = Here (active l t) t)
    (c : ∀ z, (run (mix l) t).hits z = (run (owner l z) t).hits z) :
    Same (mix l) (active l t) t := by
  have q : (run (mix l) t).p = (run (active l t) t).p := congrArg Prod.fst p
  refine ⟨p,?_⟩
  rw [State.read,State.read,q,c]
  change ink (owner l _ _) _ = _
  rw [follows_owner h t]

theorem compose (h : Safe l) (t : Nat) :
    Same (mix l) (active l t) t ∧
    ∀ z, (run (mix l) t).hits z = (run (owner l z) t).hits z := by
  induction t with
  | zero => exact ⟨read_match h rfl (fun _ => rfl),fun _ => rfl⟩
  | succ t ih =>
    have p : (run (mix l) t).p = (run (active l t) t).p := congrArg Prod.fst ih.1.1
    have c (z : Pt) : (run (mix l) (t+1)).hits z = (run (owner l z) (t+1)).hits z := by
      simp only [hits_step,ih.2,p,visits h t z]
    exact ⟨read_match h ((advance ih.1).trans (switch_owner h t)) c,c⟩

end Sync.Multi
