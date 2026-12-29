import Forever
/-! Exact entrance clocks and the ten local histories from the kernel-checked chart. -/
namespace Sync
open Ant
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def left (b : Bool) : L := ⟨if b then 26 else 24, 4, 0⟩
def low (b : Bool) : L := ⟨if b then 54 else 52, 4, 4⟩
def clock (b : Bool) : Q :=
  if b then ⟨55201,7560,7592,256,512,256⟩ else ⟨51517,7304,7336,256,512,256⟩
def anchor (b : Bool) (r : Args) : Pt := ((left b).atP r, (low b).atP r)
def atCell (b : Bool) (p : Pt) :=
  forms atlas ((left b).shift p.1) ((low b).shift p.2)

def separated (q : Q) (e : Event Q) :=
  (e.t.shift 1).le q || q.le e.t
def auditCell (b : Bool) (p : Pt) : Bool :=
  let l := atCell b p
  stable ((left b).shift p.1) ((low b).shift p.2) &&
  l.all (separated (clock b)) &&
  decide (l.countP (fun e => (e.t.shift 1).le (clock b)) = old p ∧ l.length = total p)
def checkRegion (b : Bool) : Bool :=
  (Q.const 1).le (clock b) && cells.all (auditCell b) &&
  (atCell b (1,0)).any (fun e => decide (e.t = clock b ∧ e.d = .w))

theorem two_checks (b : Bool) : checkRegion b = true := by
  cases b <;> decide +kernel

theorem compare_event (q : Q) (e : Event Q) (r : Args) (h : separated q e) :
    decide ((project r e).t < q.atP r) = (e.t.shift 1).le q := by
  change decide (e.t.atP r < q.atP r) = _
  by_cases h1 : (e.t.shift 1).le q = true
  · have v := Q.le_ev _ _ r h1
    rw [Q.shift_ev] at v
    rw [h1,decide_eq_true (by omega)]
  · have h2 := (Bool.or_eq_true_iff.mp h).resolve_left h1
    have v := Q.le_ev _ _ r h2
    simp [show ¬ e.t.atP r < q.atP r from by omega,show (e.t.shift 1).le q = false from Bool.eq_false_iff.mpr h1]

theorem count_prior (q : Q) (l : List (Event Q)) (r : Args) (h : l.all (separated q)) :
    prior (l.map (project r)) (q.atP r) = l.countP (fun e => (e.t.shift 1).le q) := by
  unfold prior
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.countP_cons,List.countP_cons, ih h.2]
    simp only [compare_event q e r h.1]

theorem atlas_row (b : Bool) (r : Args) (p : Pt) (hp : p ∈ cells) :
    chart atlas (add (anchor b r) p) = (atCell b p).map (project r) ∧
    prior (chart atlas (add (anchor b r) p)) ((clock b).atP r) = old p ∧
    (chart atlas (add (anchor b r) p)).length = total p := by
  have ok := two_checks b
  simp only [checkRegion,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.1.2 p hp
  simp only [auditCell,Bool.and_eq_true,decide_eq_true_eq] at h
  have row := forms_ok atlas h.1.1 r
  simp only [L.shift_ev] at row
  have he : chart atlas (add (anchor b r) p) = (atCell b p).map (project r) := row
  rw [he,count_prior _ _ _ h.1.2, List.length_map]
  exact ⟨rfl,h.2⟩

theorem clock_nat (b : Bool) (r : Args) :
    (((clock b).atP r).toNat : Int) = (clock b).atP r := by
  have h := two_checks b
  simp only [checkRegion,Bool.and_eq_true] at h
  have he := Q.le_ev _ _ r h.1.1
  simp only [Q.const_ev] at he
  omega

theorem region (b : Bool) (r : Args) : Ready (anchor b r) ((clock b).atP r).toNat := by
  have check := two_checks b
  simp only [checkRegion,Bool.and_eq_true] at check
  obtain ⟨e,he,test⟩ := List.any_eq_true.mp check.2
  simp only [decide_eq_true_eq] at test
  have here : project r e ∈ chart atlas (add (anchor b r) (1,0)) := by
    rw [(atlas_row b r (1,0) (by decide)).1]
    exact List.mem_map.mpr ⟨_,he,rfl⟩
  have t : (project r e).t = (((clock b).atP r).toNat : Int) := by
    rw [clock_nat]; exact congrArg (fun x : Q => x.atP r) test.1
  have atStart := (correctness.fits _).unique _ _ here t
  refine ⟨atStart.1.symm,atStart.2.symm.trans test.2,?_,?_,?_⟩
  · intro p hp
    have ge : 0 ≤ p.1 := by
      have : cells.all (fun z => decide (0 ≤ z.1)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this p hp)
    have hu := r.hu
    unfold add anchor
    refine (clear ?_).1
    right; left
    cases b <;> simp [left,L.atP] <;> omega
  · intro p hp
    rw [(correctness.fits _).hits,clock_nat]
    exact (atlas_row b r p hp).2.1
  · exact fun p hp => (atlas_row b r p hp).2.2
end Sync
