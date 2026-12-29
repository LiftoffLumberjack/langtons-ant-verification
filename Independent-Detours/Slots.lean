import Population
/-! Phase zero has disjoint ten-site footprints at every pair of distinct slots.
The choices on a finite list of slots can be read back from the actual turns. -/
namespace Sync.Multi
open Ant
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Slot := Nat × Nat
def place (p : Slot) (b : Bool) : Index := ⟨p.1,p.2,false,b⟩
def pos (a : Index) : Slot := (a.i,a.j)
def begins (p : Slot) := 51517 + 7304*p.1 + 7336*p.2 + 256*((p.1+p.2)*(p.1+p.2))
def finish (p : Slot) := begins p + 8
def plan (ps : List Slot) (w : List Bool) := List.zipWith place ps w
def encode (ps : List Slot) (w : List Bool) := mix (plan ps w)
def sample (p : Slot) (B : Board) := bit B (begins p + 7)
def readback (ps : List Slot) (B : Board) := ps.map (fun p => sample p B)

theorem place_time (p : Slot) (b : Bool) : entrance (place p b) = begins p := by
  rw [entrance_formula]; rfl

theorem place_origin (p : Slot) (b : Bool) :
    origin (place p b) = (24+4*(p.1:Int),52+4*(p.1:Int)+4*(p.2:Int)) := by
  simp [place,origin,anchor,args,left,low,L.atP]

theorem in_box {p : Slot} {b : Bool} {z : Pt} (m : Inside (place p b) z) :
    24 + 4*(p.1:Int) ≤ z.1 ∧ z.1 ≤ 27 + 4*(p.1:Int) ∧
    51 + 4*(p.1:Int) + 4*(p.2:Int) ≤ z.2 ∧ z.2 ≤ 53 + 4*(p.1:Int) + 4*(p.2:Int) := by
  have check : cells.all (fun v => decide
      (0 ≤ v.1 ∧ v.1 ≤ 3 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1)) = true := by decide
  have g := of_decide_eq_true (List.all_eq_true.mp check _ m)
  simp only [sub,place_origin] at g
  omega

theorem apart_slots {p q : Slot} (ne : p ≠ q) (b c : Bool) :
    Apart (place p b) (place q c) := by
  intro z h k
  have u := in_box h
  have v := in_box k
  apply ne
  apply Prod.ext <;> omega

variable {ps : List Slot} {w : List Bool}

theorem in_plan {a : Index} (ha : a ∈ plan ps w) :
    ∃ p ∈ ps, ∃ b, a = place p b := by
  induction ps generalizing w with
  | nil => simp [plan] at ha
  | cons p ps ih =>
    cases w with
    | nil => simp [plan] at ha
    | cons b w =>
      change a ∈ place p b :: plan ps w at ha
      rcases List.mem_cons.mp ha with e|g
      · exact ⟨p,List.mem_cons_self,b,e⟩
      obtain ⟨q,m,v,u⟩ := ih g
      exact ⟨q,List.mem_cons_of_mem _ m,v,u⟩

theorem plan_safe (nd : ps.Nodup) (w : List Bool) : Safe (plan ps w) := by
  induction ps generalizing w with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨out,ok⟩ := List.nodup_cons.mp nd
    cases w with
    | nil => exact List.Pairwise.nil
    | cons b w =>
      change Safe (place p b :: plan ps w)
      refine List.pairwise_cons.mpr ⟨?_,ih ok w⟩
      intro a ha
      obtain ⟨q,hq,c,rfl⟩ := in_plan ha
      exact apart_slots (p:=p) (q:=q) (fun e => out (e.symm ▸ hq)) b c

theorem plan_size (hw : w.length = ps.length) : (plan ps w).length = ps.length := by
  simp [plan,hw]

theorem at_slot (p : Slot) (hp : p ∈ ps) (hw : w.length = ps.length) :
    ∃ b, place p b ∈ plan ps w := by
  induction ps generalizing w with
  | nil => simp at hp
  | cons q ps ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at hw
      change ∃ c, place p c ∈ place q b :: plan ps w
      rcases List.mem_cons.mp hp with rfl|hm
      · exact ⟨b,List.mem_cons_self⟩
      obtain ⟨c,hc⟩ := ih hm hw
      exact ⟨c,List.mem_cons_of_mem _ hc⟩

theorem sample_ok (nd : ps.Nodup) {p : Slot} {b : Bool}
    (h : place p b ∈ plan ps w) : sample p (encode ps w) = b := by
  have g := read_choice (plan_safe nd w) h
  rw [place_time] at g
  exact g

theorem decode_ok (nd : ps.Nodup) (hw : w.length = ps.length) :
    readback ps (encode ps w) = w := by
  suffices f : ∀ (qs : List Slot) (u : List Bool), u.length = qs.length →
      (∀ a ∈ plan qs u, a ∈ plan ps w) → readback qs (encode ps w) = u from
    f ps w hw (fun _ g => g)
  intro qs
  induction qs with
  | nil =>
    intro u h _
    cases u with
    | nil => rfl
    | cons => simp at h
  | cons p qs ih =>
    intro u h sublist
    cases u with
    | nil => simp at h
    | cons b u =>
      change ∀ a ∈ place p b :: plan qs u, a ∈ plan ps w at sublist
      change sample p (encode ps w) :: readback qs (encode ps w) = b :: u
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [sample_ok nd (sublist _ List.mem_cons_self),
          ih u h (fun a ha => sublist a (List.mem_cons_of_mem _ ha))]

theorem injective (nd : ps.Nodup) {u v : List Bool} (hu : u.length = ps.length)
    (hv : v.length = ps.length) (eq : encode ps u = encode ps v) : u = v := by
  rw [← decode_ok nd hu,eq,decode_ok nd hv]

end Sync.Multi
