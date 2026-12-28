import WordCheck
import Theorem

namespace Ant.Mark
set_option maxHeartbeats 3000000

def matchesAt (B : Board) (t : Nat) : List Bool → Bool
 | [] => true
 | b::bs => decide (readAt B t = b) && matchesAt B (t+1) bs

def Recurrent (B : Board) (g : Nat) : Prop :=
 ∀ N : Nat, ∃ t ≥ N, matchesAt B t letters = true ∧ matchesAt B (t+g) letters = true

def Largest (B : Board) (g : Nat) : Prop :=
 Recurrent B g ∧ ∀ d, Recurrent B d → d ≤ g

def time (k z b c f : Int) := b*k + f*z + c + 256*k*k
def times (o : Bool) (k z : Int) : List Int :=
 if o then
    [time k z 728 (-626) (-48),time k z 984 (-354) (-48),
     time k z 984 (-122) (-80),time k z 984 (-78) (-80),
     time k z 856 (-492) (-48),time k z 920 (-331) (-48)]
 else
    [time k z 728 (-682) (-48),time k z 984 (-346) (-48),
     time k z 728 (-558) (-80),time k z 728 (-514) (-80),
     time k z 856 (-548) (-48),time k z 920 (-387) (-48)]
def first (o : Bool) (k z : Int) :=
 if o then time k z 984 (-122) (-80) else time k z 728 (-558) (-80)
def last (o : Bool) (k z : Int) :=
 if o then time k z 984 (-354) (-48) else time k z 728 (-682) (-48)

@[simp] theorem stamp_ev (k z : L) (b c f : Int) (r : Args) :
 (stamp k z b c f).atP r = time (k.atP r) (z.atP r) b c f := by
 simp [stamp,time]

theorem sched_ev (o : Bool) (k z : L) (r : Args) :
 (schedule o k z).map (fun p => p.atP r) = times o (k.atP r) (z.atP r) := by
 cases o <;> simp [schedule,times]

variable {A : Atlas} {B : Board} {x y z : L} {o goal : Bool} {a : Event Q} {t : Nat}

theorem probe_ok (r : Args) (valid : Valid B (chart A (z.atP r))) (bs : List Bool)
    (h : probe A z goal bs x y a)
    (m : project r a ∈ chart A (z.atP r) (x.atP r,y.atP r))
    (ht : a.t.atP r = t) : matchesAt B t bs = goal := by
 induction bs generalizing t x y a with
 | nil => simpa [probe,matchesAt] using h.symm
 | cons b bs ih =>
   have color : a.b = readAt B t := ((valid.fits t).matching valid m ht).2.2
   rw [matchesAt,← color]
   by_cases eq : a.b = b
   · simp only [probe,if_pos eq,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
     obtain ⟨s,e,hm,et,hh⟩ := h
     simp only [eq,decide_true,Bool.true_and]
     apply ih hh
     · rw [forms_ok A s r]
       exact List.mem_map_of_mem hm
     · simp [et,ht]
   · simp [probe,eq] at h
     simp [eq,h]

theorem inside {q : L} (r : Args) (h : small q z) :
    -(4*z.atP r+120) ≤ q.atP r ∧ q.atP r ≤ 4*z.atP r+120 := by
 simp only [small,Bool.and_eq_true] at h
 have a := L.below_ev _ r _ h.1
 have b := L.above_ev _ r _ h.2
 simp only [L.minus_ev,L.plus_ev,L.times_ev] at a b
 omega

theorem classify (r : Args) (valid : Valid B (chart A (z.atP r)))
    (h : test A o x y z) (m : (x.atP r,y.atP r) = (run B t).p)
    (hit : matchesAt B t letters) :
    (-(4*z.atP r+120) ≤ (run B t).p.1 ∧ (run B t).p.1 ≤ 4*z.atP r+120 ∧
     -(4*z.atP r+120) ≤ (run B t).p.2 ∧ (run B t).p.2 ≤ 4*z.atP r+120) ∨
    ∃ k : Int, 0 ≤ k ∧ (t:Int) ∈ times o k (z.atP r) := by
 simp only [test,Bool.or_eq_true,Bool.and_eq_true] at h
 rcases h with ⟨hx,hy⟩|⟨hs,h⟩
 · left; rw [← m]; exact ⟨(inside r hx).1,(inside r hx).2,inside r hy⟩
 right
 obtain ⟨v,hv,vt⟩ := (valid.fits t).existsHere
 rw [← m,forms_ok A hs r] at hv
 obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
 have hh := List.all_eq_true.mp h u hu
 simp only [Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
 rcases hh with hno|⟨k,_,hk,tm,hm,eq⟩
 · have here : project r u ∈ chart A (z.atP r) (x.atP r,y.atP r) := by
     rw [forms_ok A hs r]; exact List.mem_map_of_mem hu
   have bad := probe_ok (t:=t) r valid letters hno here vt
   rw [hit] at bad; contradiction
 · refine ⟨k.atP r,k.above_ev r _ hk,?_⟩
   rw [← sched_ev o k z r]
   exact List.mem_map.mpr ⟨tm,hm,by rw [eq]; exact vt⟩

theorem found_ok (r : Args) (valid : Valid B (chart A (z.atP r))) {u : Q}
    (h : found A x y z u) :
    ∃ t : Nat, (t:Int) = u.atP r ∧ matchesAt B t letters = true := by
 simp only [found,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
 obtain ⟨s,e,he,rfl,h⟩ := h
 have here : project r e ∈ chart A (z.atP r) (x.atP r,y.atP r) := by
    rw [forms_ok A s r]; exact List.mem_map_of_mem he
 have pos : 0 ≤ e.t.atP r := (valid.chain _).low here
 exact ⟨_,Int.toNat_of_nonneg pos,probe_ok r valid letters h here (Int.toNat_of_nonneg pos).symm⟩

theorem complete {Z k s : Int} (valid : Valid B (chart A Z)) (h : pass A o)
    (hz : 10 ≤ Z) (hk : Z+60 ≤ k) (hs : s ∈ times o k Z) :
    ∃ t : Nat, (t:Int) = s ∧ matchesAt B t letters = true := by
 have h' := (Bool.and_eq_true_iff.mp h).2
 let r : Args := ⟨max 0 (Z-30),0+ (k-Z-60),by omega,by omega,0,by decide⟩
 let u := min 20 (Z-10).toNat
 have p := List.all_eq_true.mp h' u (List.mem_range.mpr (by unfold u; omega))
 have hz' : (axisZ (u+10)).atP r = Z := by
    simp [axisZ,L.atP,L.const,r,u]; split <;> simp <;> omega
 have hk' : (((axisZ (u+10)).plus ⟨0,0,1,0⟩).shift 60).atP r = k := by
    rw [L.shift_ev,L.plus_ev,hz']; simp [L.atP,r]; omega
 have hv : Valid B (chart A ((axisZ (u+10)).atP r)) := by rw [hz']; exact valid
 have ev := sched_ev o (((axisZ (u+10)).plus ⟨0,0,1,0⟩).shift 60) (axisZ (u+10)) r
 rw [hk',hz'] at ev
 rw [← ev] at hs
 obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
 unfold six at p
 obtain ⟨xy,_,hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp p q hq)
 exact found_ok r hv hxy

theorem lower {Z k : Int} (valid : Valid B (chart A Z)) (h : pass A o) (hz : 10 ≤ Z)
    (hk : Z+60 ≤ k) :
    (∃ t : Nat, (t:Int) = first o k Z ∧ matchesAt B t letters = true) ∧
    (∃ t : Nat, (t:Int) = last o k Z ∧ matchesAt B t letters = true) := by
 constructor
 · apply complete valid h hz hk
   cases o <;> simp [first,times]
 · apply complete valid h hz hk
   cases o <;> simp [last,times]

end Ant.Mark
