import Refinements
namespace Ant
set_option maxHeartbeats 2000000

/-- Number of turns before the first added square is read. -/
def clock (w : Int) := 16*(w*w) + 994*w + 15028 + 16*(w%4)
def firstTime (i : Nat) := (clock (param i)).toNat
def extras (w : Int) : List Pt := [(w-26,w+28),(w-25,w+30),(w-21,w+33)]
def pureBase (p : Pt) := decide (p ∈ base)

def forecast (w : L) (d : Int) :=
 (((L.times 16 w).prod w).plus (L.times 994 w).quad).shift (15028 + 16*(d%4))

def afterTest (A : Atlas) (z x y : L) (q : Q) :=
 stable x y z && (forms A x y z).all (fun e => q.le e.t)

def timingTest (A : Atlas) (d : Int) (z : L) :=
 let w := line d z
 let q := forecast w d
 afterTest A z (w.shift (-26)) (w.shift 28) q &&
 afterTest A z (w.shift (-25)) (w.shift 30) q &&
 afterTest A z (w.shift (-21)) (w.shift 33) q &&
 (forms A (w.shift (-26)) (w.shift 28) z).any
    (fun e => decide (e.t = q ∧ e.d = Dir.n ∧ e.b = true))

theorem timingEven : five (timingTest Even.atlas 0) := by native_decide
theorem timingOdd : five (timingTest Odd.atlas (-2)) := by native_decide

theorem after_ok {A : Atlas} {z x y : L} {q : Q} (r : Args)
    (h : afterTest A z x y q) :
    ∀ a ∈ chart A (z.atP r) (x.atP r, y.atP r), q.atP r ≤ a.t := by
 obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
 rw [forms_ok A hs r]
 intro a ha
 obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
 exact Q.le_ev _ _ r (List.all_eq_true.mp ht e he)

def First (w : Int) :=
 (∀ t : Nat, (t:Int) < clock w → (run (seed w) t).p ∉ extras w) ∧
 (run (seed w) (clock w).toNat).p = (w-26,w+28) ∧
 (run (seed w) (clock w).toNat).d = Dir.n ∧
 readAt (seed w) (clock w).toNat = true

theorem Good.first {A : Atlas} {d z : Int} (g : Good A d)
    (h : five (timingTest A d)) (hz : 10 ≤ z) : First (4*z+d) := by
 obtain ⟨v,r,f,hv⟩ := five_cases h hz
 simp only [timingTest,Bool.and_eq_true] at f
 obtain ⟨⟨⟨h1,h2⟩,h3⟩,he⟩ := f
 have a := after_ok r h1
 have b := after_ok r h2
 have c := after_ok r h3
 have hw : (line d v).atP r = 4*z+d := by simp [line,hv]
 have hq : (forecast (line d v) d).atP r = clock (4*z+d) := by
   simp only [forecast,Q.shift_ev,Q.plus_ev,L.prod_ev,L.times_ev,L.quad_ev,hw,clock,Int.mul_assoc]
   omega
 simp only [L.shift_ev,hw,hv,hq,← Int.sub_eq_add_neg] at a b c
 have ok := g.valid hz
 constructor
 · intro t ht hp
   obtain ⟨e,hm,et⟩ := (ok.fits t).existsHere
   simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at hp
   rcases hp with hp|hp|hp
   · rw [hp] at hm
     have := a e hm
     omega
   · rw [hp] at hm
     have := b e hm
     omega
   · rw [hp] at hm
     have := c e hm
     omega
 · obtain ⟨e,em,ep⟩ := List.any_eq_true.mp he
   obtain ⟨et,ed,eb⟩ := of_decide_eq_true ep
   have eq := forms_ok A (Bool.and_eq_true_iff.mp h1).1 r
   have hm := List.mem_map_of_mem (f:=project r) em
   rw [← eq,L.shift_ev,L.shift_ev,hw,hv,← Int.sub_eq_add_neg] at hm
   have te : (project r e).t = clock (4*z+d) := by simp [project,et,hq]
   have nn := (ok.chain _).low hm
   have mt := (ok.fits (clock (4*z+d)).toNat).matching ok hm
     (by rw [te, Int.toNat_of_nonneg (by omega)])
   exact ⟨mt.1.symm,mt.2.1.symm.trans ed,mt.2.2.symm.trans eb⟩
end Ant

namespace Ant
set_option maxHeartbeats 2000000

theorem clock_nonneg {w : Int} (h : 38 ≤ w) : 0 ≤ clock w := by
 have := Int.mul_nonneg (show 0 ≤ w by omega) (show 0 ≤ w by omega)
 unfold clock
 omega

theorem firstTime_strict (i j : Nat) (lt : i < j) : firstTime i < firstTime j := by
 have ha : 38 ≤ param i := by unfold param; omega
 have hb : param i < param j := by unfold param; omega
 have h₁ := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb) (show 0 ≤ param i by omega)
 have h₂ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hb) (show 0 ≤ param j by omega)
 have h₃ := clock_nonneg ha
 unfold firstTime clock at *
 omega

theorem First.before {w : Int} (h : First w) (t : Nat) (ht : t < (clock w).toNat) :
   seed w (run (seed w) t).p = pureBase (run (seed w) t).p := by
 have hn := h.1 t (by omega)
 simp only [seed,pureBase,show marks w = extras w ++ base by rfl,List.mem_append,hn,false_or]

theorem First.track {w : Int} (h : First w) (t : Nat) (ht : t ≤ (clock w).toNat) :
    run (seed w) t = run pureBase t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   rw [run,run,← ih (by omega)]
   simp only [step,State.read,h.before t (by omega)]

theorem First.read {w : Int} (h : First w) (t : Nat) (ht : t < (clock w).toNat) :
    readAt (seed w) t = readAt pureBase t := by
 simp only [readAt,← h.track t (by omega),State.read,h.before t ht]

theorem First.baseRight {w : Int} (h : First w) (hw : 38 ≤ w) :
    readAt pureBase (clock w).toNat = false := by
 have fresh (t : Nat) (ht : t ≤ (clock w).toNat) :
     (run (seed w) t).hits (w-26,w+28) = 0 := by
   induction t with
   | zero => rfl
   | succ t ih =>
     have ne : (run (seed w) t).p ≠ (w-26,w+28) := by
       intro e
       apply h.1 t (by omega)
       simp [extras,e]
     simp only [run,step,ne,if_false,ih (by omega),Nat.add_zero]
 have blank : pureBase (w-26,w+28) = false := by
   simp [pureBase,base]
   <;> omega
 rw [readAt,← h.track _ (Nat.le_refl _),State.read,h.2.1,fresh _ (Nat.le_refl _),ink,blank]
end Ant
