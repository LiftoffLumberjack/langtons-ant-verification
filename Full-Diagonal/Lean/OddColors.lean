import OddStart
/-!
At first contact, read each color from the 13-mark visit chart and the
three translated additions. The affine tests admit two nonnegative
parameters. The speed bound then certifies a blank region at contact.
-/
namespace Earlier.OddSetup
open Thirteen (atlas arg known known_ok
                 ordered countBefore count_eq cost speed)
set_option maxHeartbeats 4000000

def idx (b : Branch) (u : L) := (anchor b).c + (anchor b).i * u.c

def adjust (b : Branch) (u x : L) (j : Int) :=
 (x.minus (L.times (anchor b).i u)).shift (-((anchor b).c+j))

def knownPair (b : Branch) (u x y : L) (j k : Int) :=
 known (adjust b u x j) (adjust b u y k)

theorem pair_eq {b : Branch} {u x y : L} (r : Args) (m : Nat) (hm : u.atP r = m)
    {j k : Int} (h : knownPair b u x y j k) :
    ((x.atP r,y.atP r) = (xAt b m+j,xAt b m+k)) ↔
    ((x.c,y.c) = (idx b u+j,idx b u+k)) := by
 have v := known_ok r h
 simp only [adjust,L.shift_ev,L.minus_ev,L.times_ev,hm] at v
 simp only [L.shift,L.minus,L.plus,L.times] at v
 simp only [Prod.mk.injEq,idx,xAt,L.atP,arg,Int.mul_zero] at *
 omega

def initialKnown (b : Branch) (u x y : L) :=
 Thirteen.fixedSite x y && knownPair b u x y 0 54 &&
 knownPair b u x y 1 56 && knownPair b u x y 5 59

theorem initial_eq {b : Branch} {u x y : L} (r : Args) (m : Nat) (hm : u.atP r = m)
    (h : initialKnown b u x y) :
    startBoard (xAt b m) (x.atP r,y.atP r) =
    startBoard (idx b u) (x.c,y.c) := by
 simp only [initialKnown,Bool.and_eq_true] at h
 obtain ⟨⟨⟨s,v⟩,w⟩,z⟩ := h
 have k := (Thirteen.fixed_ok r s).1
 have eh : ((x.atP r,y.atP r) ∈ base) ↔ ((x.c,y.c) ∈ base) := by
    change decide ((x.atP r,y.atP r) ∈ base) = decide ((x.c,y.c) ∈ base) at k
    constructor
    · intro m
      apply of_decide_eq_true
      rw [← k]
      exact decide_eq_true m
    · intro m
      apply of_decide_eq_true
      rw [k]
      exact decide_eq_true m
 have v0 := pair_eq r m hm v
 simp only [Int.add_zero] at v0
 simp only [startBoard,List.cons_append,List.nil_append,List.mem_cons,
  v0,pair_eq r m hm w,pair_eq r m hm z,eh]

def compose (b : Branch) (u : L) : Q :=
 ((L.times (clock b).i u).shift (clock b).c).quad.plus ((L.times 256 u).prod u)

theorem compose_ev {b : Branch} {u : L} (r : Args) (m : Nat) (hm : u.atP r = m) :
    (compose b u).atP r = (clock b).atP (arg m) := by
 simp only [compose,Q.plus_ev,L.quad_ev,L.shift_ev,L.times_ev,L.prod_ev,hm]
 cases b <;> simp [arg,clock,Q.atP,Int.mul_assoc] <;> omega

def testColor (b : Branch) (u x y : L) (c : Bool) : Bool :=
 let t := compose b u
 let l := Thirteen.forms atlas x y
 Thirteen.stable x y && initialKnown b u x y && ordered t l &&
   decide (ink (startBoard (idx b u) (x.c,y.c)) (countBefore t l) = c)

theorem testColor_ok {b : Branch} {u x y : L} {c : Bool} (r : Args) (m : Nat)
 (hm : u.atP r = m) (h : testColor b u x y c) :
 let p : Pt := (x.atP r,y.atP r)
 ink (startBoard (xAt b m) p) ((run (startBoard (xAt b m)) (time b m)).hits p) = c := by
 simp only [testColor,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨hs,hi⟩,ho⟩,hb⟩ := h
 dsimp only
 rw [(firstContact b m).2.2.2.2,initial_eq r m hm hi,Thirteen.forms_ok atlas hs r,← compose_ev (b:=b) r m hm,
     count_eq r _ _ ho]
 exact hb

theorem late_far (b : Branch) (m : Nat) (x : Int) (h : x ≥ 301 + 4*(m:Int)) :
    (clock b).atP (arg m) ≤ cost x := by
 let y := 301+4*(m:Int)
 have hy : y ≤ x := h
 have mono : cost y ≤ cost x := by
   have two := Int.mul_le_mul_of_nonneg_right hy (show 0 ≤ x by omega)
   have three := Int.mul_le_mul_of_nonneg_right (show 301 ≤ y by unfold y; omega)
      (show 0 ≤ x-y by omega)
   simp only [Int.mul_sub] at three
   unfold cost
   omega
 apply Int.le_trans _ mono
 cases b <;> simp [clock,Q.atP,arg,cost,y,Int.add_mul,Int.mul_add,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] <;> omega

theorem blank_of_far (b : Branch) (m : Nat) (p : Pt)
    (far : p.1 < -300-4*(m:Int) ∨ p.1 > 300+4*(m:Int) ∨ p.2 > 300+4*(m:Int) ∨ p.2 < -300-4*(m:Int)) :
    ink (startBoard (xAt b m) p)
        ((run (startBoard (xAt b m)) (time b m)).hits p) = false := by
 have late : ∀ e ∈ Thirteen.chart atlas p, (clock b).atP (arg m) ≤ e.t := by
   intro e he
   rcases far with h|h|h|h
   · exact Int.le_trans (late_far b m _ (by omega)) (speed he).1
   · exact Int.le_trans (late_far b m _ (by omega)) (speed he).1
   · exact Int.le_trans (late_far b m _ (by omega)) (speed he).2
   · exact Int.le_trans (late_far b m _ (by omega)) (speed he).2
 have none (l : List E) (h : ∀ e ∈ l, (clock b).atP (arg m) ≤ e.t) :
     prior l ((clock b).atP (arg m)) = 0 := by
   induction l with
   | nil => rfl
   | cons a l ih =>
     have ord := h a (List.mem_cons_self)
     have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
     have ng : ¬ a.t < (clock b).atP (arg m) := by omega
     simp [prior,List.countP_cons,ng] at ht ⊢
     exact ht
 rw [(firstContact b m).2.2.2.2,none _ late,ink]
 have notbase : p ∉ base := by
   intro h
   simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp only at far <;> omega
 have hn : p ∉ added (xAt b m) ++ base := by
   intro h
   simp only [added,List.cons_append,List.nil_append,List.mem_cons,notbase,or_false] at h
   rcases h with rfl|rfl|rfl <;> cases b <;> simp [xAt,anchor,L.atP,arg] at far <;> omega
 change decide (p ∈ added (xAt b m) ++ base) = false
 simp [hn]

end Earlier.OddSetup
