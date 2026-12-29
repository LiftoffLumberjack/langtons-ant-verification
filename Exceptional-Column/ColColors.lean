import ColStart
/-!
We first certify a common prefix with the original thirteen-site trajectory.
Each expanded visit list then obtains its real first color from that prefix.
The same prefix also bounds the occupied region at the instant of contact.
-/
namespace Earlier.Column
open Patch
open Thirteen (atlas correctness speed cost)
set_option maxHeartbeats 4000000

def contactValue (S : Spec) (j : Int) :=
 S.c0 + S.c1*(j-3) + S.c2*((j-3)*(j-3))

@[simp] theorem heightForm_ev (S : Spec) (h : L) (r : Args) :
    (heightForm S h).atP r = height S (h.atP r) := by
 simp only [heightForm,L.shift_ev,L.times_ev,height,Int.sub_eq_add_neg]; omega

@[simp] theorem timeForm_ev (S : Spec) (h : L) (r : Args) :
    (timeForm S h).atP r = contactValue S (h.atP r) := by
 simp only [timeForm,Q.plus_ev,L.quad_ev,L.shift_ev,L.times_ev,L.prod_ev,Int.mul_assoc,
            contactValue,Int.sub_eq_add_neg]; omega

variable {S : Spec} {j : Int}

def inst (hj : 3 ≤ j) : Args := ⟨j-3,0,by omega,by decide⟩

@[simp] theorem inst_ev (hj : 3 ≤ j) : (Patch.axis 3).atP (inst hj) = j := by
 simp [Patch.axis,L.atP,inst]; omega

theorem avoids {x y : L} (hj : 3 ≤ j) (q : late S x y) (t : Nat) (ht : t < clock S j) :
    (run Thirteen.seed t).p ≠ (x.atP (inst hj), y.atP (inst hj)) := by
 intro eq
 have hs := Bool.and_eq_true_iff.mp q
 obtain ⟨a,ha,et⟩ := (correctness.fits t).existsHere
 rw [eq,Thirteen.forms_ok atlas hs.1 (inst hj)] at ha
 obtain ⟨s,hm,rfl⟩ := List.mem_map.mp ha
 have lb := Q.le_ev _ _ (inst hj) (List.all_eq_true.mp hs.2 _ hm)
 rw [timeForm_ev,inst_ev] at lb
 change s.t.atP (inst hj) = t at et
 change t < (contactValue S j).toNat at ht
 omega

theorem noMark (ok : preCheck S) (hj : 3 ≤ j) (t : Nat) (ht : t < clock S j) :
    (run Thirteen.seed t).p ∉ extra (height S j) := by
 simp only [preCheck,Bool.and_eq_true] at ok
 have a := avoids hj ok.1.2.1.1 t ht
 have b := avoids hj ok.1.2.1.2 t ht
 have c := avoids hj ok.1.2.2 t ht
 simp only [heightForm_ev,L.shift_ev,L.const_ev,inst_ev] at a b c
 simp [extra,a,b,c]

theorem prefix_eq (ok : preCheck S) (hj : 3 ≤ j) (t : Nat) (ht : t ≤ clock S j) :
    run (board (height S j)) t = run Thirteen.seed t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   have eq : board (height S j) (run Thirteen.seed t).p =
       Thirteen.seed (run Thirteen.seed t).p := by
     simp only [board,sites,List.mem_append,noMark ok hj t ht,false_or]
     rfl
   rw [run,run,ih (by omega)]
   unfold step State.read
   rw [eq]

theorem witness (ok : preCheck S) (hj : 3 ≤ j) :
    ∃ e ∈ Thirteen.chart atlas (lin j 0 (startX S),lin j 0 (startY S)),
      e.t = contactValue S j ∧ e.d = S.startDir := by
 simp only [preCheck,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
 obtain ⟨a,ha,ht,hd⟩ := ok.2.2
 have mem := Thirteen.forms_ok atlas ok.2.1 (inst hj)
 simp only [subst_ev,inst_ev,L.const_ev] at mem
 rw [mem]
 refine ⟨project (inst hj) a,List.mem_map_of_mem ha,?_,hd⟩
 simp only [project,ht,timeForm_ev,inst_ev]

theorem clock_eq (ok : preCheck S) (hj : 3 ≤ j) : (clock S j : Int) = contactValue S j := by
 obtain ⟨a,ha,eq,_⟩ := witness ok hj
 have low := (correctness.chain _).low ha
 rw [eq] at low
 exact Int.toNat_of_nonneg low

theorem firstContact (ok : preCheck S) (hj : 3 ≤ j) :
    let s := run (board (height S j)) (clock S j)
    s.p = (Patch.lin j 0 (startX S),Patch.lin j 0 (startY S)) ∧ s.d = S.startDir := by
 obtain ⟨e,he,et,hd⟩ := witness ok hj
 have v := (correctness.fits (clock S j)).unique _ e he (et.trans (clock_eq ok hj).symm)
 dsimp only
 rw [prefix_eq ok hj _ (Nat.le_refl _)]
 exact ⟨v.1.symm,v.2.symm.trans hd⟩

theorem hits_eq (ok : preCheck S) (hj : 3 ≤ j) (p : Pt) :
    (run (board (height S j)) (clock S j)).hits p =
    prior (Thirteen.chart atlas p) (contactValue S j) := by
 rw [prefix_eq ok hj _ (Nat.le_refl _),(correctness.fits _).hits,clock_eq ok hj]

theorem pair_eq {a x y : L} (r : Args) {i k : Int} (h : knownPair a x y i k) :
    ((x.atP r,y.atP r) = (i,a.atP r+k)) ↔ ((x.c,y.c) = (i,a.c+k)) := by
 have v := Thirteen.known_ok r h
 simp only [L.shift_ev,L.minus_ev] at v
 simp only [L.shift,L.minus] at v
 simp only [Prod.mk.injEq]
 omega

theorem initial_eq {a x y : L} (r : Args) (h : initialKnown a x y) :
    board (a.atP r) (x.atP r,y.atP r) = board a.c (x.c,y.c) := by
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
 have v0 := pair_eq r v
 simp only [Int.add_zero] at v0
 simp only [board,sites,extra,List.cons_append,List.nil_append,List.mem_cons,
   v0,pair_eq r w,pair_eq r z,eh]

theorem testColor_ok {h x y : L} {b : Bool} (r : Args) (ok : preCheck S)
    (hj : 3 ≤ h.atP r) (hc : testColor S h x y b) :
    Segment.color (board (height S (h.atP r))) (clock S (h.atP r)) (x.atP r,y.atP r) = b := by
 simp only [testColor,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain ⟨⟨⟨hs,hi⟩,ho⟩,hb⟩ := hc
 have he := initial_eq r hi
 rw [heightForm_ev] at he
 unfold Segment.color
 rw [hits_eq ok hj,he,Thirteen.forms_ok atlas hs r,← timeForm_ev S h r,
     Thirteen.count_eq r _ _ ho]
 exact hb

theorem radius_ok (ok : preCheck S) (hj : 3 ≤ j) :
    let B := lin j 0 (boundary S)
    40 ≤ B ∧ 6 ≤ B - height S j ∧ 6 ≤ B + height S j ∧
    contactValue S j ≤ cost B := by
 simp only [preCheck,Bool.and_eq_true] at ok
 obtain ⟨⟨⟨u,v⟩,w⟩,t⟩ := ok.1.1
 have a := L.above_ev _ (inst hj) _ u
 have b := L.above_ev _ (inst hj) _ v
 have c := L.above_ev _ (inst hj) _ w
 have d := Q.le_ev _ _ (inst hj) t
 simp only [Thirteen.lower,Q.plus_ev,L.quad_ev,L.prod_ev,L.shift_ev,L.times_ev,
   L.minus_ev,L.plus_ev,subst_ev,L.const_ev,heightForm_ev,timeForm_ev,
   inst_ev,Int.mul_assoc] at a b c d
 dsimp only
 refine ⟨a,b,c,?_⟩
 unfold cost
 omega

theorem cost_mono {x y : Int} (h : 40 ≤ y) (hy : y ≤ x) : cost y ≤ cost x := by
 have a := Int.mul_le_mul_of_nonneg_right hy (show 0 ≤ x by omega)
 have b := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ x-y by omega)
 simp only [Int.mul_sub] at b
 unfold cost
 omega

theorem farWhite (ok : preCheck S) (hj : 3 ≤ j) {p : Pt} (far :
    let b := Patch.lin j 0 (boundary S)
    b ≤ p.1 ∨ b ≤ -p.1 ∨ b ≤ p.2 ∨ b ≤ -p.2) :
    Segment.color (board (height S j)) (clock S j) p = false := by
 obtain ⟨a,b,c,d⟩ := radius_ok ok hj
 dsimp only at far
 have late : ∀ e ∈ Thirteen.chart atlas p, contactValue S j ≤ e.t := by
   intro e he
   rcases far with h|h|h|h
   · exact Int.le_trans d (Int.le_trans (cost_mono a (by omega)) (speed he).1)
   · exact Int.le_trans d (Int.le_trans (cost_mono a (by omega)) (speed he).1)
   · exact Int.le_trans d (Int.le_trans (cost_mono a (by omega)) (speed he).2)
   · exact Int.le_trans d (Int.le_trans (cost_mono a (by omega)) (speed he).2)
 have none (l : List E) (h : ∀ e ∈ l, contactValue S j ≤ e.t) :
     prior l (contactValue S j) = 0 := by
   induction l with
   | nil => rfl
   | cons u l ih =>
     have ord := h u List.mem_cons_self
     have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
     have ng : ¬ u.t < contactValue S j := by omega
     simp [prior,List.countP_cons,ng] at ht ⊢; exact ht
 unfold Segment.color
 rw [hits_eq ok hj,none _ late,ink]
 have notbase : p ∉ base := by
   intro h
   simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp only at far <;> omega
 have hn : p ∉ sites (height S j) := by
   intro h
   simp only [sites,extra,List.cons_append,List.nil_append,List.mem_cons,notbase,or_false] at h
   rcases h with rfl|rfl|rfl <;> simp only at far <;> omega
 simp [board,hn]

end Earlier.Column
