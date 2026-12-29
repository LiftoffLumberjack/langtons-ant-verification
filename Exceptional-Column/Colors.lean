import Contact
namespace Earlier.Thirteen

/-! Evaluate contact colors on affine families of sites, including
those with two independent nonnegative parameters. -/

def known (x y : L) :=
  (x.constant && y.constant) || x.above 1 || x.below (-1) || y.above 1 || y.below (-1)

theorem known_ok {x y : L} (r : Args) (h : known x y) :
    (x.atP r = 0 ∧ y.atP r = 0) ↔ (x.c = 0 ∧ y.c = 0) := by
 simp only [known,Bool.or_eq_true,Bool.and_eq_true] at h
 rcases h with (((⟨hx,hy⟩|h)|h)|h)|h
 · rw [x.constant_ev r hx,y.constant_ev r hy]
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   omega
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   omega
 · have := y.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   omega
 · have := y.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   omega

def adjust (odd : Bool) (u x : L) (j : Int) :=
 (x.plus (L.times 4 u)).shift (-(j+2*index odd 0))
def knownPair (odd : Bool) (u x y : L) (j k : Int) :=
 known (adjust odd u x j) (adjust odd u y k)

def idx (odd : Bool) (u : L) := index odd 0 - 2*u.c
theorem pair_eq {odd : Bool} {u x y : L} (r : Args) (m : Nat) (hm : u.atP r = m)
    {j k : Int} (h : knownPair odd u x y j k) :
    ((x.atP r,y.atP r) = (j+2*index odd m,k+2*index odd m)) ↔
    ((x.c,y.c) = (j+2*idx odd u,k+2*idx odd u)) := by
 have v := known_ok r h
 simp only [adjust,L.shift_ev,L.plus_ev,L.times_ev,hm] at v
 simp only [L.shift,L.plus,L.times] at v
 simp only [Prod.mk.injEq,idx,index] at *
 omega

def initialKnown (odd : Bool) (u x y : L) :=
 fixedSite x y && knownPair odd u x y 12 66 &&
 knownPair odd u x y 13 68 && knownPair odd u x y 17 71

theorem initial_eq {odd : Bool} {u x y : L} (r : Args) (m : Nat) (hm : u.atP r = m)
    (h : initialKnown odd u x y) :
    Earlier.seed (index odd m) (x.atP r,y.atP r) =
    Earlier.seed (idx odd u) (x.c,y.c) := by
 simp only [initialKnown,Bool.and_eq_true] at h
 obtain ⟨⟨⟨s,a⟩,b⟩,c⟩ := h
 have k := (fixed_ok r s).1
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
 simp only [Earlier.seed,Earlier.marks,List.cons_append,List.nil_append,List.mem_cons,
  pair_eq r m hm a,pair_eq r m hm b,pair_eq r m hm c,eh]

def compose (odd : Bool) (u : L) : Q :=
 ((L.times (clock odd).i u).shift (clock odd).c).quad.plus ((L.times 256 u).prod u)

theorem compose_ev {odd : Bool} {u : L} (r : Args) (m : Nat) (hm : u.atP r = m) :
    (compose odd u).atP r = (clock odd).atP (arg m) := by
 simp only [compose,Q.plus_ev,L.quad_ev,L.shift_ev,L.times_ev,L.prod_ev,hm]
 cases odd <;> simp [arg,clock,Q.atP,Int.mul_assoc] <;> omega

def countBefore (t : Q) (l : List (Event Q)) : Nat :=
 l.countP (fun e => decide (e.t.c < t.c))

def ordered (t : Q) (l : List (Event Q)) :=
 l.all fun e => (e.t.shift 1).le t || t.le e.t

theorem count_eq (r : Args) (t : Q) (l : List (Event Q)) (h : ordered t l) :
    prior (l.map (project r)) (t.atP r) = countBefore t l := by
 induction l with
 | nil => rfl
 | cons e es ih =>
   simp only [ordered,List.all_cons,Bool.and_eq_true,Bool.or_eq_true] at h
   have hlt : (project r e).t < t.atP r ↔ e.t.c < t.c := by
     change e.t.atP r < _ ↔ _
     rcases h.1 with ha|ha
     · have k := Q.le_ev _ _ r ha
       rw [Q.shift_ev] at k
       simp only [Q.le,decide_eq_true_eq,Q.shift] at ha
       omega
     · have k := Q.le_ev _ _ r ha
       simp only [Q.le,decide_eq_true_eq] at ha
       omega
   have q := ih h.2
   simp only [prior,List.countP_cons,countBefore,List.map_cons,hlt] at q ⊢
   rw [q]

def testColor (odd : Bool) (u x y : L) (b : Bool) : Bool :=
 let t := compose odd u
 let l := forms atlas x y
 stable x y && initialKnown odd u x y && ordered t l &&
   decide (ink (Earlier.seed (idx odd u) (x.c,y.c)) (countBefore t l) = b)

theorem testColor_ok {odd : Bool} {u x y : L} {b : Bool} (r : Args) (m : Nat)
 (hm : u.atP r = m) (h : testColor odd u x y b) :
 let p : Pt := (x.atP r,y.atP r)
 ink (Earlier.seed (index odd m) p) ((run (Earlier.seed (index odd m)) (time odd m)).hits p) = b := by
 simp only [testColor,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨hs,hi⟩,ho⟩,hb⟩ := h
 dsimp only
 rw [(start odd m).2.2,initial_eq r m hm hi,forms_ok atlas hs r,← compose_ev (odd:=odd) r m hm,
     count_eq r _ _ ho]
 exact hb

/-! A coarse radius lower bound for the first possible visit to a site
in the thirteen-site trajectory. -/
def lower (x : L) (i : Int) : Q := ((L.times i x).shift (-5000)).quad.plus ((L.times 16 x).prod x)
def slower (x : L) (t : Q) : Bool := (lower x 500).le t || (lower x (-500)).le t
def spatial (x y : L) : Bool :=
 stable x y && (forms atlas x y).all (fun e => slower x e.t && slower y e.t)
theorem checked_spatial : checks spatial = true := by native_decide

def cost (x : Int) := 16*(x*x) - 500*x - 5000

theorem slower_ok (r : Args) {x : L} {t : Q} (h : slower x t) :
   cost (max (x.atP r) (-x.atP r)) ≤ t.atP r := by
 rcases Bool.or_eq_true_iff.mp h with h|h <;>
   have z := Q.le_ev _ _ r h <;>
   simp only [lower,Q.plus_ev,L.quad_ev,L.shift_ev,L.times_ev,L.prod_ev,Int.mul_assoc] at z <;>
   unfold cost <;> cases Int.le_total (x.atP r) (-x.atP r) with
   | inl h => rw [show max (x.atP r) (-x.atP r) = -x.atP r by omega,Int.neg_mul_neg]; omega
   | inr h => rw [show max (x.atP r) (-x.atP r) = x.atP r by omega]; omega

theorem speed {p : Pt} {e : E} (he : e ∈ chart atlas p) :
   cost (max p.1 (-p.1)) ≤ e.t ∧ cost (max p.2 (-p.2)) ≤ e.t := by
 obtain ⟨x,y,r,h,rfl⟩ := exhaustive checked_spatial p
 have m := Bool.and_eq_true_iff.mp h
 rw [forms_ok atlas m.1 r] at he
 obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
 have ab := Bool.and_eq_true_iff.mp (List.all_eq_true.mp m.2 a ha)
 exact ⟨slower_ok r ab.1,slower_ok r ab.2⟩

theorem late_far (odd : Bool) (m : Nat) (x : Int) (h : x ≥ 157 + 4*(m:Int)) :
    (clock odd).atP (arg m) ≤ cost x := by
 let y := 157+4*(m:Int)
 have hy : y ≤ x := h
 have mono : cost y ≤ cost x := by
   have two := Int.mul_le_mul_of_nonneg_right hy (show 0 ≤ x by omega)
   have three := Int.mul_le_mul_of_nonneg_right (show 157 ≤ y by unfold y; omega)
      (show 0 ≤ x-y by omega)
   simp only [Int.mul_sub] at three
   unfold cost
   omega
 apply Int.le_trans _ mono
 cases odd <;> simp [clock,Q.atP,arg,cost,y,Int.add_mul,Int.mul_add,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] <;> omega

theorem blank_of_far (odd : Bool) (m : Nat) (p : Pt)
    (far : p.1 < -156-4*(m:Int) ∨ p.1 > 156+4*(m:Int) ∨ p.2 > 156+4*(m:Int)) :
    ink (Earlier.seed (index odd m) p)
        ((run (Earlier.seed (index odd m)) (time odd m)).hits p) = false := by
 have late : ∀ e ∈ chart atlas p, (clock odd).atP (arg m) ≤ e.t := by
   intro e he
   rcases far with h|h|h
   · exact Int.le_trans (late_far odd m _ (by omega)) (speed he).1
   · exact Int.le_trans (late_far odd m _ (by omega)) (speed he).1
   · exact Int.le_trans (late_far odd m _ (by omega)) (speed he).2
 have none (l : List E) (h : ∀ e ∈ l, (clock odd).atP (arg m) ≤ e.t) :
     prior l ((clock odd).atP (arg m)) = 0 := by
   induction l with
   | nil => rfl
   | cons a l ih =>
     have ord := h a (List.mem_cons_self)
     have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
     have ng : ¬ a.t < (clock odd).atP (arg m) := by omega
     simp [prior,List.countP_cons,ng] at ht ⊢
     exact ht
 rw [(start odd m).2.2,none _ late,ink]
 have notbase : p ∉ base := by
   intro h
   simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
     simp only at far <;> omega
 have hn : p ∉ Earlier.marks (index odd m) := by
   intro h
   simp only [Earlier.marks,List.cons_append,List.nil_append,List.mem_cons,notbase,or_false] at h
   rcases h with rfl|rfl|rfl <;> simp only [index] at far <;> split at far <;> omega
 simp [Earlier.seed,hn]

end Earlier.Thirteen
