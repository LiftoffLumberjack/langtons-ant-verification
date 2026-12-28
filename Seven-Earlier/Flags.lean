import Seven
namespace Earlier.Mark
def letters : List Bool := [false,true,false,true,false,false,true,true]

/-- A witness to a match or to a mismatch, following only certified links. -/
def probe (A : Atlas) (goal : Bool) :
    List Bool → L → L → Event Q → Bool
 | [],_,_,_ => goal
 | b::bs,x,y,a =>
    if a.b = b then
     let u := x.shift (dx a.out)
     let v := y.shift (dy a.out)
     stable u v && (forms A u v).any fun e =>
       decide (e.t = a.t.shift 1) && probe A goal bs u v e
    else !goal


def coeffs (o : Int) : List (Int × Int) :=
 if o = -18 then [(728, -730), (856, -540), (920, -379), (984, -394), (984, -178), (984, -134)] else
 if o = -17 then [(728, -722), (728, -614), (728, -570), (856, -596), (920, -435), (984, -450)] else
 if o = -16 then [(728, -778), (856, -588), (920, -427), (984, -442), (984, -258), (984, -214)] else
 if o = -15 then [(728, -770), (728, -694), (728, -650), (856, -644), (920, -483), (984, -498)] else
 if o = -14 then [(728, -826), (856, -636), (920, -475), (984, -490), (984, -338), (984, -294)] else
 if o = -13 then [(728, -818), (728, -774), (728, -730), (856, -692), (920, -531), (984, -546)] else
 if o = -4 then [(808, -200), (872, -39), (936, -86), (1192, 602)] else
 []
def stamp (k : L) (bc : Int × Int) : Q :=
 ((L.times bc.1 k).shift bc.2).quad.plus ((L.times 256 k).prod k)
def schedule (o : Int) (k : L) := (coeffs o).map (stamp k)
def small (x : L) := x.below 200 && x.above (-200)
def test (A : Atlas) (o : Int) (x y : L) :=
 (small x && small y) ||
 (stable x y && (forms A x y).all fun a =>
    probe A false letters x y a ||
    [y.by4, y.by4.shift (-1), x.by4, (L.times (-1) y.by4).shift (-2)].any fun k =>
       k.above 0 && (schedule o k).any (fun t => decide (t = a.t)))

def found (A : Atlas) (x y : L) (t : Q) :=
 stable x y && (forms A x y).any fun a =>
   decide (a.t = t) && probe A true letters x y a

def axisK : L := ⟨40,1,0⟩
def witnesses (A : Atlas) (o : Int) :=
 let t := L.times 4 axisK
 let y := t.shift (if o%2 = 0 then 3 else 1)
 let loc : List (L × L) :=
    [(.const (-1),t.shift 1),(.const 7,t.shift 3),
     (.const (19+2*o),y),(.const (13+2*o),y),
     (.const (-10),(L.times (-1) t).shift (-6)),(t.shift 1,.const (-4)),
     (.const (-1),t.shift 5),(.const 11,t.shift 3)]
 (schedule o axisK).all fun q => loc.any fun p => found A p.1 p.2 q

def pass (A : Atlas) (o : Int) := checks (test A o) && witnesses A o
def matchesAt (B : Board) (t : Nat) : List Bool → Bool
 | [] => true
 | b::bs => decide ((run B t).read B = b) && matchesAt B (t+1) bs


def value (k : Int) (bc : Int × Int) := bc.1*k + bc.2 + 256*k*k
def times (o k : Int) := (coeffs o).map (value k)
def Schedule (o : Int) : Prop :=
 (∃ N : Nat, ∀ t ≥ N, matchesAt (seed o) t letters →
    ∃ k : Int, 0 ≤ k ∧ (t:Int) ∈ times o k) ∧
 (∀ k : Int, 40 ≤ k → ∀ s ∈ times o k,
    ∃ t : Nat, (t:Int) = s ∧ matchesAt (seed o) t letters = true)

theorem sched_ev (o : Int) (k : L) (r : Args) :
 (schedule o k).map (fun p => p.atP r) = times o (k.atP r) := by
 simp [schedule,times,Function.comp_def,stamp,value]

variable {A : Atlas} {B : Board} {x y : L} {o : Int} {goal : Bool} {a : Event Q} {t : Nat}
theorem probe_ok (r : Args) (valid : Valid B (chart A)) (bs : List Bool)
    (h : probe A goal bs x y a)
    (m : project r a ∈ chart A (x.atP r,y.atP r))
    (ht : a.t.atP r = t) : matchesAt B t bs = goal := by
 induction bs generalizing t x y a with
 | nil => simpa [probe,matchesAt] using h.symm
 | cons b bs ih =>
   have color : a.b = (run B t).read B := ((valid.fits t).matching valid m ht).2.2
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


theorem inside {q : L} (r : Args) (h : small q) :
    -200 ≤ q.atP r ∧ q.atP r ≤ 200 := by
 simp only [small,Bool.and_eq_true] at h
 exact ⟨L.above_ev _ r _ h.2,L.below_ev _ r _ h.1⟩

theorem classify (r : Args) (valid : Valid B (chart A))
    (h : test A o x y) (m : (x.atP r,y.atP r) = (run B t).p)
    (hit : matchesAt B t letters) :
    (-200 ≤ (run B t).p.1 ∧ (run B t).p.1 ≤ 200 ∧
     -200 ≤ (run B t).p.2 ∧ (run B t).p.2 ≤ 200) ∨
    ∃ k : Int, 0 ≤ k ∧ (t:Int) ∈ times o k := by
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
 · have here : project r u ∈ chart A (x.atP r,y.atP r) := by
     rw [forms_ok A hs r]; exact List.mem_map_of_mem hu
   have bad := probe_ok (t:=t) r valid letters hno here vt
   rw [hit] at bad; contradiction
 · refine ⟨k.atP r,k.above_ev r _ hk,?_⟩
   rw [← sched_ev o k r]
   exact List.mem_map.mpr ⟨tm,hm,by rw [eq]; exact vt⟩

theorem found_ok (r : Args) (valid : Valid B (chart A)) {u : Q}
    (h : found A x y u) :
    ∃ t : Nat, (t:Int) = u.atP r ∧ matchesAt B t letters = true := by
 simp only [found,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
 obtain ⟨s,e,he,rfl,h⟩ := h
 have here : project r e ∈ chart A (x.atP r,y.atP r) := by
    rw [forms_ok A s r]; exact List.mem_map_of_mem he
 have pos : 0 ≤ e.t.atP r := (valid.chain _).low here
 exact ⟨_,Int.toNat_of_nonneg pos,probe_ok r valid letters h here (Int.toNat_of_nonneg pos).symm⟩

theorem event_bound (F : Chart) (ps : List Pt) :
    ∃ N : Nat, ∀ p ∈ ps, ∀ e ∈ F p, e.t < (N:Int) := by
 have site (es : List E) : ∃ N : Nat, ∀ e ∈ es, e.t < (N:Int) := by
   induction es with
   | nil => exact ⟨0,by simp⟩
   | cons a es ih =>
     obtain ⟨N,hN⟩ := ih
     refine ⟨N+a.t.toNat+1,?_⟩
     intro e he
     rcases List.mem_cons.mp he with rfl|h
     · omega
     · have := hN e h; omega
 induction ps with
 | nil => exact ⟨0,by simp⟩
 | cons p ps ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := site (F p)
    refine ⟨M+N,?_⟩
    intro q hq e he
    rcases List.mem_cons.mp hq with rfl|h
    · have := hM e he; omega
    · have := hN q h e he; omega

theorem past_box {F : Chart} (g : Valid B F) (R : Int) :
    ∃ N : Nat, ∀ t ≥ N, ¬ (-R ≤ (run B t).p.1 ∧ (run B t).p.1 ≤ R ∧
       -R ≤ (run B t).p.2 ∧ (run B t).p.2 ≤ R) := by
 let xs := (List.range (2*R.toNat+1)).map (fun (n : Nat) => (n:Int)-R)
 have mem (x : Int) (a : -R ≤ x) (b : x ≤ R) : x ∈ xs :=
    List.mem_map.mpr ⟨(x+R).toNat,List.mem_range.mpr (by omega),by omega⟩
 obtain ⟨N,hN⟩ := event_bound F (xs.flatMap fun x => xs.map fun y => (x,y))
 refine ⟨N,?_⟩
 intro t ht h
 have hx := mem _ h.1 h.2.1
 have hy := mem _ h.2.2.1 h.2.2.2
 obtain ⟨e,he,et⟩ := (g.fits t).existsHere
 have := hN (run B t).p (List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩) e he
 omega


theorem establish (ho : -18 ≤ o ∧ o ≤ -4) (hv : verify o A) (h : pass A o) :
    Schedule o := by
 simp only [verify,Bool.and_eq_true] at hv
 have v := valid_of (bounded ho) hv.1.1.2 hv.1.2
 have tests := (Bool.and_eq_true_iff.mp h)
 constructor
 · obtain ⟨N,hN⟩ := past_box v 200
   refine ⟨N,?_⟩
   intro t ht hit
   obtain ⟨x,y,r,s,m⟩ := exhaustive tests.1 (run (seed o) t).p
   exact (classify r v s m hit).resolve_left (hN t ht)
 · intro k hk s hs
   let r : Args := ⟨k-40,0,by omega,by decide⟩
   have ev := sched_ev o axisK r
   have hh : axisK.atP r = k := by simp [axisK,L.atP,r]; omega
   rw [hh] at ev
   rw [← ev] at hs
   obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
   have p := tests.2
   unfold witnesses at p
   obtain ⟨xy,_,hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp p q hq)
   exact found_ok r v hxy
end Earlier.Mark
