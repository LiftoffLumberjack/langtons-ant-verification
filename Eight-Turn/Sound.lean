import Test
namespace Ant
set_option maxHeartbeats 2000000
theorem safe_eq {x : L} (h : safe x) (r : Args) {v : Int} (hm : -33 ≤ v) (hp : v ≤ 33) :
    (x.atP r = v ↔ x.c = v) := by
 simp only [safe,Bool.or_eq_true] at h
 rcases h with (h|h)|h
 · rw [x.constant_ev r h]
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   omega
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   omega

theorem fixed_ok {x y z : L} (r : Args) (h : fixedSite x y z) :
    seed (z.atP r) (x.atP r,y.atP r) = seed z.c (x.c,y.c) := by
 simp only [fixedSite,Bool.and_eq_true] at h
 obtain ⟨⟨⟨hx,hy⟩,ha⟩,hb⟩ := h
 have a (k : Int) (hm : -33 ≤ k) (hp : k ≤ 33) :
     (x.atP r = z.atP r + k ↔ x.c = z.c + k) := by
   have t := safe_eq ha r hm hp
   simp only [L.minus_ev] at t
   change (x.atP r - z.atP r = k ↔ x.c - z.c = k) at t
   omega
 have b (k : Int) (hm : -33 ≤ k) (hp : k ≤ 33) :
     (y.atP r = z.atP r + k ↔ y.c = z.c + k) := by
   have t := safe_eq hb r hm hp
   simp only [L.minus_ev] at t
   change (y.atP r - z.atP r = k ↔ y.c - z.c = k) at t
   omega
 have old : ((x.atP r,y.atP r) ∈ base ↔ (x.c,y.c) ∈ base) := by
   have all : ∀ p ∈ base, -33 ≤ p.1 ∧ p.1 ≤ 33 ∧ -33 ≤ p.2 ∧ p.2 ≤ 33 := by
     simp [base]
   constructor
   · intro t
     obtain ⟨i,j,k,l⟩ := all _ t
     have u := (safe_eq hx r i j).mp rfl
     have v := (safe_eq hy r k l).mp rfl
     change x.c = x.atP r at u; change y.c = y.atP r at v; rw [u,v]; exact t
   · intro t
     obtain ⟨i,j,k,l⟩ := all _ t
     have u := (safe_eq hx r i j).mpr rfl
     have v := (safe_eq hy r k l).mpr rfl
     change x.atP r = x.c at u; change y.atP r = y.c at v; rw [u,v]; exact t
 simp only [seed,marks,List.mem_append,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,old,
   Int.sub_eq_add_neg,a (-26) (by decide) (by decide),a (-25) (by decide) (by decide),
   a (-21) (by decide) (by decide),b 28 (by decide) (by decide),
   b 30 (by decide) (by decide),b 33 (by decide) (by decide)]

def Far (x y z : Int) := x+100 < y ∧ -x+100 < y ∧ z+100 < y
def Rays (x y z : Int) (v : Nat) : Prop :=
 (Far x y z → v = 9 → -3 ≤ x ∧ x ≤ z-21) ∧
 (Far x y z → (x = -3 ∧ y%4 = 3) ∨ (x = z-21 ∧ y%4 = (z+3)%4) → v = 9) ∧
 (Far y x z → v = 9 → -8 ≤ y ∧ y ≤ 8) ∧
 (Far x (-y) z → v = 9 → -8 ≤ x ∧ x ≤ 8) ∧
 (Far y (-x) z → v = 9 → -8 ≤ y ∧ y ≤ 8)

theorem not_near {x y z : L} (r : Args) (f : Far (x.atP r) (y.atP r) (z.atP r)) :
    ¬near x y z = true := by
 unfold Far at f
 simp only [near,Bool.or_eq_true]
 rintro ((h|h)|h) <;> have t := L.below_ev _ r _ h <;>
   simp only [L.minus_ev,L.plus_ev] at t <;> omega

theorem narrow_ok {x y z : L} (r : Args) (h : narrow x y z)
    (f : Far (x.atP r) (y.atP r) (z.atP r)) : -8 ≤ x.atP r ∧ x.atP r ≤ 8 := by
 simp only [narrow,Bool.or_eq_true,Bool.and_eq_true] at h
 obtain ⟨a,b⟩ := h.resolve_left (not_near r f)
 exact ⟨x.above_ev r _ a,x.below_ev r _ b⟩

theorem rays_ok {x y z : L} {v : Nat} (r : Args) (hy : y.divOK) (hw : z.divOK) (h : testRays x y z v) :
    Rays (x.atP r) (y.atP r) (z.atP r) v := by
 simp only [testRays,north,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 refine ⟨?_,?_,?_,?_,?_⟩
 · intro f e
   obtain ⟨a,b⟩ := ((h.1.resolve_left (not_near r f)).1).resolve_left (by omega)
   have t := L.below_ev _ r _ b
   rw [L.minus_ev] at t
   exact ⟨x.above_ev r _ a,by omega⟩
 · intro f g
   apply Classical.byContradiction; intro ne
   have t := (h.1.resolve_left (not_near r f)).2
   have mm := (y.div_ev r hy).2
   obtain ⟨a,b⟩ := t.resolve_left (by omega)
   have mw := (z.div_ev r hw).2
   rcases g with ⟨gx,gy⟩|⟨gx,gy⟩
   · rcases a with (a|a)|a
     · omega
     · have := x.below_ev r _ a; omega
     · have := x.above_ev r _ a; omega
   · rcases b with (b|b)|b
     · omega
     · have t := L.below_ev _ r _ b; rw [L.minus_ev] at t; omega
     · have t := L.above_ev _ r _ b; rw [L.minus_ev] at t; omega
 · intro f e
   exact narrow_ok r (h.2.resolve_left (by omega)).1.1 f
 · intro f e
   apply narrow_ok r (h.2.resolve_left (by omega)).1.2
   simpa using f
 · intro f e
   apply narrow_ok r (h.2.resolve_left (by omega)).2
   simpa using f

theorem orig_ok {x y : L} (r : Args) (h : orig x y) :
    (x.atP r,y.atP r) = ((0,0) : Pt) := by
 simp only [orig,Bool.and_eq_true,decide_eq_true_eq] at h
 rw [x.constant_ev r h.1.1,y.constant_ev r h.1.2,h.2.1,h.2.2]

theorem chains_ok (r : Args) (l : List (Event Q)) (k : Q) (b : Bool)
    (h : chains l k b) : Chain (l.map (project r)) (k.atP r) b := by
 induction l generalizing k b with
 | nil => trivial
 | cons a l ih =>
    simp only [chains,Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := ih _ _ h.2
    rw [Q.shift_ev] at hz
    exact ⟨k.le_ev _ r h.1.1,h.1.2,hz⟩

structure Local (B : Board) (F : Chart) (p : Pt) (Z : Int) : Prop where
 size : 0 < (F p).length ∧ (F p).length ≤ 12
 rays : Rays p.1 p.2 Z (F p).length
 chain : Chain (F p) 0 (B p)
 prev : ∀ a ∈ F p, (a.t = 0 ∧ p = (0,0) ∧ a.d = Dir.n) ∨
   ∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d
 next : ∀ a ∈ F p, ∃ v ∈ F (go p a.out), v.t = a.t+1 ∧ v.d = a.out

theorem cache_eq {α : Type} (f : Dir → α) (d : Dir) : cache f d = f d := by
 cases d <;> rfl

theorem rdx (d : Dir) : dx (reverse d) = - dx d := by cases d <;> rfl
theorem rdy (d : Dir) : dy (reverse d) = - dy d := by cases d <;> rfl

theorem line_div (d : Int) (z : L) : (line d z).divOK := by
 simp [line,L.shift,L.times,L.divOK] <;> omega

theorem site_sound {A : Atlas} {d : Int} {x y z : L} (r : Args) (h : siteTest A d x y z) :
    Local (seed ((line d z).atP r)) (chart A (z.atP r)) (x.atP r,y.atP r) ((line d z).atP r) := by
 simp only [siteTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨hs,hf⟩,len⟩,hc⟩,hr⟩,ht⟩ := h
 have he := forms_ok A hs r
 constructor
 · rw [he,List.length_map]; exact len
 · rw [he,List.length_map]
   exact rays_ok r (show y.divOK from by simp only [stable,Bool.and_eq_true] at hs; exact hs.1.1.1.1.1.1.1.1.2) (line_div d z) hr
 · rw [he,fixed_ok r hf]
   have g := chains_ok r _ _ _ hc
   simpa using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,links,cache_eq,neighbor,rdx,rdy,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at c
   rcases c.1 with ⟨o,t,d⟩|⟨st,e,hm,t,d⟩
   · left
     exact ⟨by simp [project,t],orig_ok r o,d⟩
   · right
     refine ⟨project r e,?_,?_,d⟩
     · have eq := forms_ok A st r
       simp only [L.shift_ev,← Int.sub_eq_add_neg] at eq
       have hv := List.mem_map_of_mem (f:=project r) hm
       rw [← eq] at hv
       exact hv
     · have g := congrArg (fun q => Q.atP q r) t
       simpa [project] using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,links,cache_eq,neighbor,List.any_eq_true,decide_eq_true_eq] at c
   obtain ⟨st,e,hm,t,d⟩ := c.2
   refine ⟨project r e,?_,?_,d⟩
   · have eq := forms_ok A st r
     simp only [L.shift_ev] at eq
     have hv := List.mem_map_of_mem (f:=project r) hm
     rw [← eq] at hv
     exact hv
   · simp [project,t]

theorem global_sound {A : Atlas} {d : Int} (h : ∀ a < 15, checks (siteTest A d) a)
    {z : Int} (hz : 10 ≤ z) (p : Pt) :
    Local (seed (4*z+d)) (chart A z) p (4*z+d) := by
 obtain ⟨x,y,v,r,hx,hp,hv⟩ := exhaustive h p z hz
 rw [← hp,← hv]
 simpa only [line,L.shift_ev,L.times_ev] using site_sound r hx
end Ant
