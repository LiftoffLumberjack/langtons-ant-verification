import Colors
/-! First encounter, direction and prior visits for all four odd progressions. -/
namespace Earlier.OddSetup
def startBoard (x : Int) (p : Pt) : Bool :=
  decide (p ∈ [(x,x+54),(x+1,x+56),(x+5,x+59)] ++ base)
open Thirteen (arg atlas correctness)
set_option maxHeartbeats 4000000

inductive Branch where | neA | neB | swA | swB
open Branch

def anchor : Branch → L
 | neA => ⟨175,4,0⟩
 | neB => ⟨177,4,0⟩
 | swA => ⟨-255,-4,0⟩
 | swB => ⟨-257,-4,0⟩

def clock : Branch → Q
 | neA => ⟨868722,29832,0,256,0,0⟩
 | neB => ⟨883670,30088,0,256,0,0⟩
 | swA => ⟨983344,31752,0,256,0,0⟩
 | swB => ⟨999236,32008,0,256,0,0⟩

def delta : Branch → Pt
 | neA | neB => (0,54)
 | swA | swB => (5,59)
def heading : Branch → Dir
 | neA | neB => .n
 | swA | swB => .s

def xAt (b : Branch) (h : Nat) := (anchor b).atP (arg h)
def time (b : Branch) (h : Nat) := ((clock b).atP (arg h)).toNat
def site (b : Branch) (h : Nat) (p : Pt) := (xAt b h+p.1,xAt b h+p.2)
def added (x : Int) : List Pt := [(x,x+54),(x+1,x+56),(x+5,x+59)]

def late (b : Branch) (p : Pt) :=
 let x := (anchor b).shift p.1
 let y := (anchor b).shift p.2
 Thirteen.stable x y && (Thirteen.forms atlas x y).all (fun a => (clock b).le a.t)

def check (b : Branch) :=
 let p := delta b
 (late b (0,54) && late b (1,56) && late b (5,59)) &&
 (Thirteen.stable ((anchor b).shift p.1) ((anchor b).shift p.2) &&
  (Thirteen.forms atlas ((anchor b).shift p.1) ((anchor b).shift p.2)).any (fun a =>
     decide (a.t = clock b ∧ a.d = heading b)))

theorem cert (b : Branch) : check b = true := by cases b <;> native_decide

theorem atSite (b : Branch) (h : Nat) (p : Pt)
    (hs : Thirteen.stable ((anchor b).shift p.1) ((anchor b).shift p.2)) :
    Thirteen.chart atlas (site b h p) =
       (Thirteen.forms atlas ((anchor b).shift p.1) ((anchor b).shift p.2)).map (project (arg h)) := by
 simpa only [site,xAt,L.shift_ev] using Thirteen.forms_ok atlas hs (arg h)

theorem avoids (b : Branch) (h : Nat) (p : Pt) (q : late b p)
    (t : Nat) (ht : t < time b h) : (run Thirteen.seed t).p ≠ site b h p := by
 intro eq
 have hs := Bool.and_eq_true_iff.mp q
 obtain ⟨a,ha,et⟩ := (correctness.fits t).existsHere
 rw [eq,atSite b h p hs.1] at ha
 obtain ⟨s,hm,rfl⟩ := List.mem_map.mp ha
 have lb := Q.le_ev _ _ (arg h) (List.all_eq_true.mp hs.2 _ hm)
 change s.t.atP (arg h) = t at et
 unfold time at ht
 omega

theorem noMark (b : Branch) (h t : Nat) (ht : t < time b h) :
    (run Thirteen.seed t).p ∉ added (xAt b h) := by
 have q := cert b
 simp only [check,Bool.and_eq_true] at q
 have a := avoids b h _ q.1.1.1 t ht
 have c := avoids b h _ q.1.1.2 t ht
 have d := avoids b h _ q.1.2 t ht
 simp only [site,Int.add_zero] at a c d
 simp [added,a,c,d]

theorem prefix_eq (b : Branch) (h t : Nat) (ht : t ≤ time b h) :
    run (startBoard (xAt b h)) t = run Thirteen.seed t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   have eq : startBoard (xAt b h) (run Thirteen.seed t).p =
       Thirteen.seed (run Thirteen.seed t).p := by
     change decide ((run Thirteen.seed t).p ∈ added (xAt b h) ++ base) = _
     simp only [List.mem_append,noMark b h t ht,false_or]
     rfl
   rw [run,run,ih (by omega)]
   unfold step State.read
   rw [eq]

theorem firstContact (b : Branch) (h : Nat) :
    let B := startBoard (xAt b h)
    let s := run B (time b h)
    (time b h : Int) = (clock b).atP (arg h) ∧
    (∀ t < time b h, (run B t).p ∉ added (xAt b h)) ∧
    s.p = site b h (delta b) ∧ s.d = heading b ∧
    ∀ p, s.hits p = prior (Thirteen.chart atlas p) ((clock b).atP (arg h)) := by
 have q := cert b
 simp only [check,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at q
 obtain ⟨a,ha,ht,hd⟩ := q.2.2
 have mem : project (arg h) a ∈ Thirteen.chart atlas (site b h (delta b)) := by
   rw [atSite b h _ q.2.1]
   exact List.mem_map_of_mem ha
 have v : (project (arg h) a).t = (clock b).atP (arg h) := by simp [project,ht]
 have nn := (correctness.chain _).low mem
 rw [v] at nn
 have eq : (time b h : Int) = (clock b).atP (arg h) := Int.toNat_of_nonneg nn
 have fit := correctness.fits (time b h)
 have m := fit.unique _ _ mem (v.trans eq.symm)
 dsimp only
 rw [prefix_eq b h _ (Nat.le_refl _)]
 refine ⟨eq,?_,m.1.symm,m.2.symm.trans hd,?_⟩
 · intro t lt
   rw [prefix_eq b h _ (by omega)]
   exact noMark b h t lt
 · intro p
   rw [fit.hits,eq]

end Earlier.OddSetup
