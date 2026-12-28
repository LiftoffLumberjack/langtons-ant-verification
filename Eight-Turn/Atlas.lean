import Core
namespace Ant
set_option maxHeartbeats 2000000
structure Stamp where
 k : Int
 x : Int
 y : Int
 xx : Int
 yy : Int
 z : Int
 d : Dir
 b : Bool
 deriving Inhabited

abbrev Atlas := Std.HashMap (List Int) (Array (List Stamp))

def parseVisits : List Int → List Stamp
 | a::b::c::d::e::g::f::rest =>
   let dir := match f % 4 with | 0 => Dir.n | 1 => Dir.e | 2 => Dir.s | _ => Dir.w
   ⟨a,b,c,d,e,g,dir,decide (f ≥ 4)⟩ :: parseVisits rest
 | _ => []

def nums (s : String) := (s.splitOn ",").map (fun u => u.toInt?.getD 0)
def parseAtlas (tiles keys : String) : Atlas :=
 let t := ((tiles.splitOn ";").map fun s =>
    ((s.splitOn ":").map fun e => parseVisits (nums e)).toArray).toArray
 (keys.splitOn ";").foldl (fun acc line =>
   let k := nums line
   acc.insert (k.take 8) ((t[(k.getLast?.getD 0).toNat]?).getD #[])) {}

def cap (k x : Int) : Int := min k (max (-k) x)
def key (x y z : Int) := [cap 6 x,cap 6 y,cap 6 (x+y),cap 6 (x-y),
  cap 13 (x-z),cap 13 (y-z),cap 13 (0-x-z),cap 13 (0-y-z)]
def row (A : Atlas) (x y z i j : Int) :=
  ((A.getD (key x y z) #[])[(i*4+j).toNat]?).getD []

def Stamp.val (x y z : Int) (s : Stamp) : E :=
 ⟨s.k+s.x*x+s.y*y+s.z*z+s.xx*x*x+s.yy*y*y,s.d,s.b⟩
def Stamp.form (x y z : L) (s : Stamp) : Event Q :=
 let lin := (((L.times s.x x).plus (L.times s.y y)).plus (L.times s.z z)).shift s.k
 let t := (lin.quad.plus ((L.times s.xx x).prod x)).plus ((L.times s.yy y).prod y)
 ⟨t,s.d,s.b⟩
def project (r : Args) (s : Event Q) : E := ⟨s.t.atP r,s.d,s.b⟩
@[simp] theorem Stamp.form_ev (x y z : L) (s : Stamp) (r : Args) :
   project r (s.form x y z) = s.val (x.atP r) (y.atP r) (z.atP r) := by
  simp [project, form, val]
  <;> omega

def chart (A : Atlas) (z : Int) (p : Pt) : List E :=
 (row A (p.1/4) (p.2/4) z (p.1%4) (p.2%4)).map (Stamp.val (p.1/4) (p.2/4) z)
def forms (A : Atlas) (x y z : L) : List (Event Q) :=
 (row A x.by4.c y.by4.c z.c (x.c%4) (y.c%4)).map (Stamp.form x.by4 y.by4 z)

def frozen (k : Int) (x : L) := x.constant || x.above k || x.below (-k)
def stable (x y z : L) := x.divOK && y.divOK && frozen 6 x.by4 && frozen 6 y.by4 &&
 frozen 6 (x.by4.plus y.by4) && frozen 6 (x.by4.minus y.by4) &&
 frozen 13 (x.by4.minus z) && frozen 13 (y.by4.minus z) &&
 frozen 13 (((L.const 0).minus x.by4).minus z) &&
 frozen 13 (((L.const 0).minus y.by4).minus z)

theorem frozen_ok {k : Int} {x : L} (h : frozen k x) (r : Args) :
    cap k (x.atP r) = cap k x.c := by
 simp only [frozen,Bool.or_eq_true] at h
 rcases h with (h|h)|h
 · rw [x.constant_ev r h]
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   unfold cap; omega
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   unfold cap; omega

theorem forms_ok (A : Atlas) {x y z : L} (h : stable x y z) (r : Args) :
    chart A (z.atP r) (x.atP r,y.atP r) = (forms A x y z).map (project r) := by
 simp only [stable,Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,fx⟩,fy⟩,fp⟩,fm⟩,fa⟩,fb⟩,fc⟩,fd⟩ := h
 obtain ⟨dx',mx⟩ := x.div_ev r hx
 obtain ⟨dy',my⟩ := y.div_ev r hy
 have hp := frozen_ok fp r
 have hm := frozen_ok fm r
 have ha := frozen_ok fa r
 have hb := frozen_ok fb r
 have hc := frozen_ok fc r
 have hd := frozen_ok fd r
 simp only [L.plus_ev,L.minus_ev,L.const_ev] at hp hm ha hb hc hd
 simp only [chart,forms,List.map_map,Function.comp_def,Stamp.form_ev,dx',dy',mx,my,
   row,key,frozen_ok fx r,frozen_ok fy r,hp,hm,ha,hb,hc,hd]
 <;> rfl
end Ant
