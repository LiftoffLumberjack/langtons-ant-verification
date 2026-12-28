import Atlas
import Grid
namespace Ant
def base : List Pt := [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6), (4, 1), (-4, 8), (2, 9), (-2, 8)]
def marks (z : Int) : List Pt := [(4*z-26,4*z+28),(4*z-25,4*z+30),(4*z-21,4*z+33)] ++ base
def seed (z : Int) (p : Pt) := decide (p ∈ marks z)
def safe (x : L) := x.constant || x.below (-34) || x.above 34
def fixedSite (x y z : L) := safe x && safe y && safe (x.minus (L.times 4 z)) && safe (y.minus (L.times 4 z))
def orig (x y : L) := x.constant && y.constant && decide (x.c = 0 ∧ y.c = 0)
def chains : List (Event Q) → Q → Bool → Bool
 | [],_,_ => true
 | a::l,k,b => k.le a.t && decide (a.b = b) && chains l (a.t.shift 1) (!b)

def comesFrom (A : Atlas) (x y z : L) (a : Event Q) :=
  (orig x y && decide (a.t = Q.const 0 ∧ a.d = Dir.n)) ||
  (let u := x.shift (-(dx a.d))
   let v := y.shift (-(dy a.d))
   stable u v z && (forms A u v z).any fun e =>
       decide (e.t.shift 1 = a.t ∧ e.out = a.d))

def goesTo (A : Atlas) (x y z : L) (a : Event Q) :=
  let u := x.shift (dx a.out)
  let v := y.shift (dy a.out)
  stable u v z && (forms A u v z).any fun e =>
       decide (e.t = a.t.shift 1 ∧ e.d = a.out)


def near (x y z : L) := (y.minus x).below 100 || (y.plus x).below 100 ||
 (y.minus (L.times 4 z)).below 100
def narrow (x y z : L) := near x y z || (x.above (-12) && x.below 12)
def north (x y z : L) (v : Nat) :=
 let d := x.minus (L.times 4 z)
 near x y z ||
 ((decide (v ≠ 9) || (x.above (-3) && d.below (-21))) &&
  (decide (v = 9) || decide (y.c % 4 ≠ 3) ||
   ((x.below (-4) || x.above (-2)) && (d.below (-22) || d.above (-20)))))
def testRays (x y z : L) (v : Nat) :=
 north x y z v && (decide (v ≠ 9) ||
 (narrow y x z && narrow x (L.times (-1) y) z && narrow y (L.times (-1) x) z))

def siteTest (A : Atlas) (x y z : L) :=
 let l := forms A x y z
 stable x y z && fixedSite x y z && decide (0 < l.length ∧ l.length ≤ 12) &&
    chains l (Q.const 0) (seed z.c (x.c,y.c)) &&
    testRays x y z l.length &&
    l.all (fun a => comesFrom A x y z a && goesTo A x y z a)
end Ant
