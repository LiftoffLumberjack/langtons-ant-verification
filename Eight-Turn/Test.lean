import Atlas
import Grid
namespace Ant
def base : List Pt := [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6), (4, 1), (-4, 8), (2, 9), (-2, 8)]
def marks (z : Int) : List Pt := [(z-26,z+28),(z-25,z+30),(z-21,z+33)] ++ base
def seed (z : Int) (p : Pt) := decide (p ∈ marks z)
def safe (x : L) := x.constant || x.below (-34) || x.above 34
def fixedSite (x y z : L) := safe x && safe y && safe (x.minus z) && safe (y.minus z)
def orig (x y : L) := x.constant && y.constant && decide (x.c = 0 ∧ y.c = 0)
def chains : List (Event Q) → Q → Bool → Bool
 | [],_,_ => true
 | a::l,k,b => k.le a.t && decide (a.b = b) && chains l (a.t.shift 1) (!b)


def line (d : Int) (z : L) := (L.times 4 z).shift d

/-- Evaluate each of four neighbors once, sharing its visits across links. -/
def four {α : Type} (n e s w : α) : Dir → α
 | .n => n
 | .e => e
 | .s => s
 | .w => w

@[noinline] def cache {α : Type} (f : Dir → α) :=
 four (f .n) (f .e) (f .s) (f .w)

def reverse : Dir → Dir
 | .n => .s
 | .s => .n
 | .e => .w
 | .w => .e

def neighbor (A : Atlas) (x y z : L) (d : Dir) :=
 let u := x.shift (dx d)
 let v := y.shift (dy d)
 (stable u v z, forms A u v z)

abbrev Views := Dir → Bool × List (Event Q)
def links (x y : L) (v : Views) (a : Event Q) :=
 let prev := v (reverse a.d)
 let next := v a.out
 ((orig x y && decide (a.t = Q.const 0 ∧ a.d = Dir.n)) ||
   (prev.1 && prev.2.any fun e => decide (e.t.shift 1 = a.t ∧ e.out = a.d))) &&
 (next.1 && next.2.any fun e => decide (e.t = a.t.shift 1 ∧ e.d = a.out))

def near (x y w : L) := (y.minus x).below 100 || (y.plus x).below 100 ||
 (y.minus w).below 100
def narrow (x y w : L) := near x y w || (x.above (-8) && x.below 8)
def north (x y w : L) (v : Nat) :=
 let u := x.minus w
 near x y w ||
 ((decide (v ≠ 9) || (x.above (-3) && u.below (-21))) &&
  (decide (v = 9) ||
   ((decide (y.c % 4 ≠ 3) || x.below (-4) || x.above (-2)) &&
    (decide (y.c % 4 ≠ (w.c+3)%4) || u.below (-22) || u.above (-20)))))
def testRays (x y w : L) (v : Nat) :=
 north x y w v && (decide (v ≠ 9) ||
 (narrow y x w && narrow x (L.times (-1) y) w && narrow y (L.times (-1) x) w))

def siteTest (A : Atlas) (d : Int) (x y z : L) :=
 let l := forms A x y z
 let w := line d z
 stable x y z && fixedSite x y w && decide (0 < l.length ∧ l.length ≤ 12) &&
    chains l (Q.const 0) (seed w.c (x.c,y.c)) &&
    testRays x y w l.length &&
    l.all (links x y (cache (neighbor A x y z)))

def startTest (A : Atlas) (z : L) :=
 stable (.const 0) (.const 0) z &&
 ((forms A (.const 0) (.const 0) z).any fun a => decide (a.t = Q.const 0))

def starts (A : Atlas) :=
 startTest A (.const 10) && startTest A (.const 11) && startTest A (.const 12) &&
 startTest A (.const 13) && startTest A ⟨14,1,0,0⟩
end Ant
