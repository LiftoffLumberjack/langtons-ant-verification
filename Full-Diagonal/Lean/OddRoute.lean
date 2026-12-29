import OddColors
import LookupCore
namespace Earlier.OddPatch

open Patch (Cut Rows Visit Block seek substL lin sub order axis domains)
open OddSetup (Branch)

structure Route where
 f : Cut
 branch : Branch
 u : L
 T : L
 X : L
 Y : L
 heading : Dir
 mask : List Pt

def origin (b : Branch) (u : L) (k : Int) :=
 (L.times (OddSetup.anchor b).i u).shift ((OddSetup.anchor b).c+k)

def linked (D : Route) (A : Rows) (h x y u : L) (e : Visit) :=
 decide (e.t = L.const 0 ∧ e.d = OddSetup.heading D.branch ∧
   x = origin D.branch u (OddSetup.delta D.branch).1 ∧
   y = origin D.branch u (OddSetup.delta D.branch).2) ||
 seek D.f A h (x.shift (-dx e.d)) (y.shift (-dy e.d)) (fun vs =>
    vs.any fun v => decide (v.t.shift 1 = e.t ∧ v.out = e.d))

def applyH (h t : L) := substL h (.const 0) t
def valueH (h : Int) (t : L) := lin h 0 t
@[simp] theorem applyH_ev (r : Args) (h t : L) : (applyH h t).atP r = valueH (h.atP r) t := by
 simp [applyH,valueH]

def side (b : Branch) (x y : L) : L :=
 match b with
 | .neA | .neB => y
 | .swA => L.times (-1) y
 | .swB => L.times (-1) x

def safe (D : Route) (h x y : L) :=
 let a := x.minus (applyH h D.X)
 let b := y.minus (applyH h D.Y)
 (side D.branch a b).below (-13) ||
 (a.constant && b.constant && decide ((a.c,b.c) ∈ D.mask))

def test (D : Route) (A : Rows) (w : Block) (h z : L) :=
 let x := substL h z w.x
 let y := substL h z w.y
 let u := applyH h D.u
 let es := w.visits.map (sub h z)
 let b := (es.headD default).b
 OddSetup.testColor D.branch u x y b &&
 order (applyH h D.T) es (.const 0) b &&
 es.all (linked D A h x y u) &&
 (!ink b es.length || safe D h x y)

def edgeTest (D : Route) (A : Rows) (h : L) (p : Pt) :=
 seek D.f A h ((applyH h D.X).shift p.1) ((applyH h D.Y).shift p.2)
   (fun es => ink false es.length)

def gate (D : Route) (A : Rows) (h : L) :=
 let X := applyH h D.X
 let Y := applyH h D.Y
 let u := applyH h D.u
 let T := applyH h D.T
 u.above 0 && ((side D.branch X Y).minus (L.times 4 u)).above 313 &&
 seek D.f A h (X.shift (-dx D.heading)) (Y.shift (-dy D.heading)) (fun es =>
    es.any fun e => decide (e.t.shift 1 = T ∧ e.out = D.heading)) &&
 D.mask.all (edgeTest D A h)

def verifyRoute (D : Route) (A : Rows) :=
 gate D A (Patch.axis 3) &&
 A.toList.all (fun e => domains e.2.moving (test D A e.2))

end Earlier.OddPatch
