import ColLookup
import ColStart

/-! Local checks for an unbounded family of post-contact trajectories. -/
namespace Earlier.Column
open Patch

structure Plan where
 S : Spec
 f : Layout
 T : L
 X : L
 Y : L
 a : Dir
 heading : Dir
 drift : Pt
 mask : List Pt

def atH (h t : L) := substL h (.const 0) t
def side (a : Dir) (x y : L) : L :=
 match a with
 | .n => y
 | .s => L.times (-1) y
 | .e => x
 | .w => L.times (-1) x

def linked (D : Plan) (A : Rows) (h x y : L) (e : Visit) :=
 decide (e.t = L.const 0 ∧ e.d = D.S.startDir ∧ x = atH h (startX D.S) ∧ y = atH h (startY D.S)) ||
 seek D.f A h (x.shift (-dx e.d)) (y.shift (-dy e.d)) (fun vs =>
    vs.any fun v => decide (v.t.shift 1 = e.t ∧ v.out = e.d))

def safe (D : Plan) (h x y : L) :=
 let a := x.minus (atH h D.X)
 let b := y.minus (atH h D.Y)
 (side D.a a b).below (-13) ||
 (a.constant && b.constant && decide ((a.c,b.c) ∈ D.mask))

def test (D : Plan) (A : Rows) (w : Block) (h z : L) :=
 let x := substL h z w.x
 let y := substL h z w.y
 let es := w.visits.map (sub h z)
 let b := (es.headD default).b
 testColor D.S h x y b &&
 order (atH h D.T) es (.const 0) b &&
 es.all (linked D A h x y) &&
 (!ink b es.length || safe D h x y)

def edgeTest (D : Plan) (A : Rows) (h : L) (p : Pt) :=
 seek D.f A h ((atH h D.X).shift p.1) ((atH h D.Y).shift p.2)
   (fun es => ink false es.length)

def gate (D : Plan) (A : Rows) (h : L) :=
 let X := atH h D.X
 let Y := atH h D.Y
 let T := atH h D.T
 ((side D.a X Y).minus (atH h (boundary D.S))).above 12 &&
 seek D.f A h (X.shift (-dx D.heading)) (Y.shift (-dy D.heading)) (fun es =>
    es.any fun e => decide (e.t.shift 1 = T ∧ e.out = D.heading)) &&
 D.mask.all (edgeTest D A h)

def check (D : Plan) (A : Rows) :=
 preCheck D.S && gate D A (Patch.axis 3) &&
 A.toList.all (fun e => domains e.2.moving (test D A e.2))
end Earlier.Column
