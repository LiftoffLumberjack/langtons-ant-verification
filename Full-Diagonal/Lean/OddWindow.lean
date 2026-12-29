import OddRoute
import OddExit
namespace Earlier.OddPatch
open Earlier.Patch (Rows seek)
def blocks (D : Route) : Nat :=
 match D.branch with
 | .swB => 52
 | _ => 32
open Density.Highway (Heading)
abbrev HState := Density.Highway.State
def ref (D : Route) (i : Nat) := Density.Highway.run (template D.heading D.mask) i
def look (D : Route) (A : Rows) (p : Pt) (lag : Nat) (d : Heading) (b : Bool) :=
 let h := Patch.axis 3
 seek D.f A h ((applyH h D.X).shift p.1) ((applyH h D.Y).shift p.2) (fun es =>
   es.any (fun e => decide (e.t.shift lag = applyH h D.T ∧
     Fast.compass (copyDir e.d) = d ∧ e.b = b)))

def behind (D : Route) (i k : Nat) : Pt :=
 let p := (ref D i).pos
 (p.1 - ((blocks D:Int)-(k:Int))*(drift D.branch).1,p.2 - ((blocks D:Int)-(k:Int))*(drift D.branch).2)

def mismatch (D : Route) (A : Rows) :=
 let p := back (behind D 0 0) D.heading
 let h := Patch.axis 3
 seek D.f A h ((applyH h D.X).shift p.1) ((applyH h D.Y).shift p.2) (fun es =>
   es.any (fun e => decide (e.t.shift (104*blocks D+1) = applyH h D.T ∧ e.b ≠ (ref D 103).read)))

def onsetTest (D : Route) (A : Rows) :=
 (applyH (Patch.axis 3) D.T).above (104*blocks D+1) && mismatch D A &&
 (List.range 104).all (fun i =>
  let v := ref D i
  (List.range (blocks D)).all fun k => look D A (behind D i k) ((104*blocks D)-(104*k+i)) v.heading v.read)
end Earlier.OddPatch
