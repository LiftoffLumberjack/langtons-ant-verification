import Highway
/- Finite escape certificates. The fast interpreter rejects any out-of-bounds
read. A successful result is proved correct for the infinite board in FnProof. -/
namespace ColumnScan
open Density.Highway
def rad : Nat := 2176
def width : Nat := 4352
def cells : Nat := width*width
def zero : ByteArray := ⟨Array.replicate cells 0⟩
def pos (x y : Nat) : Pt := ((x:Int) - rad, (y:Int) - rad)
def index (z : Pt) : Nat := (z.1+rad).toNat + width*(z.2+rad).toNat
def inside (z : Pt) : Bool :=
  decide (-(rad:Int) ≤ z.1 ∧ z.1 < (rad:Int) ∧ -(rad:Int) ≤ z.2 ∧ z.2 < (rad:Int))
def read (b : ByteArray) (z : Pt) : Bool :=
  if inside z then
    if h : index z < b.size then b.get (index z) h == 1 else false
  else false
def paint (b : ByteArray) (z : Pt) : ByteArray :=
  if h : index z < b.size then b.set (index z) 1 h else b
def load : List Pt → ByteArray
  | [] => zero
  | p :: l => paint (load l) p

structure Frame where
  x : Nat
  y : Nat
  h : Heading
  b : ByteArray

def state (x y : Nat) (h : Heading) (b : ByteArray) : State :=
  ⟨pos x y, h, read b⟩
def Frame.view (u : Frame) := state u.x u.y u.h u.b

def loop : Nat → Nat → Nat → Heading → ByteArray → Option Frame
  | 0, x,y,h,b => some ⟨x,y,h,b⟩
  | t+1,x,y,h,b =>
    if x < width && y < width then
      let i := x+width*y
      if ht : i < b.size then
        let bit := b.get i ht == 1
        let d := turn h bit
        let bytes := b.set i (if bit then 0 else 1) ht
        match d with
        | .north => loop t x (y+1) d bytes
        | .east => loop t (x+1) y d bytes
        | .south => if y=0 then none else loop t x (y-1) d bytes
        | .west => if x=0 then none else loop t (x-1) y d bytes
      else none
    else none

def rayTest (s u : State) (d : Pt) : Bool :=
  decide (u.pos = shift s.pos d) &&
  decide (u.heading = s.heading) &&
  (List.range 104).all fun i =>
    let z := (run s i).pos
    (List.range (rad+104+1)).all fun k =>
       s.board (ray z d k) == u.board (ray z d (k+1))

def accept (l : List Pt) (T : Nat) (d : Pt) : Bool :=
  l.all inside && decide (Diagonal d) &&
  match loop T rad rad .north (load l) with
  | none => false
  | some q =>
    inside q.view.pos &&
    match loop 104 q.x q.y q.h q.b with
    | none => false
    | some w => rayTest q.view w.view d
end ColumnScan
