import Test

namespace Ant.Mark
def letters : List Bool := [false,true,false,true,false,false,true,true]

/-- A witness to a match or to a mismatch, following only certified links. -/
def probe (A : Atlas) (z : L) (goal : Bool) :
    List Bool → L → L → Event Q → Bool
 | [],_,_,_ => goal
 | b::bs,x,y,a =>
    if a.b = b then
     let u := x.shift (dx a.out)
     let v := y.shift (dy a.out)
     stable u v z && (forms A u v z).any fun e =>
       decide (e.t = a.t.shift 1) && probe A z goal bs u v e
    else !goal

def stamp (k z : L) (b c f : Int) : Q :=
 (((L.times b k).plus (L.times f z)).shift c).quad.plus ((L.times 256 k).prod k)

def schedule (o : Bool) (k z : L) : List Q :=
 if o then
    [stamp k z 728 (-626) (-48),stamp k z 984 (-354) (-48),
     stamp k z 984 (-122) (-80),stamp k z 984 (-78) (-80),
     stamp k z 856 (-492) (-48),stamp k z 920 (-331) (-48)]
 else
    [stamp k z 728 (-682) (-48),stamp k z 984 (-346) (-48),
     stamp k z 728 (-558) (-80),stamp k z 728 (-514) (-80),
     stamp k z 856 (-548) (-48),stamp k z 920 (-387) (-48)]

def small (x z : L) := (x.minus (L.times 4 z)).below 120 && (x.plus (L.times 4 z)).above (-120)
def test (A : Atlas) (o : Bool) (x y z : L) :=
 (small x z && small y z) ||
 (stable x y z && (forms A x y z).all fun a =>
    probe A z false letters x y a ||
    [y.by4, x.by4, (L.times (-1) y.by4).shift (-2)].any fun k =>
       k.above 0 && (schedule o k z).any (fun t => decide (t = a.t)))

def found (A : Atlas) (x y z : L) (t : Q) :=
 stable x y z && (forms A x y z).any fun a =>
   decide (a.t = t) && probe A z true letters x y a

def six (A : Atlas) (o : Bool) (z : L) :=
 let k := (z.plus ⟨0,0,1,0⟩).shift 60
 let t := L.times 4 k
 let w := (L.times 4 z).shift (if o then -2 else 0)
 let y := t.shift (if o then 3 else 1)
 let loc : List (L × L) :=
    [(.const (-1),t.shift 1),(.const 7,t.shift 3),
     (w.shift (-19),y),(w.shift (-25),y),
     (.const (-10),(L.times (-1) t).shift (-6)),(t.shift 1,.const (-4))]
 (schedule o k z).all fun q => loc.any fun p => found A p.1 p.2 z q

def axisZ (u : Nat) : L := if u < 30 then .const u else ⟨30,1,0,0⟩
def pass (A : Atlas) (o : Bool) :=
 (List.range 15).all (checks (test A o)) &&
 (List.range 21).all (fun u => six A o (axisZ (u+10)))
end Ant.Mark
