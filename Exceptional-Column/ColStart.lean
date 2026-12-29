import ColSpec
/-!
Executable first-contact tests. The symbolic row parameter h starts at three.
All six coefficients of each time polynomial participate in comparisons.
-/
namespace Earlier.Column
open Patch

def heightForm (S : Spec) (h : L) :=
 (L.times S.stride (h.shift (-3))).shift S.y0

def timeForm (S : Spec) (h : L) :=
 let n := h.shift (-3)
 ((L.times S.c1 n).shift S.c0).quad.plus ((L.times S.c2 n).prod n)

def late (S : Spec) (x y : L) :=
 Thirteen.stable x y &&
 (Thirteen.forms Thirteen.atlas x y).all (fun e => (timeForm S (Patch.axis 3)).le e.t)

def preCheck (S : Spec) : Bool :=
 let h := Patch.axis 3
 let a := heightForm S h
 let x := substL h (.const 0) (startX S)
 let y := substL h (.const 0) (startY S)
 let R := substL h (.const 0) (boundary S)
 let T := timeForm S h
 let bound := R.above 40 && (R.minus a).above 6 && (R.plus a).above 6 &&
              T.le (Thirteen.lower R (-500))
 let avoid := late S (.const (-5)) a && late S (.const (-4)) (a.shift 2) &&
              late S (.const 0) (a.shift 5)
 let witness := Thirteen.stable x y &&
   (Thirteen.forms Thirteen.atlas x y).any (fun e => decide (e.t = T ∧ e.d = S.startDir))
 bound && avoid && witness

def knownPair (a x y : L) (i k : Int) :=
 Thirteen.known (x.shift (-i)) ((y.minus a).shift (-k))

def initialKnown (a x y : L) :=
 Thirteen.fixedSite x y && knownPair a x y (-5) 0 &&
 knownPair a x y (-4) 2 && knownPair a x y 0 5

def testColor (S : Spec) (h x y : L) (b : Bool) : Bool :=
 let t := timeForm S h
 let a := heightForm S h
 let l := Thirteen.forms Thirteen.atlas x y
 Thirteen.stable x y && initialKnown a x y && Thirteen.ordered t l &&
   decide (ink (board a.c (x.c,y.c)) (Thirteen.countBefore t l) = b)
end Earlier.Column
