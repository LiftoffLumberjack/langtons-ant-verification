import Rows
import Fold
/-!
Recover a row key and a strip index from a physical site. The two
coordinates sometimes use the same insertion and sometimes complementary
insertions. A symbolic lookup fails whenever it cannot justify its choice.
-/
namespace Earlier.Column
open Patch
structure Layout where
 d : Int
 B : Int
 c : Int
 hi : Int

structure Move (α : Type) where
 m : Bool
 z : α
 u : α

def zone (f : Layout) (h a : Int) : Nat :=
 if a < 40 then 0
 else if a-f.d*h < f.hi then 1
 else if a-f.d*h < f.B-f.hi then 0
 else if a-2*(f.d*h) < f.B-40 then 2
 else 0

def zoneL (f : Layout) (h a : L) : Option Nat :=
 let p := a.minus (L.times f.d h)
 let q := a.minus (L.times 2 (L.times f.d h))
 if a.below 39 then some 0
 else if !(a.above 40) then none
 else if p.below (f.hi-1) then some 1
 else if !(p.above f.hi) then none
 else if p.below (f.B-f.hi-1) then some 0
 else if !(p.above (f.B-f.hi)) then none
 else if q.below (f.B-40-1) then some 2
 else if q.above (f.B-40) then some 0
 else none

def lane (f : Layout) (h a : Int) : Move Int :=
 if a < f.c then ⟨false,0,0⟩
 else if a-f.d*h < f.c then
   let z := (a-f.c)/f.d
   ⟨true,z,z⟩
 else if a-f.d*h < f.B-f.c then ⟨false,0,h⟩
 else if a-2*(f.d*h) < f.B-f.c then
   let z := (a-f.d*h-(f.B-f.c))/f.d
   ⟨true,z,h+z⟩
 else ⟨false,0,2*h⟩

def quotient (d : Int) (t : L) : Option L :=
 if (d=8 ∨ d=16) ∧ t.i%d=0 ∧ t.j%d=0 then some ⟨t.c/d,t.i/d,t.j/d⟩ else none

def laneL (f : Layout) (h a : L) : Option (Move L) :=
 let p := a.minus (L.times f.d h)
 let q := a.minus (L.times 2 (L.times f.d h))
 if a.below (f.c-1) then some ⟨false,.const 0,.const 0⟩
 else if !(a.above f.c) then none
 else if p.below (f.c-1) then
    (quotient f.d (a.shift (-f.c))).map fun z => ⟨true,z,z⟩
 else if !(p.above f.c) then none
 else if p.below (f.B-f.c-1) then some ⟨false,.const 0,h⟩
 else if !(p.above (f.B-f.c)) then none
 else if q.below (f.B-f.c-1) then
    (quotient f.d (p.shift (-(f.B-f.c)))).map fun z => ⟨true,z,h.plus z⟩
 else if q.above (f.B-f.c) then some ⟨false,.const 0,L.times 2 h⟩
 else none

def other (f : Layout) (h b : Int) (i j : Nat) (v : Move Int) : Move Int :=
 if i=0 ∨ j=0 then lane f h b
 else if i=j then v else ⟨v.m,v.z,2*h-v.u⟩

def otherL (f : Layout) (h b : L) (i j : Nat) (v : Move L) : Option (Move L) :=
 if i=0 ∨ j=0 then laneL f h b
 else if i=j then some v else some ⟨v.m,v.z,(L.times 2 h).minus v.u⟩

def addr (f : Layout) (h x y : Int) : Label × Int :=
 let a := sign x*x
 let b := sign y*y
 let u := lane f h a
 let v := other f h b (zone f h a) (zone f h b) u
 ((x-sign x*f.d*u.u,y-sign y*f.d*v.u,u.m || v.m),if u.m then u.z else v.z)

def locate (f : Layout) (h x y : L) : Option (Label × L) := do
 let a := mag x
 let b := mag y
 let i ← zoneL f h a
 let j ← zoneL f h b
 let u ← laneL f h a
 let v ← otherL f h b i j u
 let X := x.minus (L.times (sign x.c*f.d) u.u)
 let Y := y.minus (L.times (sign y.c*f.d) v.u)
 if signedOK x && signedOK y && X.constant && Y.constant then
   some ((X.c,Y.c,u.m || v.m),if u.m then u.z else v.z)
 else none
end Earlier.Column
