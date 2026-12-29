import ColSetup
import Rows
import Colors
namespace Earlier.Column
open Patch
structure Spec where
  y0 : Int
  stride : Int
  c0 : Int
  c1 : Int
  c2 : Int
  px : Int
  py : Int
  startDir : Dir
  radius : Int
def height (S : Spec) (h : Int) := S.y0 + S.stride * (h-3)
def startX (S : Spec) : L := .const S.px
def startY (S : Spec) : L := ⟨S.py-3*S.stride,S.stride,0⟩
def boundary (S : Spec) : L := ⟨S.radius-3*S.stride.natAbs,S.stride.natAbs,0⟩
def clock (S : Spec) (h : Int) := (S.c0+S.c1*(h-3)+S.c2*((h-3)*(h-3))).toNat
end Earlier.Column
