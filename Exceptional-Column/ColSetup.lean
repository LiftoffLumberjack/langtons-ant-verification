import Segment
import Ant13
import Highway
namespace Earlier.Column
def extra (y : Int) : List Pt := [(-5,y),(-4,y+2),(0,y+5)]
def sites (y : Int) : List Pt := extra y ++ base
def board (y : Int) : Board := fun p => decide (p ∈ sites y)
def Covers (y : Int) : Prop := ∀ p : Pt, ∃ t : Nat, (run (board y) t).p = p
def Escapes (y : Int) : Prop :=
  ∃ T, Density.Highway.HighwayFrom (Density.Highway.fromList (sites y)) T
def Exceptional (y : Int) : Prop := y = 10 ∨ y = 22 ∨ y = 38
end Earlier.Column
