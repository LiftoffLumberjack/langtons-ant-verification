import Negative
import Nonnegative
/-!
Five kinds of schedules. The first four have six starts per batch,
the exceptional one four. The local parameter u is the number of
two-square index increments from the first index of its kind.
-/
namespace Earlier.Readout

inductive Kind where
 | even | odd | earlierEven | earlierOdd | isolated
 deriving DecidableEq, Repr

def width : Kind → Nat
 | .isolated => 4
 | _ => 6

def indexOf (l : Kind) (u : Int) : Int :=
 match l with
 | .even => 2*u
 | .odd => 1+2*u
 | .earlierEven => -18+2*u
 | .earlierOdd => -17+2*u
 | .isolated => -4

def eventAt (l : Kind) (u k : Int) (r : Nat) : Int :=
 match l with
 | .even => (evenBatch (10+u) k).nth r
 | .odd => (oddBatch (10+u) k).nth r
 | .earlierEven => (sorted (endRows (-18+2*u)) k).nth r
 | .earlierOdd => (sorted (beginRows (-17+2*u)) k).nth r
 | .isolated => phase4 k r

def eventPlus (l : Kind) (u k : Int) (r : Nat) :=
 eventAt l u (k+((r / width l : Nat):Int)) (r % width l)

def diff (l : Kind) (u k : Int) (r : Nat) :=
 eventPlus l u k (r+1) - eventPlus l u k r

def answer (l : Kind) (r : Nat) (k u : Int) : Int × Int :=
 (indexOf l u, eventAt l u k r)

def signature (a b c d : Int) : Nat :=
 (a%32).toNat*32768 + (b%32).toNat*1024 + (c%32).toNat*32 + (d%32).toNat

end Earlier.Readout
