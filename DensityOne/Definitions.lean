import Std

/-!
# Definitions for the two density-one theorems

This reading copy uses Lean 4.19.0 and Std alone. The declarations below
are excerpts from Ant-Density-One-Lean.zip at commit 7fc14cd.
Source line numbers refer to the Lean directory in that archive.

The final #check commands type-check the propositions of Density.One.both
and Density.One.fromMillion. Their proofs are in DensityOne.lean and its
imports. Run this file separately to avoid duplicate declarations.
-/

namespace Density.Highway

-- Highway.lean, lines 17–56
abbrev Pt := Int × Int
abbrev Board := Pt → Bool

inductive Heading where
  | north | east | south | west
  deriving DecidableEq, Repr
open Heading

/-- White is false. Black is true. -/
def turn : Heading → Bool → Heading
  | north, false => east  | north, true => west
  | east,  false => south | east,  true => north
  | south, false => west  | south, true => east
  | west,  false => north | west,  true => south

def shift (p d : Pt) : Pt := (p.1 + d.1, p.2 + d.2)

def unitVec : Heading → Pt
  | north => (0, 1)
  | east  => (1, 0)
  | south => (0, -1)
  | west  => (-1, 0)

structure State where
  pos : Pt
  heading : Heading
  board : Board

def start (b : Board) : State := ⟨(0, 0), north, b⟩

def State.read (s : State) : Bool := s.board s.pos

def step (s : State) : State :=
  let out := turn s.heading s.read
  ⟨shift s.pos (unitVec out), out, fun z =>
    if z = s.pos then !s.read else s.board z⟩

def run (s : State) : Nat → State
  | 0 => s
  | t+1 => step (run s t)

-- Highway.lean, lines 150–154
/-- Read at time t+n compared with the read at time t. -/
structure Echo (d : Pt) (s u : State) : Prop where
  pos : u.pos = shift s.pos d
  heading : u.heading = s.heading
  color : u.read = s.read

-- Highway.lean, lines 181–182
def Diagonal (d : Pt) : Prop :=
  (d.1 = 2 ∨ d.1 = -2) ∧ (d.2 = 2 ∨ d.2 = -2)

-- Highway.lean, lines 350–353
def HighwayFrom (s : State) (T : Nat) : Prop :=
  ∃ d, Diagonal d ∧ ∀ t, T ≤ t → Echo d (run s t) (run s (t+104))

def Covers (s : State) : Prop := ∀ z, ∃ t, (run s t).pos = z

-- Highway.lean, lines 413–414
def fromList (marks : List Pt) : State :=
  start fun z => decide (z ∈ marks)

end Density.Highway

namespace Density.Box

-- Box.lean, lines 13–22
def marks13 : List (Int × Int) :=
  [(-9,-6), (-8,-7), (-7,-8), (-6,-7), (-6,-6), (-5,-1), (-4,-2),
   (-4,8), (-3,-2), (-3,1), (-2,8), (2,9), (4,1)]

def marks15 : List (Int × Int) :=
  [(-1,-3), (0,-8), (1,-6), (1,-4), (1,1), (1,3), (2,-4), (2,-3),
   (2,-2), (2,0), (3,-3), (3,-1), (4,-2), (4,-1), (5,-2)]

def segment (R : Nat) : List Int :=
  (List.range (2 * R + 1)).map (fun i : Nat => (i : Int) - R)

-- Box.lean, lines 39–40
def square (R : Nat) : List (Int × Int) :=
  (segment R).flatMap fun x => (segment R).map fun y => (x,y)

-- Box.lean, lines 73–78
def removeMarks : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], xs => xs
  | p :: ps, xs => removeMarks ps (xs.erase p)

def eligible (marks : List (Int × Int)) (R : Nat) : List (Int × Int) :=
  removeMarks marks (square R)

end Density.Box

namespace Density.Result
open Box Highway
open scoped Classical

-- Result.lean, lines 18–21
/-- Classical filtering is used only to *define* the finite counts. There is
no assumption that unbounded escape or coverage is algorithmically decidable. -/
noncomputable def selected (S : List Pt) (R : Nat) (P : Pt → Prop) : List Pt :=
  (eligible S R).filter (fun z => decide (P z))

-- Result.lean, lines 30–32
def Escapes (S : List Pt) (z : Pt) := ∃ t, HighwayFrom (fromList (z :: S)) t
def Misses (S : List Pt) (z : Pt) := ¬ Escapes S z
def Preserves (S : List Pt) (z : Pt) := Covers (fromList (z :: S))

end Density.Result

namespace Density.One
open Box Highway Result
open scoped Classical

-- DensityBase.lean, lines 33–35
noncomputable def H (S : List Pt) (R : Nat) := (selected S R (Escapes S)).length
noncomputable def N (S : List Pt) (R : Nat) := (selected S R (Misses S)).length
noncomputable def C (S : List Pt) (R : Nat) := (selected S R (Preserves S)).length

-- DensityBase.lean, lines 43–48
/-- Integer formulation of the limit. For every k > 0, the proportion
eventually lies strictly above 1 − 1/k and at most one. -/
def DensityOne (S : List Pt) : Prop :=
  ∀ k : Nat, 0 < k → ∃ R₀, ∀ R : Nat, R₀ ≤ R →
    let E := (eligible S R).length
    0 < E ∧ (k-1)*E < k*H S R ∧ H S R ≤ E

-- Proportions.lean, lines 13–13
abbrev E (S : List Pt) (R : Nat) := (eligible S R).length

-- Proportions.lean, lines 59–60
def Million (S : List Pt) : Prop :=
  ∀ R : Nat, 1000000 ≤ R → 624*E S R < 625*H S R

-- Density.One.both
#check (DensityOne marks13 ∧ DensityOne marks15 : Prop)

-- Density.One.fromMillion
#check (Million marks13 ∧ Million marks15 : Prop)

end Density.One
