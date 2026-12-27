/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Payden Miller
Use Lean 4.19.0 and its standard library. See README.md for scope and audit.
-/
import Std

namespace Exclusion
abbrev Pt := Int × Int
abbrev Paint := Std.HashSet Pt
inductive Dir where | n | e | s | w deriving DecidableEq, Repr
open Dir
def turn : Dir → Bool → Dir
| n, false => e | n, true => w
| e, false => s | e, true => n
| s, false => w | s, true => e
| w, false => n | w, true => s

def go (p : Pt) : Dir → Pt
| n => (p.1, p.2 + 1)
| e => (p.1+1,p.2)
| s => (p.1,p.2-1)
| w => (p.1-1,p.2)

structure State where
 pos : Pt
 dir : Dir
 black : Paint

def initial (l : List Pt) : State := ⟨(0,0), n, Std.HashSet.ofList l⟩

def step (s : State) : State :=
 let b := s.black.contains s.pos
 let d := turn s.dir b
 ⟨go s.pos d, d, if b then s.black.erase s.pos else s.black.insert s.pos⟩

def walk (s : State) (t : Nat) := Nat.repeat step t s

def covers (s : State) : Prop := ∀ p : Pt, ∃ t : Nat, (walk s t).pos = p

inductive Heading where | ne | nw | se | sw
open Heading

def move (h : Heading) (p : Pt) : Pt :=
 match h with
 | ne => (p.1+2,p.2+2)
 | nw => (p.1-2,p.2+2)
 | se => (p.1+2,p.2-2)
 | sw => (p.1-2,p.2-2)

def pull (h : Heading) (p : Pt) : Pt :=
 match h with
 | ne => (p.1-2,p.2-2)
 | nw => (p.1+2,p.2-2)
 | se => (p.1-2,p.2+2)
 | sw => (p.1+2,p.2+2)

def proj (h : Heading) (p : Pt) : Int :=
 match h with
 | ne => p.1+p.2
 | nw => -p.1+p.2
 | se => p.1-p.2
 | sw => -p.1-p.2

def checkPlane (h : Heading) (k : Int) (a b : Paint) : Bool :=
 (a.toList.all fun p => decide (proj h p < k) || b.contains (move h p)) &&
 (b.toList.all fun q => decide (proj h (pull h q) < k) || a.contains (pull h q))

def stays (h : Heading) (k : Int) (s : State) : Nat → Bool
| 0 => true
| t+1 => decide (k ≤ proj h s.pos) && stays h k (step s) t

def check (s : State) (t : Nat) (h : Heading) (k : Int) : Bool :=
 let a := walk s t
 let b := walk a 104
 decide (b.pos = move h a.pos) && decide (b.dir = a.dir) &&
 stays h k a 104 && checkPlane h k a.black b.black

def W : List Pt :=
 [(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),
  (-6,-6),(4,1),(-4,8),(2,9),(-2,8)]

def picked : List Pt → Nat → List Pt
| [], _ => []
| p::ps, m => if m%2=1 then p::picked ps (m/2) else picked ps (m/2)

def initialMask (i : Nat) : State := initial (picked W i)
def decode (r : Nat) : Heading :=
 match r % 4 with
 | 0 => ne
 | 1 => nw
 | 2 => se
 | _ => sw

def checked (i r : Nat) : Bool :=
 check (initialMask i) (104 * (r / 40000)) (decode r)
    (Int.ofNat ((r / 4)%10000) - 5000)

theorem pull_move (h : Heading) (p : Pt) : pull h (move h p) = p := by
 cases h <;> simp [move,pull]

theorem move_inj {h : Heading} {p q : Pt} (e : move h p = move h q) : p = q := by
 rw [← pull_move h p, e, pull_move]

theorem proj_move (h : Heading) (p : Pt) : proj h (move h p) = proj h p + 4 := by
 cases h <;> simp only [proj,move] <;> omega

theorem go_move (p : Pt) (h : Heading) (d : Dir) :
 go (move h p) d = move h (go p d) := by
 cases h <;> cases d <;> simp [go,move] <;> omega

theorem step_color (s : State) (p : Pt) :
 (step s).black.contains p =
   (if s.pos = p then !(s.black.contains p) else s.black.contains p) := by
 apply Bool.eq_iff_iff.mpr
 rcases s with ⟨q, d, b⟩
 by_cases a : q = p
 · subst q
   cases h : b.contains p <;>
     simp [step,h,← Std.HashSet.mem_iff_contains,Std.HashSet.mem_erase,Std.HashSet.mem_insert]
 · cases h : b.contains q <;>
     simp [step,h,a,← Std.HashSet.mem_iff_contains,Std.HashSet.mem_erase,Std.HashSet.mem_insert]

theorem planes {h : Heading} {k : Int} {a b : Paint}
 (hc : checkPlane h k a b = true) (p : Pt) (hp : k ≤ proj h p) :
 b.contains (move h p) = a.contains p := by
 simp only [checkPlane,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
            Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains] at hc
 apply Bool.eq_iff_iff.mpr
 constructor
 · intro hb
   have z := hc.2 (move h p) hb
   rw [pull_move] at z
   exact z.resolve_left (by omega)
 · intro ha
   exact (hc.1 p ha).resolve_left (by omega)

structure MatchOn (h : Heading) (k : Int) (a b : State) : Prop where
 pos : b.pos = move h a.pos
 dir : b.dir = a.dir
 ink : ∀ p, k ≤ proj h p → b.black.contains (move h p) = a.black.contains p

theorem next {h k a b} (m : MatchOn h k a b) (ha : k ≤ proj h a.pos) :
 MatchOn h k (step a) (step b) := by
 constructor
 · simp only [step,m.pos,m.dir,m.ink _ ha,go_move]
 · simp only [step,m.pos,m.dir,m.ink _ ha]
 · intro p hp
   rw [step_color,step_color,m.pos,m.ink _ hp]
   by_cases z : a.pos = p
   · simp [z]
   · have zz : move h a.pos ≠ move h p := fun w => z (move_inj w)
     simp [z,zz]

@[simp] theorem walk_zero (s : State) : walk s 0 = s := by rfl
theorem walk_succ (s : State) (t : Nat) : walk s (t+1) = step (walk s t) := by
 simp only [walk,Nat.repeat]
theorem walk_add (s : State) (x y : Nat) :
 walk s (x+y) = walk (walk s x) y := by
 induction y with
 | zero => simp
 | succ y ih => rw [← Nat.add_assoc, walk_succ, ih, walk_succ]

theorem stays_ok {h k a t} (u : stays h k a t = true)
 {j : Nat} (hj : j < t) : k ≤ proj h (walk a j).pos := by
 induction t generalizing j a with
 | zero => omega
 | succ t ih =>
   simp only [stays,Bool.and_eq_true,decide_eq_true_eq] at u
   cases j with
   | zero => exact u.1
   | succ j =>
     rw [Nat.add_comm, walk_add, walk_succ, walk_zero]
     exact ih u.2 (by omega)

