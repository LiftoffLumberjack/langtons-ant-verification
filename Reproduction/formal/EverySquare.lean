/-
SPDX-License-Identifier: MIT
MIT License

Copyright (c) 2026 Payden Miller

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Std

/-!
# Every square, or a highway?  •  Langton's ant

Standalone Lean 4.19.0 formalization, 26 December 2026. No Mathlib dependency.
The 15-cell seed is credited to “Not a chance” and a friend in the catalogue
at https://nasqret.github.io/langton/ . This file makes no claim of priority.

Entry points in namespace Ant
* one_more (single-mark contrast), every_square, exact_visits, fifteen
* northeast, northwest, southeast, southwest, example_12_17
* Control.optimal, Control.sparse, extra_4_9
* detours, detour_1 through detour_8, Joined.tailEq, table88, covered88
* exactly_missed, twelve, exactly_black

The large data literals are candidate certificates. Their generating programs
are not assumptions of the proof. The concrete tests use native_decide, which
adds the compiler to the trusted base. See the #print axioms output.
-/

/-  01. Walk  -/
/-!
Langton's ant on the infinite integer lattice. Time t is just before read t.
A chart gives a finite list of proposed visits at each lattice point.
All links are checked both ways. The reverse links rule out spurious visits.
-/
namespace Ant
abbrev Pt := Int × Int
inductive Dir where | n | e | s | w deriving DecidableEq, Repr, Inhabited
open Dir

def turn : Dir → Bool → Dir
 | n, false => e | n, true => w
 | e, false => s | e, true => n
 | s, false => w | s, true => e
 | w, false => n | w, true => s

def dx : Dir → Int | e => 1 | w => -1 | _ => 0
def dy : Dir → Int | n => 1 | s => -1 | _ => 0
def go (p : Pt) (d : Dir) : Pt := (p.1 + dx d,p.2 + dy d)
def back (p : Pt) (d : Dir) : Pt := (p.1 - dx d,p.2 - dy d)

structure Event (T : Type) where
 t : T
 d : Dir
 b : Bool
 deriving Inhabited, Repr
abbrev E := Event Int
def Event.out {T} (a : Event T) := turn a.d a.b
abbrev Chart := Pt → List E
abbrev Board := Pt → Bool

def ink (b : Bool) : Nat → Bool
 | 0 => b
 | k+1 => !(ink b k)

structure State where
 p : Pt
 d : Dir
 hits : Pt → Nat

def State.read (s : State) (B : Board) := ink (B s.p) (s.hits s.p)

def step (B : Board) (s : State) : State :=
 let d' := turn s.d (s.read B)
 ⟨go s.p d', d', fun q => s.hits q + (if s.p = q then 1 else 0)⟩

def run (B : Board) : Nat → State
 | 0 => ⟨(0,0),n,fun _ => 0⟩
 | t+1 => step B (run B t)

def prior (L : List E) (t : Int) : Nat := L.countP (fun a => decide (a.t < t))

def Chain : List E → Int → Bool → Prop
 | [],_,_ => True
 | a::L,k,b => k ≤ a.t ∧ a.b = b ∧ Chain L (a.t+1) (!b)

theorem Chain.low {L : List E} {k b} (h : Chain L k b) {a : E} (ha : a ∈ L) : k ≤ a.t := by
 induction L generalizing k b with
 | nil => simp at ha
 | cons u l ih =>
   simp only [Chain] at h
   rcases List.mem_cons.mp ha with rfl | h'
   · exact h.1
   · have := ih h.2.2 h'
     omega

theorem prior_zero {L k b} (h : Chain L k b) (t : Int) (ht : t ≤ k) :
    prior L t = 0 := by
 induction L generalizing k b with
 | nil => rfl
 | cons u l ih =>
   simp only [Chain] at h
   have e := ih h.2.2 (by omega)
   have g : ¬ u.t < t := by omega
   simp [prior, List.countP_cons, g] at e ⊢
   exact e

theorem Chain.atVisit {L : List E} {k b} (h : Chain L k b) {a : E} (ha : a ∈ L) :
    a.b = ink b (prior L a.t) ∧ prior L (a.t+1) = prior L a.t + 1 := by
 have inv (v : Bool) (i : Nat) : ink (!v) i = !(ink v i) := by
   induction i with
   | zero => rfl
   | succ _ ih => simp only [ink, ih]
 induction L generalizing k b with
 | nil => simp at ha
 | cons u l ih =>
   simp only [Chain] at h
   have aux (r : Int) : prior (u::l) r = prior l r + if u.t < r then 1 else 0 := by
     simp [prior, List.countP_cons]
   rcases List.mem_cons.mp ha with h' | h'
   · subst a
     rw [aux, aux,prior_zero h.2.2 _ (by omega),prior_zero h.2.2 _ (by omega)]
     simp [ink,h.2.1] <;> omega
   · obtain ⟨g,f⟩ := ih h.2.2 h'
     have w := Chain.low h.2.2 h'
     rw [aux,aux,if_pos (show u.t < a.t by omega),if_pos (show u.t < a.t+1 by omega)]
     rw [ink, f, g,inv]
     exact ⟨rfl,rfl⟩

theorem prior_skip (L : List E) (t : Int) (h : ∀ a ∈ L, a.t ≠ t) :
    prior L (t+1) = prior L t := by
 induction L with
 | nil => rfl
 | cons u l ih =>
   have a := h u (by simp)
   have hl := ih (fun e he => h e (List.mem_cons_of_mem _ he))
   have e : u.t < t+1 ↔ u.t < t := by omega
   simp only [prior,List.countP_cons,decide_eq_true_eq,e] at hl ⊢
   rw [hl]

structure Valid (B : Board) (F : Chart) : Prop where
 start : ∃ a ∈ F (0,0), a.t = 0
 chain : ∀ p, Chain (F p) 0 (B p)
 prev : ∀ p, ∀ a ∈ F p, (a.t = 0 ∧ p = (0,0) ∧ a.d = n) ∨
     (∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d)
 next : ∀ p, ∀ a ∈ F p, ∃ v ∈ F (go p a.out), v.t = a.t+1 ∧ v.d = a.out

variable {B : Board} {F : Chart}
structure Fits (B : Board) (F : Chart) (t : Nat) : Prop where
 existsHere : ∃ a ∈ F (run B t).p, a.t = t
 unique : ∀ z, ∀ a ∈ F z, a.t = t → z = (run B t).p ∧ a.d = (run B t).d
 hits : ∀ z, (run B t).hits z = prior (F z) t

theorem Fits.matching {t : Nat} (f : Fits B F t) (h : Valid B F)
    {p : Pt} {a : E} (ha : a ∈ F p) (ht : a.t = t) :
    p = (run B t).p ∧ a.d = (run B t).d ∧ a.b = (run B t).read B := by
 obtain ⟨eq,hd⟩ := f.unique p a ha ht
 refine ⟨eq,hd,?_⟩
 rw [((h.chain p).atVisit ha).1,ht,eq,State.read,f.hits]

theorem Valid.fits (h : Valid B F) (t : Nat) : Fits B F t := by
 induction t with
 | zero =>
   refine ⟨h.start, ?_, fun z => (prior_zero (h.chain z) 0 (by omega)).symm⟩
   intro z a ha ht
   rcases h.prev z a ha with ⟨_,eq,hd⟩|⟨v,hv,e,_⟩
   · exact ⟨eq,hd⟩
   · have := (h.chain _).low hv
     omega
 | succ t ih =>
   obtain ⟨a,ha,ht⟩ := ih.existsHere
   have matchA := ih.matching h ha ht
   refine ⟨?_,?_,?_⟩
   · obtain ⟨v,hv,eq,_⟩ := h.next _ a ha
     unfold Event.out at hv
     rw [matchA.2.1,matchA.2.2] at hv
     exact ⟨v,hv,by omega⟩
   · intro z e he et
     rcases h.prev z e he with ⟨hx,_⟩|⟨v,hv,vt,vd⟩
     · omega
     have g := ih.matching h hv (by omega)
     have hdir : e.d = (run B (t+1)).d := by
       rw [← vd,Event.out,g.2.1,g.2.2]
       rfl
     refine ⟨?_,hdir⟩
     change z = go (run B t).p (run B (t+1)).d
     rw [← hdir, ← g.1]
     simp [go,back]
   · intro z
     change (run B t).hits z + (if (run B t).p = z then 1 else 0) = _
     rw [ih.hits, Int.natCast_add,Int.natCast_one]
     split
     · next eq =>
         subst z
         have e := ((h.chain _).atVisit ha).2
         rw [ht] at e
         exact e.symm
     · next ne =>
         rw [Nat.add_zero]
         apply Eq.symm
         apply prior_skip
         intro v hv ev
         exact ne (ih.unique z v hv ev).1.symm

theorem Valid.eventually (h : Valid B F) (p : Pt) :
    ∃ t, ∀ s ≥ t, (run B s).hits p = (F p).length := by
 have bound (l : List E) : ∃ t : Nat, ∀ s ≥ t, prior l s = l.length := by
   induction l with
   | nil => exact ⟨0, fun _ _ => rfl⟩
   | cons a l ih =>
     obtain ⟨t,ht⟩ := ih
     refine ⟨t+a.t.toNat+1, ?_⟩
     intro s hs
     have d := ht s (by omega)
     have f : a.t < (s : Int) := by omega
     simp [prior,List.countP_cons,f] at d ⊢
     exact d
 obtain ⟨t,ht⟩ := bound (F p)
 exact ⟨t,fun s hs => (h.fits s).hits p |>.trans (ht s hs)⟩

theorem Valid.locate (h : Valid B F) {p} {a : E} (ha : a ∈ F p) :
    (run B a.t.toNat).p = p := by
 have g := (h.chain p).low ha
 exact ((h.fits _).unique p a ha (Int.toNat_of_nonneg g).symm).1.symm
end Ant

/-  02. Poly  -/
namespace Ant
structure L where
 c : Int
 i : Int := 0
 j : Int := 0
 deriving Repr, DecidableEq, Inhabited
structure Q where
 c : Int
 i : Int := 0
 j : Int := 0
 ii : Int := 0
 ij : Int := 0
 jj : Int := 0
 deriving Repr, DecidableEq, Inhabited

structure Args where
 u : Int
 v : Int
 hu : 0 ≤ u
 hv : 0 ≤ v

def L.atP (a : L) (r : Args) := a.c + a.i*r.u + a.j*r.v
def Q.atP (a : Q) (r : Args) :=
  a.c + a.i*r.u + a.j*r.v + a.ii*(r.u*r.u) + a.ij*(r.u*r.v) + a.jj*(r.v*r.v)
def L.const (a : Int) : L := ⟨a,0,0⟩
def L.shift (a : L) (k : Int) : L := ⟨a.c+k,a.i,a.j⟩
def L.plus (a b : L) : L := ⟨a.c+b.c,a.i+b.i,a.j+b.j⟩
def L.minus (a b : L) : L := ⟨a.c-b.c,a.i-b.i,a.j-b.j⟩
def L.times (k : Int) (a : L) : L := ⟨k*a.c,k*a.i,k*a.j⟩
def L.quad (a : L) : Q := ⟨a.c,a.i,a.j,0,0,0⟩
def L.prod (a b : L) : Q :=
 ⟨a.c*b.c,a.i*b.c+a.c*b.i,a.j*b.c+a.c*b.j,a.i*b.i,
   a.i*b.j+a.j*b.i,a.j*b.j⟩
def Q.shift (a : Q) (k : Int) := {a with c := a.c+k}
def Q.plus (a b : Q) : Q := ⟨a.c+b.c,a.i+b.i,a.j+b.j,a.ii+b.ii,a.ij+b.ij,a.jj+b.jj⟩
def Q.le (a b : Q) := decide (a.c ≤ b.c ∧ a.i ≤ b.i ∧ a.j ≤ b.j ∧
    a.ii ≤ b.ii ∧ a.ij ≤ b.ij ∧ a.jj ≤ b.jj)
def Q.const (k : Int) : Q := ⟨k,0,0,0,0,0⟩
variable (a b : L) (p q : Q) (r : Args) (k : Int)
@[simp] theorem L.const_ev : (L.const k).atP r = k := by simp [L.const,atP]
@[simp] theorem Q.const_ev : (Q.const k).atP r = k := by simp [Q.const,atP]
@[simp] theorem L.shift_ev : (a.shift k).atP r = a.atP r + k := by
 simp only [shift,atP]; omega
@[simp] theorem L.plus_ev : (a.plus b).atP r = a.atP r + b.atP r := by
 simp only [plus,atP,Int.add_mul]; omega
@[simp] theorem L.minus_ev : (a.minus b).atP r = a.atP r - b.atP r := by
 simp only [minus,atP,Int.sub_mul]; omega
@[simp] theorem L.times_ev : (L.times k a).atP r = k * a.atP r := by
 simp only [times,atP,Int.mul_add,Int.mul_assoc]
@[simp] theorem L.quad_ev : a.quad.atP r = a.atP r := by simp [quad,atP,Q.atP]
@[simp] theorem L.prod_ev : (a.prod b).atP r = a.atP r * b.atP r := by
 simp only [prod,atP,Q.atP,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
 omega
@[simp] theorem Q.shift_ev : (p.shift k).atP r = p.atP r + k := by
 simp only [shift,atP]; omega
@[simp] theorem Q.plus_ev : (p.plus q).atP r = p.atP r + q.atP r := by
 simp only [plus,atP,Int.add_mul]; omega

theorem Q.le_ev (h : p.le q = true) : p.atP r ≤ q.atP r := by
 simp only [le,decide_eq_true_eq] at h
 obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
 have i := Int.mul_le_mul_of_nonneg_right h2 r.hu
 have j := Int.mul_le_mul_of_nonneg_right h3 r.hv
 have ii := Int.mul_le_mul_of_nonneg_right h4 (Int.mul_nonneg r.hu r.hu)
 have ij := Int.mul_le_mul_of_nonneg_right h5 (Int.mul_nonneg r.hu r.hv)
 have jj := Int.mul_le_mul_of_nonneg_right h6 (Int.mul_nonneg r.hv r.hv)
 unfold atP
 omega

def L.constant (x : L) := decide (x.i = 0 ∧ x.j = 0)
def L.above (x : L) (n : Int) := decide (x.c ≥ n ∧ x.i ≥ 0 ∧ x.j ≥ 0)
def L.below (x : L) (n : Int) := decide (x.c ≤ n ∧ x.i ≤ 0 ∧ x.j ≤ 0)
theorem L.above_ev (h : a.above k) : k ≤ a.atP r := by
 simp only [above,decide_eq_true_eq] at h
 have hi := Int.mul_nonneg h.2.1 r.hu
 have hj := Int.mul_nonneg h.2.2 r.hv
 unfold atP; omega
theorem L.below_ev (h : a.below k) : a.atP r ≤ k := by
 simp only [below,decide_eq_true_eq] at h
 have hi := Int.mul_le_mul_of_nonneg_right h.2.1 r.hu
 have hj := Int.mul_le_mul_of_nonneg_right h.2.2 r.hv
 simp only [Int.zero_mul] at hi hj
 unfold atP; omega
theorem L.constant_ev (h : a.constant) : a.atP r = a.c := by
 simp only [constant,decide_eq_true_eq] at h
 simp [atP,h.1,h.2]

def L.by4 (x : L) : L := ⟨x.c/4,x.i/4,x.j/4⟩
def L.divOK (x : L) := decide (x.i%4 = 0 ∧ x.j%4 = 0)
theorem L.div_ev (h : a.divOK) :
    a.atP r / 4 = a.by4.atP r ∧ a.atP r % 4 = a.c % 4 := by
 simp only [divOK,decide_eq_true_eq] at h
 have hi : a.i = a.i/4 * 4 := by omega
 have hj : a.j = a.j/4 * 4 := by omega
 have hz : a.atP r = a.c + (a.i/4*r.u+a.j/4*r.v)*4 := by
    unfold atP
    conv => lhs; rw [hi,hj]
    rw [Int.mul_right_comm (a.i/4) 4 r.u, Int.mul_right_comm (a.j/4) 4 r.v, Int.add_mul,Int.add_assoc]
 rw [hz,Int.add_mul_ediv_right _ _ (by decide),Int.add_mul_emod_self]
 simp [by4,atP,Int.add_assoc]
end Ant

/-  03. Atlas  -/
namespace Ant
/-!
An atlas is arbitrary witness data. Parsing mistakes, collisions and even missing
entries cannot invalidate the soundness proof. None of the proofs assume a
particular generator. Four capped keys select a row of 16 residue lists.
-/
structure Stamp where
 k : Int
 x : Int
 y : Int
 xx : Int
 yy : Int
 d : Dir
 b : Bool
 deriving Inhabited

abbrev Key := Int × Int × Int × Int
abbrev Atlas := Std.HashMap Key (Array (List Stamp))

def parseVisits : List Int → List Stamp
 | a::b::c::d::e::f::rest =>
   let dir := match f % 4 with | 0 => Dir.n | 1 => Dir.e | 2 => Dir.s | _ => Dir.w
   ⟨a,b,c,d,e,dir,decide (f ≥ 4)⟩ :: parseVisits rest
 | _ => []

def nums (s : String) := (s.splitOn ",").map (fun u => u.toInt?.getD 0)
def parseAtlas (s : String) : Atlas := (s.splitOn ";").foldl (fun acc line =>
  match line.splitOn ":" with
  | [] => acc
  | k::vs =>
    match nums k with
    | [a,b,c,d] => acc.insert (a,b,c,d) (vs.map (fun e => parseVisits (nums e))).toArray
    | _ => acc) {}

def cap (x : Int) : Int := min 5 (max (-5) x)
def key (x y : Int) : Key := (cap x,cap y,cap (x+y),cap (x-y))
def row (A : Atlas) (x y i j : Int) :=
  ((A.getD (key x y) #[])[(i*4+j).toNat]?).getD []

def Stamp.val (x y : Int) (s : Stamp) : E :=
 ⟨s.k+s.x*x+s.y*y+s.xx*x*x+s.yy*y*y,s.d,s.b⟩
def Stamp.form (x y : L) (s : Stamp) : Event Q :=
 let lin := ((L.times s.x x).plus (L.times s.y y)).shift s.k
 let t := (lin.quad.plus ((L.times s.xx x).prod x)).plus ((L.times s.yy y).prod y)
 ⟨t,s.d,s.b⟩
def project (r : Args) (s : Event Q) : E := ⟨s.t.atP r,s.d,s.b⟩
@[simp] theorem Stamp.form_ev (x y : L) (s : Stamp) (r : Args) :
   project r (s.form x y) = s.val (x.atP r) (y.atP r) := by
  simp [project, form, val]
  <;> omega

def chart (A : Atlas) (p : Pt) : List E :=
 (row A (p.1/4) (p.2/4) (p.1%4) (p.2%4)).map (Stamp.val (p.1/4) (p.2/4))

def forms (A : Atlas) (x y : L) : List (Event Q) :=
 (row A x.by4.c y.by4.c (x.c%4) (y.c%4)).map (Stamp.form x.by4 y.by4)

def frozen (x : L) := x.constant || x.above 5 || x.below (-5)
def stable (x y : L) := x.divOK && y.divOK && frozen x.by4 && frozen y.by4 &&
 frozen (x.by4.plus y.by4) && frozen (x.by4.minus y.by4)

theorem frozen_ok {x : L} (h : frozen x) (r : Args) :
    cap (x.atP r) = cap x.c := by
 simp only [frozen,Bool.or_eq_true] at h
 rcases h with (h|h)|h
 · rw [x.constant_ev r h]
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   unfold cap; omega
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   unfold cap; omega

theorem forms_ok (A : Atlas) {x y : L} (h : stable x y) (r : Args) :
    chart A (x.atP r,y.atP r) = (forms A x y).map (project r) := by
 simp only [stable,Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨⟨hx,hy⟩,fx⟩,fy⟩,fp⟩,fm⟩ := h
 obtain ⟨dx',mx⟩ := x.div_ev r hx
 obtain ⟨dy',my⟩ := y.div_ev r hy
 have hp := frozen_ok fp r
 have hm := frozen_ok fm r
 rw [L.plus_ev] at hp
 rw [L.minus_ev] at hm
 change cap _ = cap (x.by4.c+y.by4.c) at hp
 change cap _ = cap (x.by4.c-y.by4.c) at hm
 simp only [chart,forms,List.map_map,Function.comp_def,Stamp.form_ev,dx',dy',mx,my,
   row,key,frozen_ok fx r,frozen_ok fy r,hp,hm]

def marks : List Pt := [(1,3),(1,1),(2,0),(3,-1),(4,-1),(2,-2),(4,-2),(5,-2),
    (-1,-3),(2,-3),(3,-3),(1,-4),(2,-4),(1,-6),(0,-8)]
def seed (p : Pt) := decide (p ∈ marks)

def avoid (x : L) := x.below (-9) || x.above 9
def fixedSite (x y : L) := (x.constant && y.constant) || avoid x || avoid y
def orig (x y : L) := x.constant && y.constant && decide (x.c = 0 ∧ y.c = 0)
theorem orig_ok {x y : L} (r : Args) (h : orig x y) :
    (x.atP r,y.atP r) = ((0,0) : Pt) := by
 simp only [orig,Bool.and_eq_true,decide_eq_true_eq] at h
 rw [x.constant_ev r h.1.1,y.constant_ev r h.1.2,h.2.1,h.2.2]

theorem outside {x : L} (h : avoid x) (r : Args) :
    (x.atP r < -8 ∨ x.atP r > 8) ∧ (x.c < -8 ∨ x.c > 8) := by
 simp only [avoid,Bool.or_eq_true] at h
 rcases h with h|h
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   omega
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   omega

theorem clear {x y : Int} (h : x < -8 ∨ x > 8 ∨ y < -8 ∨ y > 8) :
    seed (x,y) = false ∧ (x,y) ≠ ((0,0) : Pt) := by
 have hb : ∀ p ∈ marks, -8 ≤ p.1 ∧ p.1 ≤ 8 ∧ -8 ≤ p.2 ∧ p.2 ≤ 8 := by
    simp [marks]
    <;> omega
 have hx : (x,y) ∉ marks := fun he => by
   have := hb (x,y) he
   simp only at this
   omega
 simp [seed,hx]
 <;> omega

theorem fixed_ok {x y : L} (r : Args) (h : fixedSite x y) :
    seed (x.atP r,y.atP r) = seed (x.c,y.c) ∧
    ((x.atP r,y.atP r) = ((0,0) : Pt) ↔ x.c = 0 ∧ y.c = 0) := by
 simp only [fixedSite,Bool.and_eq_true,Bool.or_eq_true] at h
 rcases h with (⟨f,g⟩ | h) | h
 · rw [x.constant_ev r f,y.constant_ev r g]; simp
 · have := outside h r
   obtain ⟨a,b⟩ := clear (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
 · have := outside h r
   obtain ⟨a,b⟩ := clear (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
end Ant

/-  04. Regions  -/
namespace Ant
/-!
Partition the two coarse coordinates by sign and which is larger in
magnitude. The lesser magnitude and the gap are each either a singleton
below 8, or 8 plus an arbitrary natural number. Residues are modulo 4.
-/
def axis (a : Nat) (u : Bool) : L :=
 if a < 8 then .const a else if u then ⟨8,1,0⟩ else ⟨8,0,1⟩
def grid (a b : Nat) (sx sy swap : Bool) (i j : Nat) : L × L :=
 let lo := axis a true
 let hi := lo.plus (axis b false)
 let x := if swap then hi else lo
 let y := if swap then lo else hi
 ((L.times (if sx then -4 else 4) x).shift i,
  (L.times (if sy then -4 else 4) y).shift j)
def checks (f : L → L → Bool) :=
 (List.range 9).all fun a => (List.range 9).all fun b =>
 [true,false].all fun sx => [true,false].all fun sy => [true,false].all fun swap =>
 (List.range 4).all fun i => (List.range 4).all fun j =>
 let g := grid a b sx sy swap i j
 f g.1 g.2

theorem exhaustive {f : L → L → Bool} (h : checks f) (p : Pt) :
    ∃ (x y : L) (r : Args), f x y ∧ (x.atP r,y.atP r) = p := by
 rcases p with ⟨X,Y⟩
 let u := X / 4
 let v := Y / 4
 let U := if u < 0 then -u else u
 let V := if v < 0 then -v else v
 have hu : 0 ≤ U := by unfold U; split <;> omega
 have hv : 0 ≤ V := by unfold V; split <;> omega
 let m := min U V
 let d := max U V - m
 have hm : 0 ≤ m := by unfold m; omega
 have hd : 0 ≤ d := by unfold d m; omega
 let r : Args := ⟨max 0 (m-8), max 0 (d-8), by omega, by omega⟩
 let a := min 8 m.toNat
 let b := min 8 d.toNat
 have hA : (axis a true).atP r = m := by
   simp [axis,L.atP,L.const,a,r]
   split <;> simp <;> omega
 have hB : (axis b false).atP r = d := by
   simp [axis,L.atP,L.const,b,r]
   split <;> simp <;> omega
 let sx := decide (u < 0)
 let sy := decide (v < 0)
 let swap := decide (V < U)
 let i := (X%4).toNat
 let j := (Y%4).toNat
 let g := grid a b sx sy swap i j
 have both (t : Bool) : t ∈ [true,false] := by cases t <;> simp
 have g0 : f g.1 g.2 := by
   unfold checks at h
   have h1 := List.all_eq_true.mp h a (List.mem_range.mpr (by unfold a; omega))
   have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by unfold b; omega))
   have h3 := List.all_eq_true.mp h2 sx (both _)
   have h4 := List.all_eq_true.mp h3 sy (both _)
   have h5 := List.all_eq_true.mp h4 swap (both _)
   have h6 := List.all_eq_true.mp h5 i (List.mem_range.mpr (by unfold i; omega))
   exact List.all_eq_true.mp h6 j (List.mem_range.mpr (by unfold j; omega))
 refine ⟨g.1,g.2,r,g0,?_⟩
 have hX : (if swap then (axis a true).plus (axis b false) else axis a true).atP r = U := by
    simp only [swap,decide_eq_true_eq]
    split <;> simp [hA,hB,d,m] <;> omega
 have hY : (if swap then axis a true else (axis a true).plus (axis b false)).atP r = V := by
    simp only [swap,decide_eq_true_eq]
    split <;> simp [hA,hB,d,m] <;> omega
 simp only [g,grid,L.shift_ev,L.times_ev,hX,hY,Prod.mk.injEq]
 constructor
 · simp only [sx,U,u,i,decide_eq_true_eq]
   split <;> omega
 · simp only [sy,V,v,j,decide_eq_true_eq]
   split <;> omega
end Ant

/-  05. Tables  -/
namespace Ant

def atlas : Atlas := parseAtlas (String.intercalate ";" [
   "-5,-5,-5,0:-276,-536,0,256,0,2,-272,-536,0,256,0,6,-212,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-280,0,256,0,3,-277,-536,0,256,0,7,-273,-536,0,256,0,1,-213,-536,0,256,0,7:-416,-280,0,256,0,0,-288,-536,0,256,0,6,-284,-536,0,256,0,2,-280,-536,0,256,0,6:-289,-536,0,256,0,1,-285,-536,0,256,0,7,-281,-536,0,256,0,1,71,-760,-32,256,0,5:-271,-536,0,256,0,1:-418,-280,0,256,0,2,-414,-280,0,256,0,6,-278,-536,0,256,0,2,-230,-536,0,256,0,6,-214,-536,0,256,0,2:-427,-280,0,256,0,3,-419,-280,0,256,0,7,-415,-280,0,256,0,1,-287,-536,0,256,0,5,-279,-536,0,256,0,1,-231,-536,0,256,0,7,-219,-536,0,256,0,3,-215,-536,0,256,0,7:-426,-280,0,256,0,0,-286,-536,0,256,0,4,-218,-536,0,256,0,0:-460,-24,0,256,0,0,-412,-280,0,256,0,6,-264,-536,0,256,0,0,-260,-536,0,256,0,6,-136,-536,0,256,0,0,-132,-536,0,256,0,6:-413,-280,0,256,0,1,-261,-536,0,256,0,7,-233,-536,0,256,0,3,-229,-536,0,256,0,5,-221,-536,0,256,0,3,-133,-536,0,256,0,7:-428,-280,0,256,0,2,-424,-280,0,256,0,6,-420,-280,0,256,0,2,-232,-536,0,256,0,4,-228,-536,0,256,0,0,-220,-536,0,256,0,4,-216,-536,0,256,0,2:-489,-24,0,256,0,3,-429,-248,-32,256,0,7,-425,-280,0,256,0,1,-421,-280,0,256,0,7,-217,-536,0,256,0,1:-471,-24,0,256,0,3,-463,-24,0,256,0,7,-459,-24,0,256,0,1,-451,-24,0,256,0,7,-411,-280,0,256,0,1,-263,-536,0,256,0,5,-259,-536,0,256,0,1,-135,-536,0,256,0,5,-131,-536,0,256,0,1:-470,-24,0,256,0,0,-262,-536,0,256,0,4,-234,-536,0,256,0,2,-226,-536,0,256,0,6,-222,-536,0,256,0,2,-134,-536,0,256,0,4:-479,-24,0,256,0,3,-423,-280,0,256,0,5,-239,-536,0,256,0,3,-235,-536,0,256,0,7,-227,-536,0,256,0,1,-223,-536,0,256,0,7:-490,-24,0,256,0,2,-486,-24,0,256,0,6,-478,-24,0,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-280,0,256,0,4,-238,-536,0,256,0,0",
   "-5,-5,-5,-1:-304,-536,0,256,0,2,-300,-536,0,256,0,6,-296,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-301,-536,0,256,0,1,-297,-536,0,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-299,-536,0,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-298,-536,0,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-488,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-573,-24,0,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-555,-24,0,256,0,3,-491,-24,0,256,0,7,-487,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-554,-24,0,256,0,0,-410,-248,-32,256,0,4:-563,-24,0,256,0,3,-423,-248,-32,256,0,5:-574,-24,0,256,0,2,-570,-24,0,256,0,6,-562,-24,0,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-5,-5,-2:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-572,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-583,-24,0,256,0,3,-575,-24,0,256,0,7,-571,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-582,-24,0,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-5,-5,-3:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-5,-5,-4:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-5,-5,-5:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-4,-5,-5:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-3,-5,-5:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-2,-5,-5:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-209,-504,0,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-224,-504,0,256,0,6,-220,-504,0,256,0,2,-216,-504,0,256,0,6:-225,-504,0,256,0,1,-221,-504,0,256,0,7,-217,-504,0,256,0,1,135,-760,0,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-214,-504,0,256,0,6,-210,-504,0,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-223,-504,0,256,0,5,-215,-504,0,256,0,1,-211,-504,0,256,0,7:-426,-248,-32,256,0,0,-222,-504,0,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-213,-504,0,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-212,-504,0,256,0,4:-477,8,0,256,0,3,-365,-248,0,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-467,8,0,256,0,3,-423,-248,-32,256,0,5:-478,8,0,256,0,2,-474,8,0,256,0,6,-466,8,0,256,0,0,-370,-248,0,256,0,6,-366,-248,0,256,0,2,-422,-248,-32,256,0,4",
   "-5,-1,-5,-5:-248,-504,0,256,0,2,-240,-504,0,256,0,6,-232,-504,0,256,0,2,136,-760,0,256,0,4:-249,-504,0,256,0,1,-245,-504,0,256,0,5,-241,-504,0,256,0,1,-233,-504,0,256,0,7:-288,-504,0,256,0,2,-284,-504,0,256,0,6,-256,-504,0,256,0,2,-244,-504,0,256,0,4,484,-1016,0,256,0,2:-397,-248,0,256,0,3,-289,-504,0,256,0,7,-285,-504,0,256,0,1,-257,-504,0,256,0,7,483,-1016,0,256,0,1:-375,-248,0,256,0,3,-239,-504,0,256,0,5,-235,-504,0,256,0,3:-374,-248,0,256,0,0,-282,-504,0,256,0,6,-238,-504,0,256,0,0,-234,-504,0,256,0,4:-283,-504,0,256,0,1:-398,-248,0,256,0,2,-394,-248,0,256,0,6,-290,-504,0,256,0,2,-270,-504,0,256,0,6,-258,-504,0,256,0,2:-476,8,0,256,0,0,-388,-248,0,256,0,6,-376,-248,0,256,0,2,-372,-248,0,256,0,6,-236,-504,0,256,0,2:-501,8,0,256,0,3,-389,-248,0,256,0,7,-385,-248,0,256,0,3,-377,-248,0,256,0,7,-373,-248,0,256,0,1,-281,-504,0,256,0,5,-237,-504,0,256,0,1:-500,8,0,256,0,0,-392,-248,0,256,0,6,-384,-248,0,256,0,0,-380,-248,0,256,0,6,-280,-504,0,256,0,0:-393,-248,0,256,0,1,-381,-248,0,256,0,7,-273,-504,0,256,0,3,-269,-504,0,256,0,5,-265,-504,0,256,0,3:-495,8,0,256,0,3,-479,8,0,256,0,7,-475,8,0,256,0,1,-387,-248,0,256,0,5,-371,-248,0,256,0,1,-367,-248,0,256,0,7:-502,8,0,256,0,2,-498,8,0,256,0,6,-494,8,0,256,0,0,-490,8,0,256,0,6,-390,-248,0,256,0,2,-386,-248,0,256,0,4,-378,-248,0,256,0,2:-535,8,0,256,0,3,-503,8,0,256,0,7,-499,8,0,256,0,1,-491,8,0,256,0,7,-391,-248,0,256,0,1,-383,-248,0,256,0,5,-379,-248,0,256,0,1,-279,-504,0,256,0,5,-275,-504,0,256,0,3:-534,8,0,256,0,0,-382,-248,0,256,0,4,-278,-504,0,256,0,0,-274,-504,0,256,0,4,-266,-504,0,256,0,2",
   "-5,0,-5,-5:-396,-248,0,256,0,0,-300,-504,0,256,0,6,-296,-504,0,256,0,2,-292,-504,0,256,0,6:-301,-504,0,256,0,1,-297,-504,0,256,0,7,-293,-504,0,256,0,1,91,-760,-32,256,0,5:-316,-504,0,256,0,2,-312,-504,0,256,0,6,-308,-504,0,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,0,256,0,1,-309,-504,0,256,0,7:-407,-248,0,256,0,3,-399,-248,0,256,0,7,-395,-248,0,256,0,1,-299,-504,0,256,0,5,-291,-504,0,256,0,1,-271,-504,0,256,0,7,-263,-504,0,256,0,3,-259,-504,0,256,0,7:-406,-248,0,256,0,0,-298,-504,0,256,0,4,-262,-504,0,256,0,0:-419,-248,-32,256,0,3,-311,-504,0,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,0,256,0,4:-408,-248,0,256,0,2,-404,-248,0,256,0,6,-400,-248,0,256,0,2,-272,-504,0,256,0,4,-268,-504,0,256,0,0,-264,-504,0,256,0,4,-260,-504,0,256,0,2:-553,8,0,256,0,3,-409,-248,-32,256,0,7,-405,-248,0,256,0,1,-401,-248,0,256,0,7,-261,-504,0,256,0,1:-552,8,0,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,0,256,0,3,-403,-248,0,256,0,5,-267,-504,0,256,0,1:-554,8,0,256,0,2,-550,8,0,256,0,6,-542,8,0,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,0,256,0,4:-563,8,0,256,0,3,-555,8,0,256,0,7,-551,8,0,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,0,256,0,0,-422,-248,-32,256,0,4",
   "-5,1,-5,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,2,-5,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,3,-5,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,4,-5,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,5,-5,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,5,-4,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,5,-3,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,5,-2,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-369,-216,0,256,0,3,-253,-472,0,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-491,40,0,256,0,3,-311,-504,-32,256,0,5:-490,40,0,256,0,0,-382,-216,0,256,0,6,-370,-216,0,256,0,2,-366,-216,0,256,0,6,-254,-472,0,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-473,-216,0,256,0,3,-345,-216,0,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-492,40,0,256,0,2,-488,40,0,256,0,6,-472,-216,0,256,0,0:-501,40,0,256,0,3,-493,40,0,256,0,7,-489,40,0,256,0,1,-381,-216,0,256,0,5,-373,-216,0,256,0,3,-365,-216,0,256,0,5:-347,296,0,256,0,3,-403,-248,-32,256,0,5:-346,296,0,256,0,0,-486,40,0,256,0,6,-474,-216,0,256,0,2,-470,-216,0,256,0,6,-346,-216,0,256,0,2,-402,-248,-32,256,0,4:-487,40,0,256,0,1,-475,-216,0,256,0,7,-471,-216,0,256,0,1,-347,-216,0,256,0,7:-502,40,0,256,0,2,-498,40,0,256,0,6,-494,40,0,256,0,2,-378,-216,0,256,0,6,-374,-216,0,256,0,2,-362,-216,0,256,0,6",
   "-5,5,-1,-5:-388,-216,0,256,0,2,-384,-216,0,256,0,6,-368,-216,0,256,0,0:-397,-216,0,256,0,3,-389,-216,0,256,0,7,-385,-216,0,256,0,1,-269,-472,0,256,0,5,-5,-728,0,256,0,3,3,-728,0,256,0,5:-396,-216,0,256,0,0,-296,-472,0,256,0,6,-268,-472,0,256,0,0,-4,-728,0,256,0,4,4,-728,0,256,0,0,112,-728,0,256,0,6,124,-728,0,256,0,2:-301,-472,0,256,0,3,-297,-472,0,256,0,7,-293,-472,0,256,0,3,-281,-472,0,256,0,5,-17,-728,0,256,0,3,95,-728,0,256,0,5,111,-728,0,256,0,1,123,-728,0,256,0,7:-383,-216,0,256,0,1,-371,-216,0,256,0,7,-367,-216,0,256,0,1,-255,-472,0,256,0,7:-398,-216,0,256,0,2,-394,-216,0,256,0,6,-390,-216,0,256,0,2,-266,-472,0,256,0,6,-6,-728,0,256,0,2,6,-728,0,256,0,6:-403,-216,0,256,0,3,-399,-216,0,256,0,7,-395,-216,0,256,0,1,-391,-216,0,256,0,7,-303,-472,0,256,0,3,-295,-472,0,256,0,5,-267,-472,0,256,0,1,-7,-728,0,256,0,7,5,-728,0,256,0,1,113,-728,0,256,0,5,121,-728,0,256,0,3:-402,-216,0,256,0,0,-302,-472,0,256,0,4,-298,-472,0,256,0,2,-294,-472,0,256,0,4,-18,-728,0,256,0,2,-14,-728,0,256,0,6,114,-728,0,256,0,0,122,-728,0,256,0,4:-500,40,0,256,0,0,-408,-216,0,256,0,6,-380,-216,0,256,0,0,-372,-216,0,256,0,4,-364,-216,0,256,0,0,-264,-472,0,256,0,6,-256,-472,0,256,0,2,8,-728,0,256,0,6:-413,-216,0,256,0,3,-409,-216,0,256,0,7,-405,-216,0,256,0,3,-393,-216,0,256,0,5,-265,-472,0,256,0,1,-257,-472,0,256,0,7,7,-728,0,256,0,1:-412,-216,0,256,0,0,-404,-216,0,256,0,4,-400,-216,0,256,0,2,-392,-216,0,256,0,4,-304,-472,0,256,0,2,-12,-728,0,256,0,6,-8,-728,0,256,0,2,116,-728,0,256,0,6,120,-728,0,256,0,2:-401,-216,0,256,0,1,-305,-472,0,256,0,7,-13,-728,0,256,0,1,-9,-728,0,256,0,7,115,-728,0,256,0,1,119,-728,0,256,0,7:-507,40,0,256,0,3,-503,40,0,256,0,7,-499,40,0,256,0,1,-495,40,0,256,0,7,-415,-216,0,256,0,3,-407,-216,0,256,0,5,-379,-216,0,256,0,1,-375,-216,0,256,0,7,-363,-216,0,256,0,1,-263,-472,0,256,0,5,-259,-472,0,256,0,3,9,-728,0,256,0,5:-506,40,0,256,0,0,-414,-216,0,256,0,4,-410,-216,0,256,0,2,-406,-216,0,256,0,4,-262,-472,0,256,0,0,-258,-472,0,256,0,4,10,-728,0,256,0,0,26,-728,0,256,0,6:-411,-216,0,256,0,1,-11,-728,0,256,0,5,17,-728,0,256,0,3,25,-728,0,256,0,7,29,-728,0,256,0,3,117,-728,0,256,0,5:-306,-472,0,256,0,2,-10,-728,0,256,0,4,18,-728,0,256,0,0,22,-728,0,256,0,6,30,-728,0,256,0,0,118,-728,0,256,0,4",
   "-5,5,0,-5:-300,-472,0,256,0,0,-292,-472,0,256,0,4,-288,-472,0,256,0,2,-280,-472,0,256,0,4,-16,-728,0,256,0,0,48,-728,0,256,0,6,56,-728,0,256,0,2,96,-728,0,256,0,4,468,-984,0,256,0,2:-289,-472,0,256,0,1,47,-728,0,256,0,7,51,-728,0,256,0,3,55,-728,0,256,0,7,467,-984,0,256,0,1,995,-1240,0,256,0,5,999,-1240,0,256,0,3,1011,-1240,0,256,0,5:52,-728,0,256,0,0,412,-984,0,256,0,6,996,-1240,0,256,0,0,1000,-1240,0,256,0,4,1008,-1240,0,256,0,2,1012,-1240,0,256,0,4:407,-984,0,256,0,3,411,-984,0,256,0,7,415,-984,0,256,0,3,1003,-1240,0,256,0,5,1007,-1240,0,256,0,1,1015,-1240,0,256,0,5,1019,-1240,0,256,0,3:-299,-472,0,256,0,1,-19,-728,0,256,0,7,-15,-728,0,256,0,1,49,-728,0,256,0,5:46,-728,0,256,0,2,50,-728,0,256,0,4,54,-728,0,256,0,2,402,-32,952,0,256,6,998,-1240,0,256,0,2:41,-728,0,256,0,3,45,-728,0,256,0,7,53,-728,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-984,0,256,0,5,997,-1240,0,256,0,1:42,-728,0,256,0,0,406,-32,952,0,256,4,410,-984,0,256,0,2,414,-984,0,256,0,4,1018,-1240,0,256,0,2:-20,-728,0,256,0,2:-25,-728,0,256,0,3,-21,-728,0,256,0,7,39,-728,0,256,0,3,403,-32,952,0,256,5:-24,-728,0,256,0,0,40,-728,0,256,0,4,44,-728,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:43,-728,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-472,0,256,0,3,-307,-472,0,256,0,7,-27,-728,0,256,0,3,21,-728,0,256,0,7,37,-728,0,256,0,3:-310,-472,0,256,0,0,-26,-728,0,256,0,4,-22,-728,0,256,0,2,38,-728,0,256,0,4:-23,-728,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-5,-5,1:-192,-536,0,256,0,2,-188,-536,0,256,0,6,-184,-536,0,256,0,2,-172,-536,0,256,0,4,164,-792,0,256,0,0,172,-792,0,256,0,6,548,-1048,0,256,0,0:-397,-280,0,256,0,3,-193,-536,0,256,0,7,-189,-536,0,256,0,1,-185,-536,0,256,0,7,167,-792,0,256,0,3,171,-792,0,256,0,7,551,-1048,0,256,0,3,567,-1048,0,256,0,5:-396,-280,0,256,0,0,-204,-536,0,256,0,6,-200,-536,0,256,0,2,-196,-536,0,256,0,6,168,-792,0,256,0,0,552,-1048,0,256,0,4,556,-1048,0,256,0,2,568,-1048,0,256,0,4:-205,-536,0,256,0,1,-201,-536,0,256,0,7,-197,-536,0,256,0,1,71,-760,-32,256,0,5,555,-1048,0,256,0,1:-391,-280,0,256,0,3,-187,-536,0,256,0,5,-159,-536,0,256,0,3,-151,-536,0,256,0,7,-143,-536,0,256,0,3,165,-792,0,256,0,5,173,-792,0,256,0,1,549,-1048,0,256,0,5:-398,-280,0,256,0,2,-394,-280,0,256,0,6,-390,-280,0,256,0,0,-386,-280,0,256,0,6,-194,-536,0,256,0,2,-186,-536,0,256,0,4,-158,-536,0,256,0,0,-154,-536,0,256,0,6,-142,-536,0,256,0,0,166,-792,0,256,0,4,170,-792,0,256,0,2,550,-1048,0,256,0,4:-407,-280,0,256,0,3,-399,-280,0,256,0,7,-395,-280,0,256,0,1,-387,-280,0,256,0,7,-267,-536,0,256,0,3,-203,-536,0,256,0,5,-195,-536,0,256,0,1,-155,-536,0,256,0,7,169,-792,0,256,0,1:-406,-280,0,256,0,0,-270,-536,0,256,0,6,-266,-536,0,256,0,0,-202,-536,0,256,0,4:-392,-280,0,256,0,2,-384,-280,0,256,0,6,-380,-280,0,256,0,0,-160,-536,0,256,0,4,-152,-536,0,256,0,2,-144,-536,0,256,0,4:-393,-280,0,256,0,1,-389,-280,0,256,0,5,-385,-280,0,256,0,1,-157,-536,0,256,0,5,-153,-536,0,256,0,1,-141,-536,0,256,0,5:-408,-280,0,256,0,2,-404,-280,0,256,0,6,-400,-280,0,256,0,2,-388,-280,0,256,0,4,-268,-536,0,256,0,2,-156,-536,0,256,0,4,-140,-536,0,256,0,0,-128,-536,0,256,0,6:-461,-24,0,256,0,3,-409,-280,0,256,0,7,-405,-280,0,256,0,1,-401,-280,0,256,0,7,-269,-536,0,256,0,1,-265,-536,0,256,0,5,-137,-536,0,256,0,3,-129,-536,0,256,0,7:-383,-280,0,256,0,1,-379,-280,0,256,0,5,-251,-536,0,256,0,3:-378,-280,0,256,0,0,-254,-536,0,256,0,6,-250,-536,0,256,0,0,-126,-536,0,256,0,6:-455,-24,0,256,0,3,-403,-280,0,256,0,5,-375,-280,0,256,0,3,-255,-536,0,256,0,7,-247,-536,0,256,0,3,-139,-536,0,256,0,5,-127,-536,0,256,0,1:-462,-24,0,256,0,2,-458,-24,0,256,0,6,-454,-24,0,256,0,0,-450,-24,0,256,0,6,-410,-280,0,256,0,2,-402,-280,0,256,0,4,-374,-280,0,256,0,0,-258,-536,0,256,0,6,-246,-536,0,256,0,0,-138,-536,0,256,0,4,-130,-536,0,256,0,2",
   "-5,5,1,-5:408,-984,0,256,0,0,416,-984,0,256,0,4,420,-984,0,256,0,2,948,-1240,0,256,0,6,956,-1240,0,256,0,2,1004,-1240,0,256,0,4,1016,-1240,0,256,0,0,1020,-1240,0,256,0,4:419,-984,0,256,0,1,947,-1240,0,256,0,7,951,-1240,0,256,0,3,955,-1240,0,256,0,7:952,-1240,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:409,-984,0,256,0,1,949,-1240,0,256,0,5,1017,-1240,0,256,0,1:946,-1240,0,256,0,2,950,-1240,0,256,0,4,954,-1240,0,256,0,2,402,-32,952,0,256,6:941,-1240,0,256,0,3,945,-1240,0,256,0,7,953,-1240,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:942,-1240,0,256,0,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,936,-1240,0,256,0,6:931,-1240,0,256,0,3,935,-1240,0,256,0,7,939,-1240,0,256,0,3,403,-32,952,0,256,5:932,-1240,0,256,0,0,940,-1240,0,256,0,4,944,-1240,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:943,-1240,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,937,-1240,0,256,0,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,934,-1240,0,256,0,2,938,-1240,0,256,0,4:933,-1240,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-5,-5,2:540,-1048,0,256,0,2,668,-1048,0,256,0,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-165,-536,0,256,0,3,159,-792,0,256,0,5,539,-1048,0,256,0,1,543,-1048,0,256,0,5,667,-1048,0,256,0,1,-461,32,-56,0,256,7:-176,-536,0,256,0,2,-168,-536,0,256,0,6,-164,-536,0,256,0,0,160,-792,0,256,0,4,536,-1048,0,256,0,2,544,-1048,0,256,0,4:-177,-536,0,256,0,1,-173,-536,0,256,0,5,-169,-536,0,256,0,1,163,-792,0,256,0,5,535,-1048,0,256,0,1,547,-1048,0,256,0,5:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-166,-536,0,256,0,2,-462,32,-56,0,256,4:-167,-536,0,256,0,1,-163,-536,0,256,0,5,-147,-536,0,256,0,3:-162,-536,0,256,0,0,-150,-536,0,256,0,6,-146,-536,0,256,0,0,174,-792,0,256,0,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-148,-536,0,256,0,2,176,-792,0,256,0,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-381,-280,0,256,0,3,-161,-536,0,256,0,5,-149,-536,0,256,0,1,-145,-536,0,256,0,5,175,-792,0,256,0,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-382,-280,0,256,0,2,-442,32,200,0,256,4",
   "-5,5,2,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-5,-5,3:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-5,5,3,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-5,-5,4:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-5,5,4,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-5,-5,5:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-5,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-5,-4,-5,-4:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,4,-4,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,-4,-5,-3:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-3,-5,-4:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,3,-4,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,4,-3,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,-4,-5,-2:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-572,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-583,-24,0,256,0,3,-575,-24,0,256,0,7,-571,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-582,-24,0,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-3,-5,-3:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-2,-5,-4:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-209,-504,0,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-224,-504,0,256,0,6,-220,-504,0,256,0,2,-216,-504,0,256,0,6:-225,-504,0,256,0,1,-221,-504,0,256,0,7,-217,-504,0,256,0,1,135,-760,0,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-214,-504,0,256,0,6,-210,-504,0,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-223,-504,0,256,0,5,-215,-504,0,256,0,1,-211,-504,0,256,0,7:-426,-248,-32,256,0,0,-222,-504,0,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-213,-504,0,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-212,-504,0,256,0,4:-477,8,0,256,0,3,-365,-248,0,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-467,8,0,256,0,3,-423,-248,-32,256,0,5:-478,8,0,256,0,2,-474,8,0,256,0,6,-466,8,0,256,0,0,-370,-248,0,256,0,6,-366,-248,0,256,0,2,-422,-248,-32,256,0,4",
   "-5,2,-4,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,3,-3,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,4,-2,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-369,-216,0,256,0,3,-253,-472,0,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-491,40,0,256,0,3,-311,-504,-32,256,0,5:-490,40,0,256,0,0,-382,-216,0,256,0,6,-370,-216,0,256,0,2,-366,-216,0,256,0,6,-254,-472,0,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-473,-216,0,256,0,3,-345,-216,0,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-492,40,0,256,0,2,-488,40,0,256,0,6,-472,-216,0,256,0,0:-501,40,0,256,0,3,-493,40,0,256,0,7,-489,40,0,256,0,1,-381,-216,0,256,0,5,-373,-216,0,256,0,3,-365,-216,0,256,0,5:-347,296,0,256,0,3,-403,-248,-32,256,0,5:-346,296,0,256,0,0,-486,40,0,256,0,6,-474,-216,0,256,0,2,-470,-216,0,256,0,6,-346,-216,0,256,0,2,-402,-248,-32,256,0,4:-487,40,0,256,0,1,-475,-216,0,256,0,7,-471,-216,0,256,0,1,-347,-216,0,256,0,7:-502,40,0,256,0,2,-498,40,0,256,0,6,-494,40,0,256,0,2,-378,-216,0,256,0,6,-374,-216,0,256,0,2,-362,-216,0,256,0,6",
   "-5,-4,-5,-1:-304,-536,0,256,0,2,-300,-536,0,256,0,6,-296,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-301,-536,0,256,0,1,-297,-536,0,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-299,-536,0,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-298,-536,0,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-488,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-573,-24,0,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-555,-24,0,256,0,3,-491,-24,0,256,0,7,-487,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-554,-24,0,256,0,0,-410,-248,-32,256,0,4:-563,-24,0,256,0,3,-423,-248,-32,256,0,5:-574,-24,0,256,0,2,-570,-24,0,256,0,6,-562,-24,0,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-3,-5,-2:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-572,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-541,8,-32,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-583,-24,0,256,0,3,-575,-24,0,256,0,7,-571,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-582,-24,0,256,0,0,-410,-248,-32,256,0,4:-531,8,-32,256,0,3,-423,-248,-32,256,0,5:-542,8,-32,256,0,2,-538,8,-32,256,0,6,-530,8,-32,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-5,-2,-5,-3:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-209,-504,0,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-224,-504,0,256,0,6,-220,-504,0,256,0,2,-216,-504,0,256,0,6:-225,-504,0,256,0,1,-221,-504,0,256,0,7,-217,-504,0,256,0,1,135,-760,0,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-214,-504,0,256,0,6,-210,-504,0,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-223,-504,0,256,0,5,-215,-504,0,256,0,1,-211,-504,0,256,0,7:-426,-248,-32,256,0,0,-222,-504,0,256,0,4:-508,8,-32,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-213,-504,0,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-212,-504,0,256,0,4:-477,8,0,256,0,3,-365,-248,0,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-519,8,-32,256,0,3,-511,8,-32,256,0,7,-507,8,-32,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-518,8,-32,256,0,0,-410,-248,-32,256,0,4:-467,8,0,256,0,3,-423,-248,-32,256,0,5:-478,8,0,256,0,2,-474,8,0,256,0,6,-466,8,0,256,0,0,-370,-248,0,256,0,6,-366,-248,0,256,0,2,-422,-248,-32,256,0,4",
   "-5,-1,-5,-4:-248,-504,0,256,0,2,-240,-504,0,256,0,6,-232,-504,0,256,0,2,136,-760,0,256,0,4:-249,-504,0,256,0,1,-245,-504,0,256,0,5,-241,-504,0,256,0,1,-233,-504,0,256,0,7:-288,-504,0,256,0,2,-284,-504,0,256,0,6,-256,-504,0,256,0,2,-244,-504,0,256,0,4,484,-1016,0,256,0,2:-397,-248,0,256,0,3,-289,-504,0,256,0,7,-285,-504,0,256,0,1,-257,-504,0,256,0,7,483,-1016,0,256,0,1:-375,-248,0,256,0,3,-239,-504,0,256,0,5,-235,-504,0,256,0,3:-374,-248,0,256,0,0,-282,-504,0,256,0,6,-238,-504,0,256,0,0,-234,-504,0,256,0,4:-283,-504,0,256,0,1:-398,-248,0,256,0,2,-394,-248,0,256,0,6,-290,-504,0,256,0,2,-270,-504,0,256,0,6,-258,-504,0,256,0,2:-476,8,0,256,0,0,-388,-248,0,256,0,6,-376,-248,0,256,0,2,-372,-248,0,256,0,6,-236,-504,0,256,0,2:-501,8,0,256,0,3,-389,-248,0,256,0,7,-385,-248,0,256,0,3,-377,-248,0,256,0,7,-373,-248,0,256,0,1,-281,-504,0,256,0,5,-237,-504,0,256,0,1:-500,8,0,256,0,0,-392,-248,0,256,0,6,-384,-248,0,256,0,0,-380,-248,0,256,0,6,-280,-504,0,256,0,0:-393,-248,0,256,0,1,-381,-248,0,256,0,7,-273,-504,0,256,0,3,-269,-504,0,256,0,5,-265,-504,0,256,0,3:-495,8,0,256,0,3,-479,8,0,256,0,7,-475,8,0,256,0,1,-387,-248,0,256,0,5,-371,-248,0,256,0,1,-367,-248,0,256,0,7:-502,8,0,256,0,2,-498,8,0,256,0,6,-494,8,0,256,0,0,-490,8,0,256,0,6,-390,-248,0,256,0,2,-386,-248,0,256,0,4,-378,-248,0,256,0,2:-535,8,0,256,0,3,-503,8,0,256,0,7,-499,8,0,256,0,1,-491,8,0,256,0,7,-391,-248,0,256,0,1,-383,-248,0,256,0,5,-379,-248,0,256,0,1,-279,-504,0,256,0,5,-275,-504,0,256,0,3:-534,8,0,256,0,0,-382,-248,0,256,0,4,-278,-504,0,256,0,0,-274,-504,0,256,0,4,-266,-504,0,256,0,2",
   "-5,1,-4,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,2,-3,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-5,3,-2,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-369,-216,0,256,0,3,-253,-472,0,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-491,40,0,256,0,3,-311,-504,-32,256,0,5:-490,40,0,256,0,0,-382,-216,0,256,0,6,-370,-216,0,256,0,2,-366,-216,0,256,0,6,-254,-472,0,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-473,-216,0,256,0,3,-345,-216,0,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-492,40,0,256,0,2,-488,40,0,256,0,6,-472,-216,0,256,0,0:-501,40,0,256,0,3,-493,40,0,256,0,7,-489,40,0,256,0,1,-381,-216,0,256,0,5,-373,-216,0,256,0,3,-365,-216,0,256,0,5:-347,296,0,256,0,3,-403,-248,-32,256,0,5:-346,296,0,256,0,0,-486,40,0,256,0,6,-474,-216,0,256,0,2,-470,-216,0,256,0,6,-346,-216,0,256,0,2,-402,-248,-32,256,0,4:-487,40,0,256,0,1,-475,-216,0,256,0,7,-471,-216,0,256,0,1,-347,-216,0,256,0,7:-502,40,0,256,0,2,-498,40,0,256,0,6,-494,40,0,256,0,2,-378,-216,0,256,0,6,-374,-216,0,256,0,2,-362,-216,0,256,0,6",
   "-5,4,-1,-5:-388,-216,0,256,0,2,-384,-216,0,256,0,6,-368,-216,0,256,0,0:-397,-216,0,256,0,3,-389,-216,0,256,0,7,-385,-216,0,256,0,1,-269,-472,0,256,0,5,-5,-728,0,256,0,3,3,-728,0,256,0,5:-396,-216,0,256,0,0,-296,-472,0,256,0,6,-268,-472,0,256,0,0,-4,-728,0,256,0,4,4,-728,0,256,0,0,112,-728,0,256,0,6,124,-728,0,256,0,2:-301,-472,0,256,0,3,-297,-472,0,256,0,7,-293,-472,0,256,0,3,-281,-472,0,256,0,5,-17,-728,0,256,0,3,95,-728,0,256,0,5,111,-728,0,256,0,1,123,-728,0,256,0,7:-383,-216,0,256,0,1,-371,-216,0,256,0,7,-367,-216,0,256,0,1,-255,-472,0,256,0,7:-398,-216,0,256,0,2,-394,-216,0,256,0,6,-390,-216,0,256,0,2,-266,-472,0,256,0,6,-6,-728,0,256,0,2,6,-728,0,256,0,6:-403,-216,0,256,0,3,-399,-216,0,256,0,7,-395,-216,0,256,0,1,-391,-216,0,256,0,7,-303,-472,0,256,0,3,-295,-472,0,256,0,5,-267,-472,0,256,0,1,-7,-728,0,256,0,7,5,-728,0,256,0,1,113,-728,0,256,0,5,121,-728,0,256,0,3:-402,-216,0,256,0,0,-302,-472,0,256,0,4,-298,-472,0,256,0,2,-294,-472,0,256,0,4,-18,-728,0,256,0,2,-14,-728,0,256,0,6,114,-728,0,256,0,0,122,-728,0,256,0,4:-500,40,0,256,0,0,-408,-216,0,256,0,6,-380,-216,0,256,0,0,-372,-216,0,256,0,4,-364,-216,0,256,0,0,-264,-472,0,256,0,6,-256,-472,0,256,0,2,8,-728,0,256,0,6:-413,-216,0,256,0,3,-409,-216,0,256,0,7,-405,-216,0,256,0,3,-393,-216,0,256,0,5,-265,-472,0,256,0,1,-257,-472,0,256,0,7,7,-728,0,256,0,1:-412,-216,0,256,0,0,-404,-216,0,256,0,4,-400,-216,0,256,0,2,-392,-216,0,256,0,4,-304,-472,0,256,0,2,-12,-728,0,256,0,6,-8,-728,0,256,0,2,116,-728,0,256,0,6,120,-728,0,256,0,2:-401,-216,0,256,0,1,-305,-472,0,256,0,7,-13,-728,0,256,0,1,-9,-728,0,256,0,7,115,-728,0,256,0,1,119,-728,0,256,0,7:-507,40,0,256,0,3,-503,40,0,256,0,7,-499,40,0,256,0,1,-495,40,0,256,0,7,-415,-216,0,256,0,3,-407,-216,0,256,0,5,-379,-216,0,256,0,1,-375,-216,0,256,0,7,-363,-216,0,256,0,1,-263,-472,0,256,0,5,-259,-472,0,256,0,3,9,-728,0,256,0,5:-506,40,0,256,0,0,-414,-216,0,256,0,4,-410,-216,0,256,0,2,-406,-216,0,256,0,4,-262,-472,0,256,0,0,-258,-472,0,256,0,4,10,-728,0,256,0,0,26,-728,0,256,0,6:-411,-216,0,256,0,1,-11,-728,0,256,0,5,17,-728,0,256,0,3,25,-728,0,256,0,7,29,-728,0,256,0,3,117,-728,0,256,0,5:-306,-472,0,256,0,2,-10,-728,0,256,0,4,18,-728,0,256,0,0,22,-728,0,256,0,6,30,-728,0,256,0,0,118,-728,0,256,0,4",
   "-4,-5,-5,5:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-4,-5,-5,4:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-4,-5,-5,3:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-4,-5,-5,2:540,-1048,0,256,0,2,668,-1048,0,256,0,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-165,-536,0,256,0,3,159,-792,0,256,0,5,539,-1048,0,256,0,1,543,-1048,0,256,0,5,667,-1048,0,256,0,1,-461,32,-56,0,256,7:-176,-536,0,256,0,2,-168,-536,0,256,0,6,-164,-536,0,256,0,0,160,-792,0,256,0,4,536,-1048,0,256,0,2,544,-1048,0,256,0,4:-177,-536,0,256,0,1,-173,-536,0,256,0,5,-169,-536,0,256,0,1,163,-792,0,256,0,5,535,-1048,0,256,0,1,547,-1048,0,256,0,5:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-166,-536,0,256,0,2,-462,32,-56,0,256,4:-167,-536,0,256,0,1,-163,-536,0,256,0,5,-147,-536,0,256,0,3:-162,-536,0,256,0,0,-150,-536,0,256,0,6,-146,-536,0,256,0,0,174,-792,0,256,0,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-148,-536,0,256,0,2,176,-792,0,256,0,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-381,-280,0,256,0,3,-161,-536,0,256,0,5,-149,-536,0,256,0,1,-145,-536,0,256,0,5,175,-792,0,256,0,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-382,-280,0,256,0,2,-442,32,200,0,256,4",
   "-4,-5,-5,1:-192,-536,0,256,0,2,-188,-536,0,256,0,6,-184,-536,0,256,0,2,-172,-536,0,256,0,4,164,-792,0,256,0,0,172,-792,0,256,0,6,548,-1048,0,256,0,0:-397,-280,0,256,0,3,-193,-536,0,256,0,7,-189,-536,0,256,0,1,-185,-536,0,256,0,7,167,-792,0,256,0,3,171,-792,0,256,0,7,551,-1048,0,256,0,3,567,-1048,0,256,0,5:-396,-280,0,256,0,0,-204,-536,0,256,0,6,-200,-536,0,256,0,2,-196,-536,0,256,0,6,168,-792,0,256,0,0,552,-1048,0,256,0,4,556,-1048,0,256,0,2,568,-1048,0,256,0,4:-205,-536,0,256,0,1,-201,-536,0,256,0,7,-197,-536,0,256,0,1,71,-760,-32,256,0,5,555,-1048,0,256,0,1:-391,-280,0,256,0,3,-187,-536,0,256,0,5,-159,-536,0,256,0,3,-151,-536,0,256,0,7,-143,-536,0,256,0,3,165,-792,0,256,0,5,173,-792,0,256,0,1,549,-1048,0,256,0,5:-398,-280,0,256,0,2,-394,-280,0,256,0,6,-390,-280,0,256,0,0,-386,-280,0,256,0,6,-194,-536,0,256,0,2,-186,-536,0,256,0,4,-158,-536,0,256,0,0,-154,-536,0,256,0,6,-142,-536,0,256,0,0,166,-792,0,256,0,4,170,-792,0,256,0,2,550,-1048,0,256,0,4:-407,-280,0,256,0,3,-399,-280,0,256,0,7,-395,-280,0,256,0,1,-387,-280,0,256,0,7,-267,-536,0,256,0,3,-203,-536,0,256,0,5,-195,-536,0,256,0,1,-155,-536,0,256,0,7,169,-792,0,256,0,1:-406,-280,0,256,0,0,-270,-536,0,256,0,6,-266,-536,0,256,0,0,-202,-536,0,256,0,4:-392,-280,0,256,0,2,-384,-280,0,256,0,6,-380,-280,0,256,0,0,-160,-536,0,256,0,4,-152,-536,0,256,0,2,-144,-536,0,256,0,4:-393,-280,0,256,0,1,-389,-280,0,256,0,5,-385,-280,0,256,0,1,-157,-536,0,256,0,5,-153,-536,0,256,0,1,-141,-536,0,256,0,5:-408,-280,0,256,0,2,-404,-280,0,256,0,6,-400,-280,0,256,0,2,-388,-280,0,256,0,4,-268,-536,0,256,0,2,-156,-536,0,256,0,4,-140,-536,0,256,0,0,-128,-536,0,256,0,6:-461,-24,0,256,0,3,-409,-280,0,256,0,7,-405,-280,0,256,0,1,-401,-280,0,256,0,7,-269,-536,0,256,0,1,-265,-536,0,256,0,5,-137,-536,0,256,0,3,-129,-536,0,256,0,7:-383,-280,0,256,0,1,-379,-280,0,256,0,5,-251,-536,0,256,0,3:-378,-280,0,256,0,0,-254,-536,0,256,0,6,-250,-536,0,256,0,0,-126,-536,0,256,0,6:-455,-24,0,256,0,3,-403,-280,0,256,0,5,-375,-280,0,256,0,3,-255,-536,0,256,0,7,-247,-536,0,256,0,3,-139,-536,0,256,0,5,-127,-536,0,256,0,1:-462,-24,0,256,0,2,-458,-24,0,256,0,6,-454,-24,0,256,0,0,-450,-24,0,256,0,6,-410,-280,0,256,0,2,-402,-280,0,256,0,4,-374,-280,0,256,0,0,-258,-536,0,256,0,6,-246,-536,0,256,0,0,-138,-536,0,256,0,4,-130,-536,0,256,0,2",
   "-4,-4,-5,0:-276,-536,0,256,0,2,-272,-536,0,256,0,6,-212,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-280,0,256,0,3,-277,-536,0,256,0,7,-273,-536,0,256,0,1,-213,-536,0,256,0,7:-416,-280,0,256,0,0,-288,-536,0,256,0,6,-284,-536,0,256,0,2,-280,-536,0,256,0,6:-289,-536,0,256,0,1,-285,-536,0,256,0,7,-281,-536,0,256,0,1,71,-760,-32,256,0,5:-271,-536,0,256,0,1:-418,-280,0,256,0,2,-414,-280,0,256,0,6,-278,-536,0,256,0,2,-230,-536,0,256,0,6,-214,-536,0,256,0,2:-427,-280,0,256,0,3,-419,-280,0,256,0,7,-415,-280,0,256,0,1,-287,-536,0,256,0,5,-279,-536,0,256,0,1,-231,-536,0,256,0,7,-219,-536,0,256,0,3,-215,-536,0,256,0,7:-426,-280,0,256,0,0,-286,-536,0,256,0,4,-218,-536,0,256,0,0:-460,-24,0,256,0,0,-412,-280,0,256,0,6,-264,-536,0,256,0,0,-260,-536,0,256,0,6,-136,-536,0,256,0,0,-132,-536,0,256,0,6:-413,-280,0,256,0,1,-261,-536,0,256,0,7,-233,-536,0,256,0,3,-229,-536,0,256,0,5,-221,-536,0,256,0,3,-133,-536,0,256,0,7:-428,-280,0,256,0,2,-424,-280,0,256,0,6,-420,-280,0,256,0,2,-232,-536,0,256,0,4,-228,-536,0,256,0,0,-220,-536,0,256,0,4,-216,-536,0,256,0,2:-489,-24,0,256,0,3,-429,-248,-32,256,0,7,-425,-280,0,256,0,1,-421,-280,0,256,0,7,-217,-536,0,256,0,1:-471,-24,0,256,0,3,-463,-24,0,256,0,7,-459,-24,0,256,0,1,-451,-24,0,256,0,7,-411,-280,0,256,0,1,-263,-536,0,256,0,5,-259,-536,0,256,0,1,-135,-536,0,256,0,5,-131,-536,0,256,0,1:-470,-24,0,256,0,0,-262,-536,0,256,0,4,-234,-536,0,256,0,2,-226,-536,0,256,0,6,-222,-536,0,256,0,2,-134,-536,0,256,0,4:-479,-24,0,256,0,3,-423,-280,0,256,0,5,-239,-536,0,256,0,3,-235,-536,0,256,0,7,-227,-536,0,256,0,1,-223,-536,0,256,0,7:-490,-24,0,256,0,2,-486,-24,0,256,0,6,-478,-24,0,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-280,0,256,0,4,-238,-536,0,256,0,0",
   "-4,-3,-5,-1:-304,-536,0,256,0,2,-300,-536,0,256,0,6,-296,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-273,-504,-32,256,0,7,-301,-536,0,256,0,1,-297,-536,0,256,0,7:-416,-248,-32,256,0,0,-288,-504,-32,256,0,6,-284,-504,-32,256,0,2,-280,-504,-32,256,0,6:-289,-504,-32,256,0,1,-285,-504,-32,256,0,7,-281,-504,-32,256,0,1,71,-760,-32,256,0,5:-407,-248,-32,256,0,3,-299,-536,0,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-278,-504,-32,256,0,6,-274,-504,-32,256,0,2,-298,-536,0,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-287,-504,-32,256,0,5,-279,-504,-32,256,0,1,-275,-504,-32,256,0,7:-426,-248,-32,256,0,0,-286,-504,-32,256,0,4:-488,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-277,-504,-32,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-276,-504,-32,256,0,4:-573,-24,0,256,0,3,-429,-248,-32,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-555,-24,0,256,0,3,-491,-24,0,256,0,7,-487,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-554,-24,0,256,0,0,-410,-248,-32,256,0,4:-563,-24,0,256,0,3,-423,-248,-32,256,0,5:-574,-24,0,256,0,2,-570,-24,0,256,0,6,-562,-24,0,256,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-248,-32,256,0,4",
   "-4,-2,-5,-2:-272,-504,-32,256,0,2,-268,-504,-32,256,0,6,-264,-504,-32,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-209,-504,0,256,0,7,-269,-504,-32,256,0,1,-265,-504,-32,256,0,7:-416,-248,-32,256,0,0,-224,-504,0,256,0,6,-220,-504,0,256,0,2,-216,-504,0,256,0,6:-225,-504,0,256,0,1,-221,-504,0,256,0,7,-217,-504,0,256,0,1,135,-760,0,256,0,5:-407,-248,-32,256,0,3,-267,-504,-32,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-214,-504,0,256,0,6,-210,-504,0,256,0,2,-266,-504,-32,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-223,-504,0,256,0,5,-215,-504,0,256,0,1,-211,-504,0,256,0,7:-426,-248,-32,256,0,0,-222,-504,0,256,0,4:-572,-24,0,256,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-213,-504,0,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-212,-504,0,256,0,4:-477,8,0,256,0,3,-365,-248,0,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:-583,-24,0,256,0,3,-575,-24,0,256,0,7,-571,-24,0,256,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:-582,-24,0,256,0,0,-410,-248,-32,256,0,4:-467,8,0,256,0,3,-423,-248,-32,256,0,5:-478,8,0,256,0,2,-474,8,0,256,0,6,-466,8,0,256,0,0,-370,-248,0,256,0,6,-366,-248,0,256,0,2,-422,-248,-32,256,0,4",
   "-4,-1,-5,-3:-248,-504,0,256,0,2,-240,-504,0,256,0,6,-232,-504,0,256,0,2,136,-760,0,256,0,4:-249,-504,0,256,0,1,-245,-504,0,256,0,5,-241,-504,0,256,0,1,-233,-504,0,256,0,7:-288,-504,0,256,0,2,-284,-504,0,256,0,6,-256,-504,0,256,0,2,-244,-504,0,256,0,4,484,-1016,0,256,0,2:-397,-248,0,256,0,3,-289,-504,0,256,0,7,-285,-504,0,256,0,1,-257,-504,0,256,0,7,483,-1016,0,256,0,1:-375,-248,0,256,0,3,-239,-504,0,256,0,5,-235,-504,0,256,0,3:-374,-248,0,256,0,0,-282,-504,0,256,0,6,-238,-504,0,256,0,0,-234,-504,0,256,0,4:-283,-504,0,256,0,1:-398,-248,0,256,0,2,-394,-248,0,256,0,6,-290,-504,0,256,0,2,-270,-504,0,256,0,6,-258,-504,0,256,0,2:-476,8,0,256,0,0,-388,-248,0,256,0,6,-376,-248,0,256,0,2,-372,-248,0,256,0,6,-236,-504,0,256,0,2:-501,8,0,256,0,3,-389,-248,0,256,0,7,-385,-248,0,256,0,3,-377,-248,0,256,0,7,-373,-248,0,256,0,1,-281,-504,0,256,0,5,-237,-504,0,256,0,1:-500,8,0,256,0,0,-392,-248,0,256,0,6,-384,-248,0,256,0,0,-380,-248,0,256,0,6,-280,-504,0,256,0,0:-393,-248,0,256,0,1,-381,-248,0,256,0,7,-273,-504,0,256,0,3,-269,-504,0,256,0,5,-265,-504,0,256,0,3:-495,8,0,256,0,3,-479,8,0,256,0,7,-475,8,0,256,0,1,-387,-248,0,256,0,5,-371,-248,0,256,0,1,-367,-248,0,256,0,7:-502,8,0,256,0,2,-498,8,0,256,0,6,-494,8,0,256,0,0,-490,8,0,256,0,6,-390,-248,0,256,0,2,-386,-248,0,256,0,4,-378,-248,0,256,0,2:-535,8,0,256,0,3,-503,8,0,256,0,7,-499,8,0,256,0,1,-491,8,0,256,0,7,-391,-248,0,256,0,1,-383,-248,0,256,0,5,-379,-248,0,256,0,1,-279,-504,0,256,0,5,-275,-504,0,256,0,3:-534,8,0,256,0,0,-382,-248,0,256,0,4,-278,-504,0,256,0,0,-274,-504,0,256,0,4,-266,-504,0,256,0,2",
   "-4,0,-4,-4:-396,-248,0,256,0,0,-300,-504,0,256,0,6,-296,-504,0,256,0,2,-292,-504,0,256,0,6:-301,-504,0,256,0,1,-297,-504,0,256,0,7,-293,-504,0,256,0,1,91,-760,-32,256,0,5:-316,-504,0,256,0,2,-312,-504,0,256,0,6,-308,-504,0,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,0,256,0,1,-309,-504,0,256,0,7:-407,-248,0,256,0,3,-399,-248,0,256,0,7,-395,-248,0,256,0,1,-299,-504,0,256,0,5,-291,-504,0,256,0,1,-271,-504,0,256,0,7,-263,-504,0,256,0,3,-259,-504,0,256,0,7:-406,-248,0,256,0,0,-298,-504,0,256,0,4,-262,-504,0,256,0,0:-419,-248,-32,256,0,3,-311,-504,0,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,0,256,0,4:-408,-248,0,256,0,2,-404,-248,0,256,0,6,-400,-248,0,256,0,2,-272,-504,0,256,0,4,-268,-504,0,256,0,0,-264,-504,0,256,0,4,-260,-504,0,256,0,2:-553,8,0,256,0,3,-409,-248,-32,256,0,7,-405,-248,0,256,0,1,-401,-248,0,256,0,7,-261,-504,0,256,0,1:-552,8,0,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,0,256,0,3,-403,-248,0,256,0,5,-267,-504,0,256,0,1:-554,8,0,256,0,2,-550,8,0,256,0,6,-542,8,0,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,0,256,0,4:-563,8,0,256,0,3,-555,8,0,256,0,7,-551,8,0,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,0,256,0,0,-422,-248,-32,256,0,4",
   "-4,1,-3,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-419,-248,-32,256,0,3,-311,-504,-32,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-553,8,-32,256,0,3,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-552,8,-32,256,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:-543,8,-32,256,0,3,-403,-248,-32,256,0,5:-554,8,-32,256,0,2,-550,8,-32,256,0,6,-542,8,-32,256,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,-32,256,0,4:-563,8,-32,256,0,3,-555,8,-32,256,0,7,-551,8,-32,256,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:-562,8,-32,256,0,0,-422,-248,-32,256,0,4",
   "-4,2,-2,-5:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-369,-216,0,256,0,3,-253,-472,0,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:-491,40,0,256,0,3,-311,-504,-32,256,0,5:-490,40,0,256,0,0,-382,-216,0,256,0,6,-370,-216,0,256,0,2,-366,-216,0,256,0,6,-254,-472,0,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-473,-216,0,256,0,3,-345,-216,0,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:-492,40,0,256,0,2,-488,40,0,256,0,6,-472,-216,0,256,0,0:-501,40,0,256,0,3,-493,40,0,256,0,7,-489,40,0,256,0,1,-381,-216,0,256,0,5,-373,-216,0,256,0,3,-365,-216,0,256,0,5:-347,296,0,256,0,3,-403,-248,-32,256,0,5:-346,296,0,256,0,0,-486,40,0,256,0,6,-474,-216,0,256,0,2,-470,-216,0,256,0,6,-346,-216,0,256,0,2,-402,-248,-32,256,0,4:-487,40,0,256,0,1,-475,-216,0,256,0,7,-471,-216,0,256,0,1,-347,-216,0,256,0,7:-502,40,0,256,0,2,-498,40,0,256,0,6,-494,40,0,256,0,2,-378,-216,0,256,0,6,-374,-216,0,256,0,2,-362,-216,0,256,0,6",
   "-4,3,-1,-5:-388,-216,0,256,0,2,-384,-216,0,256,0,6,-368,-216,0,256,0,0:-397,-216,0,256,0,3,-389,-216,0,256,0,7,-385,-216,0,256,0,1,-269,-472,0,256,0,5,-5,-728,0,256,0,3,3,-728,0,256,0,5:-396,-216,0,256,0,0,-296,-472,0,256,0,6,-268,-472,0,256,0,0,-4,-728,0,256,0,4,4,-728,0,256,0,0,112,-728,0,256,0,6,124,-728,0,256,0,2:-301,-472,0,256,0,3,-297,-472,0,256,0,7,-293,-472,0,256,0,3,-281,-472,0,256,0,5,-17,-728,0,256,0,3,95,-728,0,256,0,5,111,-728,0,256,0,1,123,-728,0,256,0,7:-383,-216,0,256,0,1,-371,-216,0,256,0,7,-367,-216,0,256,0,1,-255,-472,0,256,0,7:-398,-216,0,256,0,2,-394,-216,0,256,0,6,-390,-216,0,256,0,2,-266,-472,0,256,0,6,-6,-728,0,256,0,2,6,-728,0,256,0,6:-403,-216,0,256,0,3,-399,-216,0,256,0,7,-395,-216,0,256,0,1,-391,-216,0,256,0,7,-303,-472,0,256,0,3,-295,-472,0,256,0,5,-267,-472,0,256,0,1,-7,-728,0,256,0,7,5,-728,0,256,0,1,113,-728,0,256,0,5,121,-728,0,256,0,3:-402,-216,0,256,0,0,-302,-472,0,256,0,4,-298,-472,0,256,0,2,-294,-472,0,256,0,4,-18,-728,0,256,0,2,-14,-728,0,256,0,6,114,-728,0,256,0,0,122,-728,0,256,0,4:-500,40,0,256,0,0,-408,-216,0,256,0,6,-380,-216,0,256,0,0,-372,-216,0,256,0,4,-364,-216,0,256,0,0,-264,-472,0,256,0,6,-256,-472,0,256,0,2,8,-728,0,256,0,6:-413,-216,0,256,0,3,-409,-216,0,256,0,7,-405,-216,0,256,0,3,-393,-216,0,256,0,5,-265,-472,0,256,0,1,-257,-472,0,256,0,7,7,-728,0,256,0,1:-412,-216,0,256,0,0,-404,-216,0,256,0,4,-400,-216,0,256,0,2,-392,-216,0,256,0,4,-304,-472,0,256,0,2,-12,-728,0,256,0,6,-8,-728,0,256,0,2,116,-728,0,256,0,6,120,-728,0,256,0,2:-401,-216,0,256,0,1,-305,-472,0,256,0,7,-13,-728,0,256,0,1,-9,-728,0,256,0,7,115,-728,0,256,0,1,119,-728,0,256,0,7:-507,40,0,256,0,3,-503,40,0,256,0,7,-499,40,0,256,0,1,-495,40,0,256,0,7,-415,-216,0,256,0,3,-407,-216,0,256,0,5,-379,-216,0,256,0,1,-375,-216,0,256,0,7,-363,-216,0,256,0,1,-263,-472,0,256,0,5,-259,-472,0,256,0,3,9,-728,0,256,0,5:-506,40,0,256,0,0,-414,-216,0,256,0,4,-410,-216,0,256,0,2,-406,-216,0,256,0,4,-262,-472,0,256,0,0,-258,-472,0,256,0,4,10,-728,0,256,0,0,26,-728,0,256,0,6:-411,-216,0,256,0,1,-11,-728,0,256,0,5,17,-728,0,256,0,3,25,-728,0,256,0,7,29,-728,0,256,0,3,117,-728,0,256,0,5:-306,-472,0,256,0,2,-10,-728,0,256,0,4,18,-728,0,256,0,0,22,-728,0,256,0,6,30,-728,0,256,0,0,118,-728,0,256,0,4",
   "-4,4,0,-5:-300,-472,0,256,0,0,-292,-472,0,256,0,4,-288,-472,0,256,0,2,-280,-472,0,256,0,4,-16,-728,0,256,0,0,48,-728,0,256,0,6,56,-728,0,256,0,2,96,-728,0,256,0,4,468,-984,0,256,0,2:-289,-472,0,256,0,1,47,-728,0,256,0,7,51,-728,0,256,0,3,55,-728,0,256,0,7,467,-984,0,256,0,1,995,-1240,0,256,0,5,999,-1240,0,256,0,3,1011,-1240,0,256,0,5:52,-728,0,256,0,0,412,-984,0,256,0,6,996,-1240,0,256,0,0,1000,-1240,0,256,0,4,1008,-1240,0,256,0,2,1012,-1240,0,256,0,4:407,-984,0,256,0,3,411,-984,0,256,0,7,415,-984,0,256,0,3,1003,-1240,0,256,0,5,1007,-1240,0,256,0,1,1015,-1240,0,256,0,5,1019,-1240,0,256,0,3:-299,-472,0,256,0,1,-19,-728,0,256,0,7,-15,-728,0,256,0,1,49,-728,0,256,0,5:46,-728,0,256,0,2,50,-728,0,256,0,4,54,-728,0,256,0,2,402,-32,952,0,256,6,998,-1240,0,256,0,2:41,-728,0,256,0,3,45,-728,0,256,0,7,53,-728,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-984,0,256,0,5,997,-1240,0,256,0,1:42,-728,0,256,0,0,406,-32,952,0,256,4,410,-984,0,256,0,2,414,-984,0,256,0,4,1018,-1240,0,256,0,2:-20,-728,0,256,0,2:-25,-728,0,256,0,3,-21,-728,0,256,0,7,39,-728,0,256,0,3,403,-32,952,0,256,5:-24,-728,0,256,0,0,40,-728,0,256,0,4,44,-728,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:43,-728,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-472,0,256,0,3,-307,-472,0,256,0,7,-27,-728,0,256,0,3,21,-728,0,256,0,7,37,-728,0,256,0,3:-310,-472,0,256,0,0,-26,-728,0,256,0,4,-22,-728,0,256,0,2,38,-728,0,256,0,4:-23,-728,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-4,5,1,-5:408,-984,0,256,0,0,416,-984,0,256,0,4,420,-984,0,256,0,2,948,-1240,0,256,0,6,956,-1240,0,256,0,2,1004,-1240,0,256,0,4,1016,-1240,0,256,0,0,1020,-1240,0,256,0,4:419,-984,0,256,0,1,947,-1240,0,256,0,7,951,-1240,0,256,0,3,955,-1240,0,256,0,7:952,-1240,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:409,-984,0,256,0,1,949,-1240,0,256,0,5,1017,-1240,0,256,0,1:946,-1240,0,256,0,2,950,-1240,0,256,0,4,954,-1240,0,256,0,2,402,-32,952,0,256,6:941,-1240,0,256,0,3,945,-1240,0,256,0,7,953,-1240,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:942,-1240,0,256,0,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,936,-1240,0,256,0,6:931,-1240,0,256,0,3,935,-1240,0,256,0,7,939,-1240,0,256,0,3,403,-32,952,0,256,5:932,-1240,0,256,0,0,940,-1240,0,256,0,4,944,-1240,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:943,-1240,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,937,-1240,0,256,0,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,934,-1240,0,256,0,2,938,-1240,0,256,0,4:933,-1240,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-4,5,2,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-4,5,3,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-4,5,4,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-4,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,-5,-5,5:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-3,-5,-5,4:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-3,-5,-5,3:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-442,32,200,0,256,4",
   "-3,-5,-5,2:540,-1048,0,256,0,2,668,-1048,0,256,0,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-165,-536,0,256,0,3,159,-792,0,256,0,5,539,-1048,0,256,0,1,543,-1048,0,256,0,5,667,-1048,0,256,0,1,-461,32,-56,0,256,7:-176,-536,0,256,0,2,-168,-536,0,256,0,6,-164,-536,0,256,0,0,160,-792,0,256,0,4,536,-1048,0,256,0,2,544,-1048,0,256,0,4:-177,-536,0,256,0,1,-173,-536,0,256,0,5,-169,-536,0,256,0,1,163,-792,0,256,0,5,535,-1048,0,256,0,1,547,-1048,0,256,0,5:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-166,-536,0,256,0,2,-462,32,-56,0,256,4:-167,-536,0,256,0,1,-163,-536,0,256,0,5,-147,-536,0,256,0,3:-162,-536,0,256,0,0,-150,-536,0,256,0,6,-146,-536,0,256,0,0,174,-792,0,256,0,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-445,32,200,0,256,3,-449,32,-56,0,256,7:-148,-536,0,256,0,2,176,-792,0,256,0,6,-444,32,200,0,256,0,-440,32,200,0,256,6:-381,-280,0,256,0,3,-161,-536,0,256,0,5,-149,-536,0,256,0,1,-145,-536,0,256,0,5,175,-792,0,256,0,1,-441,32,200,0,256,7:-435,32,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-446,32,200,0,256,2,-438,32,200,0,256,6,-434,32,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-447,32,200,0,256,1,-443,32,200,0,256,5,-439,32,200,0,256,1,-439,32,-56,0,256,7:-382,-280,0,256,0,2,-442,32,200,0,256,4",
   "-3,-4,-5,1:-192,-536,0,256,0,2,-188,-536,0,256,0,6,-184,-536,0,256,0,2,-172,-536,0,256,0,4,164,-792,0,256,0,0,172,-792,0,256,0,6,548,-1048,0,256,0,0:-397,-280,0,256,0,3,-193,-536,0,256,0,7,-189,-536,0,256,0,1,-185,-536,0,256,0,7,167,-792,0,256,0,3,171,-792,0,256,0,7,551,-1048,0,256,0,3,567,-1048,0,256,0,5:-396,-280,0,256,0,0,-204,-536,0,256,0,6,-200,-536,0,256,0,2,-196,-536,0,256,0,6,168,-792,0,256,0,0,552,-1048,0,256,0,4,556,-1048,0,256,0,2,568,-1048,0,256,0,4:-205,-536,0,256,0,1,-201,-536,0,256,0,7,-197,-536,0,256,0,1,71,-760,-32,256,0,5,555,-1048,0,256,0,1:-391,-280,0,256,0,3,-187,-536,0,256,0,5,-159,-536,0,256,0,3,-151,-536,0,256,0,7,-143,-536,0,256,0,3,165,-792,0,256,0,5,173,-792,0,256,0,1,549,-1048,0,256,0,5:-398,-280,0,256,0,2,-394,-280,0,256,0,6,-390,-280,0,256,0,0,-386,-280,0,256,0,6,-194,-536,0,256,0,2,-186,-536,0,256,0,4,-158,-536,0,256,0,0,-154,-536,0,256,0,6,-142,-536,0,256,0,0,166,-792,0,256,0,4,170,-792,0,256,0,2,550,-1048,0,256,0,4:-407,-280,0,256,0,3,-399,-280,0,256,0,7,-395,-280,0,256,0,1,-387,-280,0,256,0,7,-267,-536,0,256,0,3,-203,-536,0,256,0,5,-195,-536,0,256,0,1,-155,-536,0,256,0,7,169,-792,0,256,0,1:-406,-280,0,256,0,0,-270,-536,0,256,0,6,-266,-536,0,256,0,0,-202,-536,0,256,0,4:-392,-280,0,256,0,2,-384,-280,0,256,0,6,-380,-280,0,256,0,0,-160,-536,0,256,0,4,-152,-536,0,256,0,2,-144,-536,0,256,0,4:-393,-280,0,256,0,1,-389,-280,0,256,0,5,-385,-280,0,256,0,1,-157,-536,0,256,0,5,-153,-536,0,256,0,1,-141,-536,0,256,0,5:-408,-280,0,256,0,2,-404,-280,0,256,0,6,-400,-280,0,256,0,2,-388,-280,0,256,0,4,-268,-536,0,256,0,2,-156,-536,0,256,0,4,-140,-536,0,256,0,0,-128,-536,0,256,0,6:1915,0,0,0,0,3,-409,-280,0,256,0,7,-405,-280,0,256,0,1,-401,-280,0,256,0,7,-269,-536,0,256,0,1,-265,-536,0,256,0,5,-137,-536,0,256,0,3,-129,-536,0,256,0,7:-383,-280,0,256,0,1,-379,-280,0,256,0,5,-251,-536,0,256,0,3:-378,-280,0,256,0,0,-254,-536,0,256,0,6,-250,-536,0,256,0,0,-126,-536,0,256,0,6:1921,0,0,0,0,3,-403,-280,0,256,0,5,-375,-280,0,256,0,3,-255,-536,0,256,0,7,-247,-536,0,256,0,3,-139,-536,0,256,0,5,-127,-536,0,256,0,1:1914,0,0,0,0,2,1918,0,0,0,0,6,1922,0,0,0,0,0,1926,0,0,0,0,6,-410,-280,0,256,0,2,-402,-280,0,256,0,4,-374,-280,0,256,0,0,-258,-536,0,256,0,6,-246,-536,0,256,0,0,-138,-536,0,256,0,4,-130,-536,0,256,0,2",
   "-3,-3,-5,0:-276,-536,0,256,0,2,-272,-536,0,256,0,6,-212,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-280,0,256,0,3,-277,-536,0,256,0,7,-273,-536,0,256,0,1,-213,-536,0,256,0,7:-416,-280,0,256,0,0,-288,-536,0,256,0,6,-284,-536,0,256,0,2,-280,-536,0,256,0,6:-289,-536,0,256,0,1,-285,-536,0,256,0,7,-281,-536,0,256,0,1,71,-760,-32,256,0,5:-271,-536,0,256,0,1:-418,-280,0,256,0,2,-414,-280,0,256,0,6,-278,-536,0,256,0,2,-230,-536,0,256,0,6,-214,-536,0,256,0,2:-427,-280,0,256,0,3,-419,-280,0,256,0,7,-415,-280,0,256,0,1,-287,-536,0,256,0,5,-279,-536,0,256,0,1,-231,-536,0,256,0,7,-219,-536,0,256,0,3,-215,-536,0,256,0,7:-426,-280,0,256,0,0,-286,-536,0,256,0,4,-218,-536,0,256,0,0:1916,0,0,0,0,0,-412,-280,0,256,0,6,-264,-536,0,256,0,0,-260,-536,0,256,0,6,-136,-536,0,256,0,0,-132,-536,0,256,0,6:-413,-280,0,256,0,1,-261,-536,0,256,0,7,-233,-536,0,256,0,3,-229,-536,0,256,0,5,-221,-536,0,256,0,3,-133,-536,0,256,0,7:-428,-280,0,256,0,2,-424,-280,0,256,0,6,-420,-280,0,256,0,2,-232,-536,0,256,0,4,-228,-536,0,256,0,0,-220,-536,0,256,0,4,-216,-536,0,256,0,2:1887,0,0,0,0,3,-429,-248,-32,256,0,7,-425,-280,0,256,0,1,-421,-280,0,256,0,7,-217,-536,0,256,0,1:1905,0,0,0,0,3,1913,0,0,0,0,7,1917,0,0,0,0,1,1925,0,0,0,0,7,-411,-280,0,256,0,1,-263,-536,0,256,0,5,-259,-536,0,256,0,1,-135,-536,0,256,0,5,-131,-536,0,256,0,1:1906,0,0,0,0,0,-262,-536,0,256,0,4,-234,-536,0,256,0,2,-226,-536,0,256,0,6,-222,-536,0,256,0,2,-134,-536,0,256,0,4:1897,0,0,0,0,3,-423,-280,0,256,0,5,-239,-536,0,256,0,3,-235,-536,0,256,0,7,-227,-536,0,256,0,1,-223,-536,0,256,0,7:1886,0,0,0,0,2,1890,0,0,0,0,6,1898,0,0,0,0,0,-434,-248,-32,256,0,6,-430,-248,-32,256,0,2,-422,-280,0,256,0,4,-238,-536,0,256,0,0",
   "-3,-2,-5,-1:-304,-536,0,256,0,2,-300,-536,0,256,0,6,-296,-536,0,256,0,2,104,-760,-32,256,0,4:-417,-248,-32,256,0,3,-209,-504,0,256,0,7,-301,-536,0,256,0,1,-297,-536,0,256,0,7:-416,-248,-32,256,0,0,-224,-504,0,256,0,6,-220,-504,0,256,0,2,-216,-504,0,256,0,6:-225,-504,0,256,0,1,-221,-504,0,256,0,7,-217,-504,0,256,0,1,135,-760,0,256,0,5:-407,-248,-32,256,0,3,-299,-536,0,256,0,5:-418,-248,-32,256,0,2,-414,-248,-32,256,0,6,-406,-248,-32,256,0,0,-214,-504,0,256,0,6,-210,-504,0,256,0,2,-298,-536,0,256,0,4:-427,-248,-32,256,0,3,-419,-248,-32,256,0,7,-415,-248,-32,256,0,1,-223,-504,0,256,0,5,-215,-504,0,256,0,1,-211,-504,0,256,0,7:-426,-248,-32,256,0,0,-222,-504,0,256,0,4:1888,0,0,0,0,0,-412,-248,-32,256,0,6,-408,-248,-32,256,0,2,-404,-248,-32,256,0,6:-413,-248,-32,256,0,1,-409,-248,-32,256,0,7,-405,-248,-32,256,0,1,-213,-504,0,256,0,5:-428,-248,-32,256,0,2,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-212,-504,0,256,0,4:1803,0,0,0,0,3,-365,-248,0,256,0,7,-425,-248,-32,256,0,1,-421,-248,-32,256,0,7:1821,0,0,0,0,3,1885,0,0,0,0,7,1889,0,0,0,0,1,-411,-248,-32,256,0,5,-403,-248,-32,256,0,1,-399,-248,-32,256,0,7:1822,0,0,0,0,0,-410,-248,-32,256,0,4:1813,0,0,0,0,3,-423,-248,-32,256,0,5:1802,0,0,0,0,2,1806,0,0,0,0,6,1814,0,0,0,0,0,-370,-248,0,256,0,6,-366,-248,0,256,0,2,-422,-248,-32,256,0,4",
   "-3,-1,-4,-2:-248,-504,0,256,0,2,-240,-504,0,256,0,6,-232,-504,0,256,0,2,136,-760,0,256,0,4:-249,-504,0,256,0,1,-245,-504,0,256,0,5,-241,-504,0,256,0,1,-233,-504,0,256,0,7:-288,-504,0,256,0,2,-284,-504,0,256,0,6,-256,-504,0,256,0,2,-244,-504,0,256,0,4,484,-1016,0,256,0,2:-397,-248,0,256,0,3,-289,-504,0,256,0,7,-285,-504,0,256,0,1,-257,-504,0,256,0,7,483,-1016,0,256,0,1:-375,-248,0,256,0,3,-239,-504,0,256,0,5,-235,-504,0,256,0,3:-374,-248,0,256,0,0,-282,-504,0,256,0,6,-238,-504,0,256,0,0,-234,-504,0,256,0,4:-283,-504,0,256,0,1:-398,-248,0,256,0,2,-394,-248,0,256,0,6,-290,-504,0,256,0,2,-270,-504,0,256,0,6,-258,-504,0,256,0,2:1804,0,0,0,0,0,-388,-248,0,256,0,6,-376,-248,0,256,0,2,-372,-248,0,256,0,6,-236,-504,0,256,0,2:1779,0,0,0,0,3,-389,-248,0,256,0,7,-385,-248,0,256,0,3,-377,-248,0,256,0,7,-373,-248,0,256,0,1,-281,-504,0,256,0,5,-237,-504,0,256,0,1:1780,0,0,0,0,0,-392,-248,0,256,0,6,-384,-248,0,256,0,0,-380,-248,0,256,0,6,-280,-504,0,256,0,0:-393,-248,0,256,0,1,-381,-248,0,256,0,7,-273,-504,0,256,0,3,-269,-504,0,256,0,5,-265,-504,0,256,0,3:1785,0,0,0,0,3,1801,0,0,0,0,7,1805,0,0,0,0,1,-387,-248,0,256,0,5,-371,-248,0,256,0,1,-367,-248,0,256,0,7:1778,0,0,0,0,2,1782,0,0,0,0,6,1786,0,0,0,0,0,1790,0,0,0,0,6,-390,-248,0,256,0,2,-386,-248,0,256,0,4,-378,-248,0,256,0,2:1745,0,0,0,0,3,1777,0,0,0,0,7,1781,0,0,0,0,1,1789,0,0,0,0,7,-391,-248,0,256,0,1,-383,-248,0,256,0,5,-379,-248,0,256,0,1,-279,-504,0,256,0,5,-275,-504,0,256,0,3:1746,0,0,0,0,0,-382,-248,0,256,0,4,-278,-504,0,256,0,0,-274,-504,0,256,0,4,-266,-504,0,256,0,2",
   "-3,0,-3,-3:-396,-248,0,256,0,0,-300,-504,0,256,0,6,-296,-504,0,256,0,2,-292,-504,0,256,0,6:-301,-504,0,256,0,1,-297,-504,0,256,0,7,-293,-504,0,256,0,1,91,-760,-32,256,0,5:-316,-504,0,256,0,2,-312,-504,0,256,0,6,-308,-504,0,256,0,2,92,-760,-32,256,0,4:-429,-248,-32,256,0,3,-317,-504,-32,256,0,7,-313,-504,0,256,0,1,-309,-504,0,256,0,7:-407,-248,0,256,0,3,-399,-248,0,256,0,7,-395,-248,0,256,0,1,-299,-504,0,256,0,5,-291,-504,0,256,0,1,-271,-504,0,256,0,7,-263,-504,0,256,0,3,-259,-504,0,256,0,7:-406,-248,0,256,0,0,-298,-504,0,256,0,4,-262,-504,0,256,0,0:-419,-248,-32,256,0,3,-311,-504,0,256,0,5:-430,-248,-32,256,0,2,-426,-248,-32,256,0,6,-418,-248,-32,256,0,0,-322,-504,-32,256,0,6,-318,-504,-32,256,0,2,-310,-504,0,256,0,4:-408,-248,0,256,0,2,-404,-248,0,256,0,6,-400,-248,0,256,0,2,-272,-504,0,256,0,4,-268,-504,0,256,0,0,-264,-504,0,256,0,4,-260,-504,0,256,0,2:1727,0,0,0,0,3,-409,-248,-32,256,0,7,-405,-248,0,256,0,1,-401,-248,0,256,0,7,-261,-504,0,256,0,1:1728,0,0,0,0,0,-424,-248,-32,256,0,6,-420,-248,-32,256,0,2,-416,-248,-32,256,0,6:-425,-248,-32,256,0,1,-421,-248,-32,256,0,7,-417,-248,-32,256,0,1,-321,-504,-32,256,0,5:1737,0,0,0,0,3,-403,-248,0,256,0,5,-267,-504,0,256,0,1:1726,0,0,0,0,2,1730,0,0,0,0,6,1738,0,0,0,0,0,-414,-248,-32,256,0,6,-410,-248,-32,256,0,2,-402,-248,0,256,0,4:1717,0,0,0,0,3,1725,0,0,0,0,7,1729,0,0,0,0,1,-423,-248,-32,256,0,5,-415,-248,-32,256,0,1,-411,-248,-32,256,0,7:1718,0,0,0,0,0,-422,-248,-32,256,0,4",
   "-3,1,-2,-4:-396,-248,-32,256,0,0,-300,-504,-32,256,0,6,-296,-504,-32,256,0,2,-292,-504,-32,256,0,6:-301,-504,-32,256,0,1,-297,-504,-32,256,0,7,-293,-504,-32,256,0,1,91,-760,-32,256,0,5:-316,-504,-32,256,0,2,-312,-504,-32,256,0,6,-308,-504,-32,256,0,2,92,-760,-32,256,0,4:-369,-216,0,256,0,3,-253,-472,0,256,0,7,-313,-504,-32,256,0,1,-309,-504,-32,256,0,7:-407,-248,-32,256,0,3,-399,-248,-32,256,0,7,-395,-248,-32,256,0,1,-299,-504,-32,256,0,5,-291,-504,-32,256,0,1,-287,-504,-32,256,0,7:-406,-248,-32,256,0,0,-298,-504,-32,256,0,4:1693,0,0,0,0,3,-311,-504,-32,256,0,5:1694,0,0,0,0,0,-382,-216,0,256,0,6,-370,-216,0,256,0,2,-366,-216,0,256,0,6,-254,-472,0,256,0,2,-310,-504,-32,256,0,4:-408,-248,-32,256,0,2,-404,-248,-32,256,0,6,-400,-248,-32,256,0,2,-288,-504,-32,256,0,4:-473,-216,0,256,0,3,-345,-216,0,256,0,7,-405,-248,-32,256,0,1,-401,-248,-32,256,0,7:1692,0,0,0,0,2,1696,0,0,0,0,6,-472,-216,0,256,0,0:1683,0,0,0,0,3,1691,0,0,0,0,7,1695,0,0,0,0,1,-381,-216,0,256,0,5,-373,-216,0,256,0,3,-365,-216,0,256,0,5:1093,0,0,0,0,3,-403,-248,-32,256,0,5:1094,0,0,0,0,0,1698,0,0,0,0,6,-474,-216,0,256,0,2,-470,-216,0,256,0,6,-346,-216,0,256,0,2,-402,-248,-32,256,0,4:1697,0,0,0,0,1,-475,-216,0,256,0,7,-471,-216,0,256,0,1,-347,-216,0,256,0,7:1682,0,0,0,0,2,1686,0,0,0,0,6,1690,0,0,0,0,2,-378,-216,0,256,0,6,-374,-216,0,256,0,2,-362,-216,0,256,0,6",
   "-3,2,-1,-5:-388,-216,0,256,0,2,-384,-216,0,256,0,6,-368,-216,0,256,0,0:-397,-216,0,256,0,3,-389,-216,0,256,0,7,-385,-216,0,256,0,1,-269,-472,0,256,0,5,-5,-728,0,256,0,3,3,-728,0,256,0,5:-396,-216,0,256,0,0,-296,-472,0,256,0,6,-268,-472,0,256,0,0,-4,-728,0,256,0,4,4,-728,0,256,0,0,112,-728,0,256,0,6,124,-728,0,256,0,2:-301,-472,0,256,0,3,-297,-472,0,256,0,7,-293,-472,0,256,0,3,-281,-472,0,256,0,5,-17,-728,0,256,0,3,95,-728,0,256,0,5,111,-728,0,256,0,1,123,-728,0,256,0,7:-383,-216,0,256,0,1,-371,-216,0,256,0,7,-367,-216,0,256,0,1,-255,-472,0,256,0,7:-398,-216,0,256,0,2,-394,-216,0,256,0,6,-390,-216,0,256,0,2,-266,-472,0,256,0,6,-6,-728,0,256,0,2,6,-728,0,256,0,6:-403,-216,0,256,0,3,-399,-216,0,256,0,7,-395,-216,0,256,0,1,-391,-216,0,256,0,7,-303,-472,0,256,0,3,-295,-472,0,256,0,5,-267,-472,0,256,0,1,-7,-728,0,256,0,7,5,-728,0,256,0,1,113,-728,0,256,0,5,121,-728,0,256,0,3:-402,-216,0,256,0,0,-302,-472,0,256,0,4,-298,-472,0,256,0,2,-294,-472,0,256,0,4,-18,-728,0,256,0,2,-14,-728,0,256,0,6,114,-728,0,256,0,0,122,-728,0,256,0,4:1684,0,0,0,0,0,-408,-216,0,256,0,6,-380,-216,0,256,0,0,-372,-216,0,256,0,4,-364,-216,0,256,0,0,-264,-472,0,256,0,6,-256,-472,0,256,0,2,8,-728,0,256,0,6:-413,-216,0,256,0,3,-409,-216,0,256,0,7,-405,-216,0,256,0,3,-393,-216,0,256,0,5,-265,-472,0,256,0,1,-257,-472,0,256,0,7,7,-728,0,256,0,1:-412,-216,0,256,0,0,-404,-216,0,256,0,4,-400,-216,0,256,0,2,-392,-216,0,256,0,4,-304,-472,0,256,0,2,-12,-728,0,256,0,6,-8,-728,0,256,0,2,116,-728,0,256,0,6,120,-728,0,256,0,2:-401,-216,0,256,0,1,-305,-472,0,256,0,7,-13,-728,0,256,0,1,-9,-728,0,256,0,7,115,-728,0,256,0,1,119,-728,0,256,0,7:1677,0,0,0,0,3,1681,0,0,0,0,7,1685,0,0,0,0,1,1689,0,0,0,0,7,-415,-216,0,256,0,3,-407,-216,0,256,0,5,-379,-216,0,256,0,1,-375,-216,0,256,0,7,-363,-216,0,256,0,1,-263,-472,0,256,0,5,-259,-472,0,256,0,3,9,-728,0,256,0,5:1678,0,0,0,0,0,-414,-216,0,256,0,4,-410,-216,0,256,0,2,-406,-216,0,256,0,4,-262,-472,0,256,0,0,-258,-472,0,256,0,4,10,-728,0,256,0,0,26,-728,0,256,0,6:-411,-216,0,256,0,1,-11,-728,0,256,0,5,17,-728,0,256,0,3,25,-728,0,256,0,7,29,-728,0,256,0,3,117,-728,0,256,0,5:-306,-472,0,256,0,2,-10,-728,0,256,0,4,18,-728,0,256,0,0,22,-728,0,256,0,6,30,-728,0,256,0,0,118,-728,0,256,0,4",
   "-3,3,0,-5:-300,-472,0,256,0,0,-292,-472,0,256,0,4,-288,-472,0,256,0,2,-280,-472,0,256,0,4,-16,-728,0,256,0,0,48,-728,0,256,0,6,56,-728,0,256,0,2,96,-728,0,256,0,4,468,-984,0,256,0,2:-289,-472,0,256,0,1,47,-728,0,256,0,7,51,-728,0,256,0,3,55,-728,0,256,0,7,467,-984,0,256,0,1,995,-1240,0,256,0,5,999,-1240,0,256,0,3,1011,-1240,0,256,0,5:52,-728,0,256,0,0,412,-984,0,256,0,6,996,-1240,0,256,0,0,1000,-1240,0,256,0,4,1008,-1240,0,256,0,2,1012,-1240,0,256,0,4:407,-984,0,256,0,3,411,-984,0,256,0,7,415,-984,0,256,0,3,1003,-1240,0,256,0,5,1007,-1240,0,256,0,1,1015,-1240,0,256,0,5,1019,-1240,0,256,0,3:-299,-472,0,256,0,1,-19,-728,0,256,0,7,-15,-728,0,256,0,1,49,-728,0,256,0,5:46,-728,0,256,0,2,50,-728,0,256,0,4,54,-728,0,256,0,2,402,-32,952,0,256,6,998,-1240,0,256,0,2:41,-728,0,256,0,3,45,-728,0,256,0,7,53,-728,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-984,0,256,0,5,997,-1240,0,256,0,1:42,-728,0,256,0,0,406,-32,952,0,256,4,410,-984,0,256,0,2,414,-984,0,256,0,4,1018,-1240,0,256,0,2:-20,-728,0,256,0,2:-25,-728,0,256,0,3,-21,-728,0,256,0,7,39,-728,0,256,0,3,403,-32,952,0,256,5:-24,-728,0,256,0,0,40,-728,0,256,0,4,44,-728,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:43,-728,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-472,0,256,0,3,-307,-472,0,256,0,7,-27,-728,0,256,0,3,21,-728,0,256,0,7,37,-728,0,256,0,3:-310,-472,0,256,0,0,-26,-728,0,256,0,4,-22,-728,0,256,0,2,38,-728,0,256,0,4:-23,-728,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,4,1,-5:408,-984,0,256,0,0,416,-984,0,256,0,4,420,-984,0,256,0,2,948,-1240,0,256,0,6,956,-1240,0,256,0,2,1004,-1240,0,256,0,4,1016,-1240,0,256,0,0,1020,-1240,0,256,0,4:419,-984,0,256,0,1,947,-1240,0,256,0,7,951,-1240,0,256,0,3,955,-1240,0,256,0,7:952,-1240,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:409,-984,0,256,0,1,949,-1240,0,256,0,5,1017,-1240,0,256,0,1:946,-1240,0,256,0,2,950,-1240,0,256,0,4,954,-1240,0,256,0,2,402,-32,952,0,256,6:941,-1240,0,256,0,3,945,-1240,0,256,0,7,953,-1240,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:942,-1240,0,256,0,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,936,-1240,0,256,0,6:931,-1240,0,256,0,3,935,-1240,0,256,0,7,939,-1240,0,256,0,3,403,-32,952,0,256,5:932,-1240,0,256,0,0,940,-1240,0,256,0,4,944,-1240,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:943,-1240,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,937,-1240,0,256,0,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,934,-1240,0,256,0,2,938,-1240,0,256,0,4:933,-1240,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,5,2,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,5,3,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,5,4,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-3,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,-5,-5,5:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-509,0,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-508,0,200,0,256,0,-504,0,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-505,0,200,0,256,7:-499,0,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-510,0,200,0,256,2,-502,0,200,0,256,6,-498,0,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-511,0,200,0,256,1,-507,0,200,0,256,5,-503,0,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-506,0,200,0,256,4",
   "-2,-5,-5,4:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-509,0,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-508,0,200,0,256,0,-504,0,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-505,0,200,0,256,7:-499,0,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-510,0,200,0,256,2,-502,0,200,0,256,6,-498,0,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-511,0,200,0,256,1,-507,0,200,0,256,5,-503,0,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-506,0,200,0,256,4",
   "-2,-5,-5,3:-468,32,200,0,256,2,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:-469,32,200,0,256,1,-465,32,200,0,256,5,-457,32,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-461,32,-56,0,256,7:-464,32,200,0,256,0,-460,32,200,0,256,6,-456,32,200,0,256,0,-472,32,-56,0,256,4:-265,32,456,0,256,3,-461,32,200,0,256,7:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:-458,32,200,0,256,2,-462,32,-56,0,256,4:-255,32,456,0,256,3,-463,32,200,0,256,5,-459,32,200,0,256,1,-455,32,200,0,256,5:-266,32,456,0,256,2,-258,32,456,0,256,6,-254,32,456,0,256,0,-462,32,200,0,256,4,-454,32,200,0,256,0,-450,32,200,0,256,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-509,0,200,0,256,3,-449,32,-56,0,256,7:-256,32,456,0,256,2,-448,32,200,0,256,6,-508,0,200,0,256,0,-504,0,200,0,256,6:-257,32,456,0,256,1,-253,32,456,0,256,5,-245,32,456,0,256,3,-453,32,200,0,256,5,-449,32,200,0,256,1,-505,0,200,0,256,7:-499,0,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-510,0,200,0,256,2,-502,0,200,0,256,6,-498,0,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-511,0,200,0,256,1,-507,0,200,0,256,5,-503,0,200,0,256,1,-439,32,-56,0,256,7:-246,32,456,0,256,2,-506,0,200,0,256,4",
   "-2,-4,-5,2:540,-1048,0,256,0,2,668,-1048,0,256,0,6,-464,32,-56,0,256,0,-460,32,-56,0,256,6:1931,0,0,0,0,3,159,-792,0,256,0,5,539,-1048,0,256,0,1,543,-1048,0,256,0,5,667,-1048,0,256,0,1,-461,32,-56,0,256,7:1920,0,0,0,0,2,1928,0,0,0,0,6,1932,0,0,0,0,0,160,-792,0,256,0,4,536,-1048,0,256,0,2,544,-1048,0,256,0,4:1919,0,0,0,0,1,1923,0,0,0,0,5,1927,0,0,0,0,1,163,-792,0,256,0,5,535,-1048,0,256,0,1,547,-1048,0,256,0,5:-467,32,-56,0,256,1,-463,32,-56,0,256,5,-459,32,-56,0,256,1,-395,32,-312,0,256,7:1930,0,0,0,0,2,-462,32,-56,0,256,4:1929,0,0,0,0,1,1933,0,0,0,0,5,1949,0,0,0,0,3:1934,0,0,0,0,0,1946,0,0,0,0,6,1950,0,0,0,0,0,174,-792,0,256,0,6:-452,32,-56,0,256,0,-448,32,-56,0,256,6,-444,32,-56,0,256,0,-396,32,-312,0,256,4:-509,0,200,0,256,3,-449,32,-56,0,256,7:1948,0,0,0,0,2,176,-792,0,256,0,6,-508,0,200,0,256,0,-504,0,200,0,256,6:1227,0,0,0,0,3,1935,0,0,0,0,5,1947,0,0,0,0,1,1951,0,0,0,0,5,175,-792,0,256,0,1,-505,0,200,0,256,7:-499,0,200,0,256,3,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-443,32,-56,0,256,5:-510,0,200,0,256,2,-502,0,200,0,256,6,-498,0,200,0,256,0,-450,32,-56,0,256,4,-442,32,-56,0,256,0,-438,32,-56,0,256,6:-511,0,200,0,256,1,-507,0,200,0,256,5,-503,0,200,0,256,1,-439,32,-56,0,256,7:1226,0,0,0,0,2,-506,0,200,0,256,4",
   "-2,-3,-5,1:1904,0,0,0,0,2,1908,0,0,0,0,6,1912,0,0,0,0,2,1924,0,0,0,0,4,164,-792,0,256,0,0,172,-792,0,256,0,6,548,-1048,0,256,0,0:1211,0,0,0,0,3,1903,0,0,0,0,7,1907,0,0,0,0,1,1911,0,0,0,0,7,167,-792,0,256,0,3,171,-792,0,256,0,7,551,-1048,0,256,0,3,567,-1048,0,256,0,5:1212,0,0,0,0,0,1892,0,0,0,0,6,1896,0,0,0,0,2,1900,0,0,0,0,6,168,-792,0,256,0,0,552,-1048,0,256,0,4,556,-1048,0,256,0,2,568,-1048,0,256,0,4:1891,0,0,0,0,1,1895,0,0,0,0,7,1899,0,0,0,0,1,71,-760,-32,256,0,5,555,-1048,0,256,0,1:1217,0,0,0,0,3,1909,0,0,0,0,5,1937,0,0,0,0,3,1945,0,0,0,0,7,1953,0,0,0,0,3,165,-792,0,256,0,5,173,-792,0,256,0,1,549,-1048,0,256,0,5:1210,0,0,0,0,2,1214,0,0,0,0,6,1218,0,0,0,0,0,1222,0,0,0,0,6,1902,0,0,0,0,2,1910,0,0,0,0,4,1938,0,0,0,0,0,1942,0,0,0,0,6,1954,0,0,0,0,0,166,-792,0,256,0,4,170,-792,0,256,0,2,550,-1048,0,256,0,4:1201,0,0,0,0,3,1209,0,0,0,0,7,1213,0,0,0,0,1,1221,0,0,0,0,7,1829,0,0,0,0,3,1893,0,0,0,0,5,1901,0,0,0,0,1,1941,0,0,0,0,7,169,-792,0,256,0,1:1202,0,0,0,0,0,1826,0,0,0,0,6,1830,0,0,0,0,0,1894,0,0,0,0,4:1216,0,0,0,0,2,1224,0,0,0,0,6,1228,0,0,0,0,0,1936,0,0,0,0,4,1944,0,0,0,0,2,1952,0,0,0,0,4:1215,0,0,0,0,1,1219,0,0,0,0,5,1223,0,0,0,0,1,1939,0,0,0,0,5,1943,0,0,0,0,1,1955,0,0,0,0,5:1200,0,0,0,0,2,1204,0,0,0,0,6,1208,0,0,0,0,2,1220,0,0,0,0,4,1828,0,0,0,0,2,1940,0,0,0,0,4,1956,0,0,0,0,0,1968,0,0,0,0,6:639,0,0,0,0,3,1199,0,0,0,0,7,1203,0,0,0,0,1,1207,0,0,0,0,7,1827,0,0,0,0,1,1831,0,0,0,0,5,1959,0,0,0,0,3,1967,0,0,0,0,7:1225,0,0,0,0,1,1229,0,0,0,0,5,1845,0,0,0,0,3:1230,0,0,0,0,0,1842,0,0,0,0,6,1846,0,0,0,0,0,1970,0,0,0,0,6:645,0,0,0,0,3,1205,0,0,0,0,5,1233,0,0,0,0,3,1841,0,0,0,0,7,1849,0,0,0,0,3,1957,0,0,0,0,5,1969,0,0,0,0,1:638,0,0,0,0,2,642,0,0,0,0,6,646,0,0,0,0,0,650,0,0,0,0,6,1198,0,0,0,0,2,1206,0,0,0,0,4,1234,0,0,0,0,0,1838,0,0,0,0,6,1850,0,0,0,0,0,1958,0,0,0,0,4,1966,0,0,0,0,2",
   "-2,-2,-4,0:1820,0,0,0,0,2,1824,0,0,0,0,6,1884,0,0,0,0,2,104,-760,-32,256,0,4:1191,0,0,0,0,3,1819,0,0,0,0,7,1823,0,0,0,0,1,1883,0,0,0,0,7:1192,0,0,0,0,0,1808,0,0,0,0,6,1812,0,0,0,0,2,1816,0,0,0,0,6:1807,0,0,0,0,1,1811,0,0,0,0,7,1815,0,0,0,0,1,135,-760,0,256,0,5:1825,0,0,0,0,1:1190,0,0,0,0,2,1194,0,0,0,0,6,1818,0,0,0,0,2,1866,0,0,0,0,6,1882,0,0,0,0,2:1181,0,0,0,0,3,1189,0,0,0,0,7,1193,0,0,0,0,1,1809,0,0,0,0,5,1817,0,0,0,0,1,1865,0,0,0,0,7,1877,0,0,0,0,3,1881,0,0,0,0,7:1182,0,0,0,0,0,1810,0,0,0,0,4,1878,0,0,0,0,0:640,0,0,0,0,0,1196,0,0,0,0,6,1832,0,0,0,0,0,1836,0,0,0,0,6,1960,0,0,0,0,0,1964,0,0,0,0,6:1195,0,0,0,0,1,1835,0,0,0,0,7,1863,0,0,0,0,3,1867,0,0,0,0,5,1875,0,0,0,0,3,1963,0,0,0,0,7:1180,0,0,0,0,2,1184,0,0,0,0,6,1188,0,0,0,0,2,1864,0,0,0,0,4,1868,0,0,0,0,0,1876,0,0,0,0,4,1880,0,0,0,0,2:611,0,0,0,0,3,1179,0,0,0,0,7,1183,0,0,0,0,1,1187,0,0,0,0,7,1879,0,0,0,0,1:629,0,0,0,0,3,637,0,0,0,0,7,641,0,0,0,0,1,649,0,0,0,0,7,1197,0,0,0,0,1,1833,0,0,0,0,5,1837,0,0,0,0,1,1961,0,0,0,0,5,1965,0,0,0,0,1:630,0,0,0,0,0,1834,0,0,0,0,4,1862,0,0,0,0,2,1870,0,0,0,0,6,1874,0,0,0,0,2,1962,0,0,0,0,4:621,0,0,0,0,3,1185,0,0,0,0,5,1857,0,0,0,0,3,1861,0,0,0,0,7,1869,0,0,0,0,1,1873,0,0,0,0,7:610,0,0,0,0,2,614,0,0,0,0,6,622,0,0,0,0,0,1174,0,0,0,0,6,1178,0,0,0,0,2,1186,0,0,0,0,4,1858,0,0,0,0,0",
   "-2,-1,-3,-1:1784,0,0,0,0,2,1792,0,0,0,0,6,1800,0,0,0,0,2,136,-760,0,256,0,4:1783,0,0,0,0,1,1787,0,0,0,0,5,1791,0,0,0,0,1,1799,0,0,0,0,7:1744,0,0,0,0,2,1748,0,0,0,0,6,1776,0,0,0,0,2,1788,0,0,0,0,4,484,-1016,0,256,0,2:1147,0,0,0,0,3,1743,0,0,0,0,7,1747,0,0,0,0,1,1775,0,0,0,0,7,483,-1016,0,256,0,1:1169,0,0,0,0,3,1793,0,0,0,0,5,1797,0,0,0,0,3:1170,0,0,0,0,0,1750,0,0,0,0,6,1794,0,0,0,0,0,1798,0,0,0,0,4:1749,0,0,0,0,1:1146,0,0,0,0,2,1150,0,0,0,0,6,1742,0,0,0,0,2,1762,0,0,0,0,6,1774,0,0,0,0,2:612,0,0,0,0,0,1156,0,0,0,0,6,1168,0,0,0,0,2,1172,0,0,0,0,6,1796,0,0,0,0,2:575,0,0,0,0,3,1155,0,0,0,0,7,1159,0,0,0,0,3,1167,0,0,0,0,7,1171,0,0,0,0,1,1751,0,0,0,0,5,1795,0,0,0,0,1:576,0,0,0,0,0,1152,0,0,0,0,6,1160,0,0,0,0,0,1164,0,0,0,0,6,1752,0,0,0,0,0:1151,0,0,0,0,1,1163,0,0,0,0,7,1759,0,0,0,0,3,1763,0,0,0,0,5,1767,0,0,0,0,3:581,0,0,0,0,3,609,0,0,0,0,7,613,0,0,0,0,1,1157,0,0,0,0,5,1173,0,0,0,0,1,1177,0,0,0,0,7:574,0,0,0,0,2,578,0,0,0,0,6,582,0,0,0,0,0,586,0,0,0,0,6,1154,0,0,0,0,2,1158,0,0,0,0,4,1166,0,0,0,0,2:565,0,0,0,0,3,573,0,0,0,0,7,577,0,0,0,0,1,585,0,0,0,0,7,1153,0,0,0,0,1,1161,0,0,0,0,5,1165,0,0,0,0,1,1753,0,0,0,0,5,1757,0,0,0,0,3:566,0,0,0,0,0,1162,0,0,0,0,4,1754,0,0,0,0,0,1758,0,0,0,0,4,1766,0,0,0,0,2",
   "-2,0,-2,-2:1148,0,0,0,0,0,1732,0,0,0,0,6,1736,0,0,0,0,2,1740,0,0,0,0,6:1731,0,0,0,0,1,1735,0,0,0,0,7,1739,0,0,0,0,1,91,-760,-32,256,0,5:1716,0,0,0,0,2,1720,0,0,0,0,6,1724,0,0,0,0,2,92,-760,-32,256,0,4:1111,0,0,0,0,3,1715,0,0,0,0,7,1719,0,0,0,0,1,1723,0,0,0,0,7:1137,0,0,0,0,3,1145,0,0,0,0,7,1149,0,0,0,0,1,1733,0,0,0,0,5,1741,0,0,0,0,1,1761,0,0,0,0,7,1769,0,0,0,0,3,1773,0,0,0,0,7:1138,0,0,0,0,0,1734,0,0,0,0,4,1770,0,0,0,0,0:541,0,0,0,0,3,1721,0,0,0,0,5:542,0,0,0,0,0,1098,0,0,0,0,6,1110,0,0,0,0,2,1114,0,0,0,0,6,1714,0,0,0,0,2,1722,0,0,0,0,4:1136,0,0,0,0,2,1140,0,0,0,0,6,1144,0,0,0,0,2,1760,0,0,0,0,4,1764,0,0,0,0,0,1768,0,0,0,0,4,1772,0,0,0,0,2:1007,0,0,0,0,3,1135,0,0,0,0,7,1139,0,0,0,0,1,1143,0,0,0,0,7,1771,0,0,0,0,1:540,0,0,0,0,2,544,0,0,0,0,6,1008,0,0,0,0,0:531,0,0,0,0,3,539,0,0,0,0,7,543,0,0,0,0,1,1099,0,0,0,0,5,1107,0,0,0,0,3,1115,0,0,0,0,5:157,0,0,0,0,3,1141,0,0,0,0,5,1765,0,0,0,0,1:158,0,0,0,0,0,546,0,0,0,0,6,1006,0,0,0,0,2,1010,0,0,0,0,6,1134,0,0,0,0,2,1142,0,0,0,0,4:545,0,0,0,0,1,1005,0,0,0,0,7,1009,0,0,0,0,1,1133,0,0,0,0,7:530,0,0,0,0,2,534,0,0,0,0,6,538,0,0,0,0,2,1102,0,0,0,0,6,1106,0,0,0,0,2,1118,0,0,0,0,6",
   "-2,1,-1,-3:1092,0,0,0,0,2,1096,0,0,0,0,6,1112,0,0,0,0,0:1083,0,0,0,0,3,1091,0,0,0,0,7,1095,0,0,0,0,1,1699,0,0,0,0,5,-5,-728,0,256,0,3,3,-728,0,256,0,5:1084,0,0,0,0,0,1672,0,0,0,0,6,1700,0,0,0,0,0,-4,-728,0,256,0,4,4,-728,0,256,0,0,112,-728,0,256,0,6,124,-728,0,256,0,2:1667,0,0,0,0,3,1671,0,0,0,0,7,1675,0,0,0,0,3,1687,0,0,0,0,5,-17,-728,0,256,0,3,95,-728,0,256,0,5,111,-728,0,256,0,1,123,-728,0,256,0,7:1097,0,0,0,0,1,1109,0,0,0,0,7,1113,0,0,0,0,1,1713,0,0,0,0,7:1082,0,0,0,0,2,1086,0,0,0,0,6,1090,0,0,0,0,2,1702,0,0,0,0,6,-6,-728,0,256,0,2,6,-728,0,256,0,6:1077,0,0,0,0,3,1081,0,0,0,0,7,1085,0,0,0,0,1,1089,0,0,0,0,7,1665,0,0,0,0,3,1673,0,0,0,0,5,1701,0,0,0,0,1,-7,-728,0,256,0,7,5,-728,0,256,0,1,113,-728,0,256,0,5,121,-728,0,256,0,3:1078,0,0,0,0,0,1666,0,0,0,0,4,1670,0,0,0,0,2,1674,0,0,0,0,4,-18,-728,0,256,0,2,-14,-728,0,256,0,6,114,-728,0,256,0,0,122,-728,0,256,0,4:532,0,0,0,0,0,1072,0,0,0,0,6,1100,0,0,0,0,0,1108,0,0,0,0,4,1116,0,0,0,0,0,1704,0,0,0,0,6,1712,0,0,0,0,2,8,-728,0,256,0,6:1067,0,0,0,0,3,1071,0,0,0,0,7,1075,0,0,0,0,3,1087,0,0,0,0,5,1703,0,0,0,0,1,1711,0,0,0,0,7,7,-728,0,256,0,1:1068,0,0,0,0,0,1076,0,0,0,0,4,1080,0,0,0,0,2,1088,0,0,0,0,4,1664,0,0,0,0,2,-12,-728,0,256,0,6,-8,-728,0,256,0,2,116,-728,0,256,0,6,120,-728,0,256,0,2:1079,0,0,0,0,1,1663,0,0,0,0,7,-13,-728,0,256,0,1,-9,-728,0,256,0,7,115,-728,0,256,0,1,119,-728,0,256,0,7:525,0,0,0,0,3,529,0,0,0,0,7,533,0,0,0,0,1,537,0,0,0,0,7,1065,0,0,0,0,3,1073,0,0,0,0,5,1101,0,0,0,0,1,1105,0,0,0,0,7,1117,0,0,0,0,1,1705,0,0,0,0,5,1709,0,0,0,0,3,9,-728,0,256,0,5:526,0,0,0,0,0,1066,0,0,0,0,4,1070,0,0,0,0,2,1074,0,0,0,0,4,1706,0,0,0,0,0,1710,0,0,0,0,4,10,-728,0,256,0,0,26,-728,0,256,0,6:1069,0,0,0,0,1,-11,-728,0,256,0,5,17,-728,0,256,0,3,25,-728,0,256,0,7,29,-728,0,256,0,3,117,-728,0,256,0,5:1662,0,0,0,0,2,-10,-728,0,256,0,4,18,-728,0,256,0,0,22,-728,0,256,0,6,30,-728,0,256,0,0,118,-728,0,256,0,4",
   "-2,2,0,-4:1668,0,0,0,0,0,1676,0,0,0,0,4,1680,0,0,0,0,2,1688,0,0,0,0,4,-16,-728,0,256,0,0,48,-728,0,256,0,6,56,-728,0,256,0,2,96,-728,0,256,0,4,468,-984,0,256,0,2:1679,0,0,0,0,1,47,-728,0,256,0,7,51,-728,0,256,0,3,55,-728,0,256,0,7,467,-984,0,256,0,1,995,-1240,0,256,0,5,999,-1240,0,256,0,3,1011,-1240,0,256,0,5:52,-728,0,256,0,0,412,-984,0,256,0,6,996,-1240,0,256,0,0,1000,-1240,0,256,0,4,1008,-1240,0,256,0,2,1012,-1240,0,256,0,4:407,-984,0,256,0,3,411,-984,0,256,0,7,415,-984,0,256,0,3,1003,-1240,0,256,0,5,1007,-1240,0,256,0,1,1015,-1240,0,256,0,5,1019,-1240,0,256,0,3:1669,0,0,0,0,1,-19,-728,0,256,0,7,-15,-728,0,256,0,1,49,-728,0,256,0,5:46,-728,0,256,0,2,50,-728,0,256,0,4,54,-728,0,256,0,2,402,-32,952,0,256,6,998,-1240,0,256,0,2:41,-728,0,256,0,3,45,-728,0,256,0,7,53,-728,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-984,0,256,0,5,997,-1240,0,256,0,1:42,-728,0,256,0,0,406,-32,952,0,256,4,410,-984,0,256,0,2,414,-984,0,256,0,4,1018,-1240,0,256,0,2:-20,-728,0,256,0,2:-25,-728,0,256,0,3,-21,-728,0,256,0,7,39,-728,0,256,0,3,403,-32,952,0,256,5:-24,-728,0,256,0,0,40,-728,0,256,0,4,44,-728,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:43,-728,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:1657,0,0,0,0,3,1661,0,0,0,0,7,-27,-728,0,256,0,3,21,-728,0,256,0,7,37,-728,0,256,0,3:1658,0,0,0,0,0,-26,-728,0,256,0,4,-22,-728,0,256,0,2,38,-728,0,256,0,4:-23,-728,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,3,1,-5:408,-984,0,256,0,0,416,-984,0,256,0,4,420,-984,0,256,0,2,948,-1240,0,256,0,6,956,-1240,0,256,0,2,1004,-1240,0,256,0,4,1016,-1240,0,256,0,0,1020,-1240,0,256,0,4:419,-984,0,256,0,1,947,-1240,0,256,0,7,951,-1240,0,256,0,3,955,-1240,0,256,0,7:952,-1240,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:409,-984,0,256,0,1,949,-1240,0,256,0,5,1017,-1240,0,256,0,1:946,-1240,0,256,0,2,950,-1240,0,256,0,4,954,-1240,0,256,0,2,402,-32,952,0,256,6:941,-1240,0,256,0,3,945,-1240,0,256,0,7,953,-1240,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:942,-1240,0,256,0,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,936,-1240,0,256,0,6:931,-1240,0,256,0,3,935,-1240,0,256,0,7,939,-1240,0,256,0,3,403,-32,952,0,256,5:932,-1240,0,256,0,0,940,-1240,0,256,0,4,944,-1240,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:943,-1240,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,937,-1240,0,256,0,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,934,-1240,0,256,0,2,938,-1240,0,256,0,4:933,-1240,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,4,2,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,5,3,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,5,4,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-2,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-1,-5,-5,5:-500,0,200,0,256,2,-468,32,-56,0,256,6,-496,0,-56,0,256,0,-492,0,-56,0,256,6,-400,0,-312,0,256,0:-501,0,200,0,256,1,-497,0,200,0,256,5,-489,0,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-493,0,-56,0,256,7:-496,0,200,0,256,0,-492,0,200,0,256,6,-488,0,200,0,256,0,-472,32,-56,0,256,4:-297,0,456,0,256,3,-493,0,200,0,256,7,-457,0,200,0,256,3:-499,0,-56,0,256,1,-495,0,-56,0,256,5,-491,0,-56,0,256,1,-411,0,-312,0,256,7,-407,0,-312,0,256,3,-403,0,-312,0,256,7,-399,0,-312,0,256,1:-490,0,200,0,256,2,-494,0,-56,0,256,4,-406,0,-312,0,256,0:-287,0,456,0,256,3,-495,0,200,0,256,5,-491,0,200,0,256,1,-487,0,200,0,256,5:-298,0,456,0,256,2,-290,0,456,0,256,6,-286,0,456,0,256,0,-494,0,200,0,256,4,-486,0,200,0,256,0,-466,0,200,0,256,6,-458,0,200,0,256,2,-454,0,200,0,256,6:-484,0,-56,0,256,0,-472,0,-56,0,256,6,-412,0,-312,0,256,2,-408,0,-312,0,256,4,-404,0,-312,0,256,2:-481,0,200,0,256,3,-473,0,-56,0,256,7,-417,0,-312,0,256,3,-413,0,-312,0,256,7,-405,0,-312,0,256,1:-288,0,456,0,256,2,-484,0,200,0,256,6,-480,0,200,0,256,0,-452,0,200,0,256,6,-416,0,-312,0,256,0:-289,0,456,0,256,1,-285,0,456,0,256,5,-485,0,200,0,256,1,-465,0,200,0,256,5,-453,0,200,0,256,1:-447,0,200,0,256,3,-483,0,-56,0,256,5,-475,0,-56,0,256,3,-471,0,-56,0,256,5,-419,0,-312,0,256,3:-482,0,200,0,256,2,-450,0,200,0,256,6,-446,0,200,0,256,0,-438,0,200,0,256,6,-482,0,-56,0,256,0,-474,0,-56,0,256,4,-470,0,-56,0,256,0,-418,0,-312,0,256,4,-414,0,-312,0,256,2:-483,0,200,0,256,1,-479,0,200,0,256,5,-451,0,200,0,256,1,-439,0,200,0,256,7,-415,0,-312,0,256,1:-478,0,200,0,256,0",
   "-1,-5,-5,4:-500,0,200,0,256,2,-468,32,-56,0,256,6,-496,0,-56,0,256,0,-492,0,-56,0,256,6,-400,0,-312,0,256,0:-501,0,200,0,256,1,-497,0,200,0,256,5,-489,0,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-493,0,-56,0,256,7:-496,0,200,0,256,0,-492,0,200,0,256,6,-488,0,200,0,256,0,-472,32,-56,0,256,4:-297,0,456,0,256,3,-493,0,200,0,256,7,-457,0,200,0,256,3:-499,0,-56,0,256,1,-495,0,-56,0,256,5,-491,0,-56,0,256,1,-411,0,-312,0,256,7,-407,0,-312,0,256,3,-403,0,-312,0,256,7,-399,0,-312,0,256,1:-490,0,200,0,256,2,-494,0,-56,0,256,4,-406,0,-312,0,256,0:-287,0,456,0,256,3,-495,0,200,0,256,5,-491,0,200,0,256,1,-487,0,200,0,256,5:-298,0,456,0,256,2,-290,0,456,0,256,6,-286,0,456,0,256,0,-494,0,200,0,256,4,-486,0,200,0,256,0,-466,0,200,0,256,6,-458,0,200,0,256,2,-454,0,200,0,256,6:-484,0,-56,0,256,0,-472,0,-56,0,256,6,-412,0,-312,0,256,2,-408,0,-312,0,256,4,-404,0,-312,0,256,2:-481,0,200,0,256,3,-473,0,-56,0,256,7,-417,0,-312,0,256,3,-413,0,-312,0,256,7,-405,0,-312,0,256,1:-288,0,456,0,256,2,-484,0,200,0,256,6,-480,0,200,0,256,0,-452,0,200,0,256,6,-416,0,-312,0,256,0:-289,0,456,0,256,1,-285,0,456,0,256,5,-485,0,200,0,256,1,-465,0,200,0,256,5,-453,0,200,0,256,1:-447,0,200,0,256,3,-483,0,-56,0,256,5,-475,0,-56,0,256,3,-471,0,-56,0,256,5,-419,0,-312,0,256,3:-482,0,200,0,256,2,-450,0,200,0,256,6,-446,0,200,0,256,0,-438,0,200,0,256,6,-482,0,-56,0,256,0,-474,0,-56,0,256,4,-470,0,-56,0,256,0,-418,0,-312,0,256,4,-414,0,-312,0,256,2:-483,0,200,0,256,1,-479,0,200,0,256,5,-451,0,200,0,256,1,-439,0,200,0,256,7,-415,0,-312,0,256,1:-478,0,200,0,256,0",
   "-1,-4,-5,3:-500,0,200,0,256,2,-468,32,-56,0,256,6,-496,0,-56,0,256,0,-492,0,-56,0,256,6,-400,0,-312,0,256,0:-501,0,200,0,256,1,-497,0,200,0,256,5,-489,0,200,0,256,3,-473,32,-56,0,256,5,-469,32,-56,0,256,1,-493,0,-56,0,256,7:-496,0,200,0,256,0,-492,0,200,0,256,6,-488,0,200,0,256,0,-472,32,-56,0,256,4:1975,0,0,0,0,3,-493,0,200,0,256,7,-457,0,200,0,256,3:-499,0,-56,0,256,1,-495,0,-56,0,256,5,-491,0,-56,0,256,1,-411,0,-312,0,256,7,-407,0,-312,0,256,3,-403,0,-312,0,256,7,-399,0,-312,0,256,1:-490,0,200,0,256,2,-494,0,-56,0,256,4,-406,0,-312,0,256,0:1985,0,0,0,0,3,-495,0,200,0,256,5,-491,0,200,0,256,1,-487,0,200,0,256,5:1974,0,0,0,0,2,1982,0,0,0,0,6,1986,0,0,0,0,0,-494,0,200,0,256,4,-486,0,200,0,256,0,-466,0,200,0,256,6,-458,0,200,0,256,2,-454,0,200,0,256,6:-484,0,-56,0,256,0,-472,0,-56,0,256,6,-412,0,-312,0,256,2,-408,0,-312,0,256,4,-404,0,-312,0,256,2:-481,0,200,0,256,3,-473,0,-56,0,256,7,-417,0,-312,0,256,3,-413,0,-312,0,256,7,-405,0,-312,0,256,1:1984,0,0,0,0,2,-484,0,200,0,256,6,-480,0,200,0,256,0,-452,0,200,0,256,6,-416,0,-312,0,256,0:1983,0,0,0,0,1,1987,0,0,0,0,5,-485,0,200,0,256,1,-465,0,200,0,256,5,-453,0,200,0,256,1:-447,0,200,0,256,3,-483,0,-56,0,256,5,-475,0,-56,0,256,3,-471,0,-56,0,256,5,-419,0,-312,0,256,3:-482,0,200,0,256,2,-450,0,200,0,256,6,-446,0,200,0,256,0,-438,0,200,0,256,6,-482,0,-56,0,256,0,-474,0,-56,0,256,4,-470,0,-56,0,256,0,-418,0,-312,0,256,4,-414,0,-312,0,256,2:-483,0,200,0,256,1,-479,0,200,0,256,5,-451,0,200,0,256,1,-439,0,200,0,256,7,-415,0,-312,0,256,1:-478,0,200,0,256,0",
   "-1,-3,-4,2:1844,0,0,0,0,2,1972,0,0,0,0,6,1976,0,0,0,0,0,1980,0,0,0,0,6,-400,0,-312,0,256,0:655,0,0,0,0,3,1231,0,0,0,0,5,1843,0,0,0,0,1,1847,0,0,0,0,5,1971,0,0,0,0,1,1979,0,0,0,0,7:644,0,0,0,0,2,652,0,0,0,0,6,656,0,0,0,0,0,1232,0,0,0,0,4,1840,0,0,0,0,2,1848,0,0,0,0,4:643,0,0,0,0,1,647,0,0,0,0,5,651,0,0,0,0,1,1235,0,0,0,0,5,1839,0,0,0,0,1,1851,0,0,0,0,5:1973,0,0,0,0,1,1977,0,0,0,0,5,1981,0,0,0,0,1,-411,0,-312,0,256,7,-407,0,-312,0,256,3,-403,0,-312,0,256,7,-399,0,-312,0,256,1:654,0,0,0,0,2,1978,0,0,0,0,4,-406,0,-312,0,256,0:653,0,0,0,0,1,657,0,0,0,0,5,673,0,0,0,0,3:658,0,0,0,0,0,670,0,0,0,0,6,674,0,0,0,0,0,1246,0,0,0,0,6:1988,0,0,0,0,0,2000,0,0,0,0,6,-412,0,-312,0,256,2,-408,0,-312,0,256,4,-404,0,-312,0,256,2:1251,0,0,0,0,3,1999,0,0,0,0,7,-417,0,-312,0,256,3,-413,0,-312,0,256,7,-405,0,-312,0,256,1:672,0,0,0,0,2,1248,0,0,0,0,6,1252,0,0,0,0,0,1256,0,0,0,0,6,-416,0,-312,0,256,0:335,0,0,0,0,3,659,0,0,0,0,5,671,0,0,0,0,1,675,0,0,0,0,5,1247,0,0,0,0,1,1255,0,0,0,0,7:1261,0,0,0,0,3,1989,0,0,0,0,5,1997,0,0,0,0,3,2001,0,0,0,0,5,-419,0,-312,0,256,3:1250,0,0,0,0,2,1258,0,0,0,0,6,1262,0,0,0,0,0,1270,0,0,0,0,6,1990,0,0,0,0,0,1998,0,0,0,0,4,2002,0,0,0,0,0,-418,0,-312,0,256,4,-414,0,-312,0,256,2:1249,0,0,0,0,1,1253,0,0,0,0,5,1257,0,0,0,0,1,1269,0,0,0,0,7,-415,0,-312,0,256,1:334,0,0,0,0,2,1254,0,0,0,0,4",
   "-1,-2,-3,1:628,0,0,0,0,2,632,0,0,0,0,6,636,0,0,0,0,2,648,0,0,0,0,4,1236,0,0,0,0,0,1244,0,0,0,0,6,1852,0,0,0,0,0:319,0,0,0,0,3,627,0,0,0,0,7,631,0,0,0,0,1,635,0,0,0,0,7,1239,0,0,0,0,3,1243,0,0,0,0,7,1855,0,0,0,0,3,1871,0,0,0,0,5:320,0,0,0,0,0,616,0,0,0,0,6,620,0,0,0,0,2,624,0,0,0,0,6,1240,0,0,0,0,0,1856,0,0,0,0,4,1860,0,0,0,0,2,1872,0,0,0,0,4:615,0,0,0,0,1,619,0,0,0,0,7,623,0,0,0,0,1,1175,0,0,0,0,5,1859,0,0,0,0,1:325,0,0,0,0,3,633,0,0,0,0,5,661,0,0,0,0,3,669,0,0,0,0,7,677,0,0,0,0,3,1237,0,0,0,0,5,1245,0,0,0,0,1,1853,0,0,0,0,5:318,0,0,0,0,2,322,0,0,0,0,6,326,0,0,0,0,0,330,0,0,0,0,6,626,0,0,0,0,2,634,0,0,0,0,4,662,0,0,0,0,0,666,0,0,0,0,6,678,0,0,0,0,0,1238,0,0,0,0,4,1242,0,0,0,0,2,1854,0,0,0,0,4:309,0,0,0,0,3,317,0,0,0,0,7,321,0,0,0,0,1,329,0,0,0,0,7,593,0,0,0,0,3,617,0,0,0,0,5,625,0,0,0,0,1,665,0,0,0,0,7,1241,0,0,0,0,1:310,0,0,0,0,0,590,0,0,0,0,6,594,0,0,0,0,0,618,0,0,0,0,4:324,0,0,0,0,2,332,0,0,0,0,6,336,0,0,0,0,0,660,0,0,0,0,4,668,0,0,0,0,2,676,0,0,0,0,4:323,0,0,0,0,1,327,0,0,0,0,5,331,0,0,0,0,1,663,0,0,0,0,5,667,0,0,0,0,1,679,0,0,0,0,5:308,0,0,0,0,2,312,0,0,0,0,6,316,0,0,0,0,2,328,0,0,0,0,4,592,0,0,0,0,2,664,0,0,0,0,4,680,0,0,0,0,0:263,0,0,0,0,3,307,0,0,0,0,7,311,0,0,0,0,1,315,0,0,0,0,7,591,0,0,0,0,1,595,0,0,0,0,5:333,0,0,0,0,1,337,0,0,0,0,5,685,0,0,0,0,3:338,0,0,0,0,0,682,0,0,0,0,6,686,0,0,0,0,0,698,0,0,0,0,6:269,0,0,0,0,3,313,0,0,0,0,5,681,0,0,0,0,1,697,0,0,0,0,7:262,0,0,0,0,2,266,0,0,0,0,6,270,0,0,0,0,0,274,0,0,0,0,6,306,0,0,0,0,2,314,0,0,0,0,4",
   "-1,-1,-2,0:580,0,0,0,0,2,588,0,0,0,0,6,608,0,0,0,0,2,1176,0,0,0,0,4:579,0,0,0,0,1,583,0,0,0,0,5,587,0,0,0,0,1,607,0,0,0,0,7:564,0,0,0,0,2,568,0,0,0,0,6,572,0,0,0,0,2,584,0,0,0,0,4,1756,0,0,0,0,2:179,0,0,0,0,3,563,0,0,0,0,7,567,0,0,0,0,1,571,0,0,0,0,7,1755,0,0,0,0,1:589,0,0,0,0,1:606,0,0,0,0,2:21,0,0,0,0,3,569,0,0,0,0,5,601,0,0,0,0,3,605,0,0,0,0,7:22,0,0,0,0,0,162,0,0,0,0,6,178,0,0,0,0,2,182,0,0,0,0,6,562,0,0,0,0,2,570,0,0,0,0,4,602,0,0,0,0,0:264,0,0,0,0,0,304,0,0,0,0,6,596,0,0,0,0,0:295,0,0,0,0,3,303,0,0,0,0,7,599,0,0,0,0,3:20,0,0,0,0,2,24,0,0,0,0,6,296,0,0,0,0,0,600,0,0,0,0,4,604,0,0,0,0,2:11,0,0,0,0,3,19,0,0,0,0,7,23,0,0,0,0,1,163,0,0,0,0,5,175,0,0,0,0,3,183,0,0,0,0,5,603,0,0,0,0,1:29,0,0,0,0,3,261,0,0,0,0,7,265,0,0,0,0,1,273,0,0,0,0,7,305,0,0,0,0,1,597,0,0,0,0,5:26,0,0,0,0,6,30,0,0,0,0,0,38,0,0,0,0,6,294,0,0,0,0,2,298,0,0,0,0,6,302,0,0,0,0,2,598,0,0,0,0,4:25,0,0,0,0,1,37,0,0,0,0,7,289,0,0,0,0,3,293,0,0,0,0,7,297,0,0,0,0,1,301,0,0,0,0,7:10,0,0,0,0,2,14,0,0,0,0,6,18,0,0,0,0,2,166,0,0,0,0,6,174,0,0,0,0,2,186,0,0,0,0,6,290,0,0,0,0,0",
   "-1,0,-1,-1:156,0,0,0,0,2,160,0,0,0,0,6,180,0,0,0,0,0:147,0,0,0,0,3,155,0,0,0,0,7,159,0,0,0,0,1,547,0,0,0,0,5,1003,0,0,0,0,3,1011,0,0,0,0,5:148,0,0,0,0,0,520,0,0,0,0,6,548,0,0,0,0,0,1004,0,0,0,0,4,1012,0,0,0,0,0,1120,0,0,0,0,6,1132,0,0,0,0,2:515,0,0,0,0,3,519,0,0,0,0,7,523,0,0,0,0,3,535,0,0,0,0,5,991,0,0,0,0,3,1103,0,0,0,0,5,1119,0,0,0,0,1,1131,0,0,0,0,7:161,0,0,0,0,1,177,0,0,0,0,7,181,0,0,0,0,1,561,0,0,0,0,7:146,0,0,0,0,2,150,0,0,0,0,6,154,0,0,0,0,2,550,0,0,0,0,6,1002,0,0,0,0,2,1014,0,0,0,0,6:141,0,0,0,0,3,145,0,0,0,0,7,149,0,0,0,0,1,153,0,0,0,0,7,513,0,0,0,0,3,521,0,0,0,0,5,549,0,0,0,0,1,1001,0,0,0,0,7,1013,0,0,0,0,1,1121,0,0,0,0,5,1129,0,0,0,0,3:142,0,0,0,0,0,514,0,0,0,0,4,518,0,0,0,0,2,522,0,0,0,0,4,990,0,0,0,0,2,994,0,0,0,0,6,1122,0,0,0,0,0,1130,0,0,0,0,4:12,0,0,0,0,0,136,0,0,0,0,6,164,0,0,0,0,0,176,0,0,0,0,4,184,0,0,0,0,0,552,0,0,0,0,6,560,0,0,0,0,2,1016,0,0,0,0,6:131,0,0,0,0,3,135,0,0,0,0,7,139,0,0,0,0,3,151,0,0,0,0,5,551,0,0,0,0,1,559,0,0,0,0,7,1015,0,0,0,0,1:132,0,0,0,0,0,140,0,0,0,0,4,144,0,0,0,0,2,152,0,0,0,0,4,512,0,0,0,0,2,996,0,0,0,0,6,1000,0,0,0,0,2,1124,0,0,0,0,6,1128,0,0,0,0,2:143,0,0,0,0,1,511,0,0,0,0,7,995,0,0,0,0,1,999,0,0,0,0,7,1123,0,0,0,0,1,1127,0,0,0,0,7:5,0,0,0,0,3,9,0,0,0,0,7,13,0,0,0,0,1,17,0,0,0,0,7,129,0,0,0,0,3,137,0,0,0,0,5,165,0,0,0,0,1,173,0,0,0,0,7,185,0,0,0,0,1,553,0,0,0,0,5,557,0,0,0,0,3,1017,0,0,0,0,5:6,0,0,0,0,0,130,0,0,0,0,4,134,0,0,0,0,2,138,0,0,0,0,4,554,0,0,0,0,0,558,0,0,0,0,4,1018,0,0,0,0,0,1034,0,0,0,0,6:133,0,0,0,0,1,997,0,0,0,0,5,1025,0,0,0,0,3,1033,0,0,0,0,7,1037,0,0,0,0,3,1125,0,0,0,0,5:510,0,0,0,0,2,998,0,0,0,0,4,1026,0,0,0,0,0,1030,0,0,0,0,6,1038,0,0,0,0,0,1126,0,0,0,0,4",
   "-1,1,0,-2:516,0,0,0,0,0,524,0,0,0,0,4,528,0,0,0,0,2,536,0,0,0,0,4,992,0,0,0,0,0,1056,0,0,0,0,6,1064,0,0,0,0,2,1104,0,0,0,0,4,1708,0,0,0,0,2:527,0,0,0,0,1,1055,0,0,0,0,7,1059,0,0,0,0,3,1063,0,0,0,0,7,1707,0,0,0,0,1,995,-1240,0,256,0,5,999,-1240,0,256,0,3,1011,-1240,0,256,0,5:1060,0,0,0,0,0,1652,0,0,0,0,6,996,-1240,0,256,0,0,1000,-1240,0,256,0,4,1008,-1240,0,256,0,2,1012,-1240,0,256,0,4:1647,0,0,0,0,3,1651,0,0,0,0,7,1655,0,0,0,0,3,1003,-1240,0,256,0,5,1007,-1240,0,256,0,1,1015,-1240,0,256,0,5,1019,-1240,0,256,0,3:517,0,0,0,0,1,989,0,0,0,0,7,993,0,0,0,0,1,1057,0,0,0,0,5:1054,0,0,0,0,2,1058,0,0,0,0,4,1062,0,0,0,0,2,1642,0,0,0,0,6,998,-1240,0,256,0,2:1049,0,0,0,0,3,1053,0,0,0,0,7,1061,0,0,0,0,1,1641,0,0,0,0,7,1645,0,0,0,0,3,1653,0,0,0,0,5,997,-1240,0,256,0,1:1050,0,0,0,0,0,1646,0,0,0,0,4,1650,0,0,0,0,2,1654,0,0,0,0,4,1018,-1240,0,256,0,2:988,0,0,0,0,2:983,0,0,0,0,3,987,0,0,0,0,7,1047,0,0,0,0,3,1643,0,0,0,0,5:984,0,0,0,0,0,1048,0,0,0,0,4,1052,0,0,0,0,2,1632,0,0,0,0,6,1640,0,0,0,0,2,1644,0,0,0,0,4:1051,0,0,0,0,1,1631,0,0,0,0,7,1635,0,0,0,0,3,1639,0,0,0,0,7:505,0,0,0,0,3,509,0,0,0,0,7,981,0,0,0,0,3,1029,0,0,0,0,7,1045,0,0,0,0,3:506,0,0,0,0,0,982,0,0,0,0,4,986,0,0,0,0,2,1046,0,0,0,0,4:985,0,0,0,0,1,1633,0,0,0,0,5:1630,0,0,0,0,2,1634,0,0,0,0,4,1638,0,0,0,0,2,926,-32,1208,0,256,6",
   "-1,2,1,-3:1648,0,0,0,0,0,1656,0,0,0,0,4,1660,0,0,0,0,2,948,-1240,0,256,0,6,956,-1240,0,256,0,2,1004,-1240,0,256,0,4,1016,-1240,0,256,0,0,1020,-1240,0,256,0,4:1659,0,0,0,0,1,947,-1240,0,256,0,7,951,-1240,0,256,0,3,955,-1240,0,256,0,7:952,-1240,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:1649,0,0,0,0,1,949,-1240,0,256,0,5,1017,-1240,0,256,0,1:946,-1240,0,256,0,2,950,-1240,0,256,0,4,954,-1240,0,256,0,2,402,-32,952,0,256,6:941,-1240,0,256,0,3,945,-1240,0,256,0,7,953,-1240,0,256,0,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:942,-1240,0,256,0,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:1636,0,0,0,0,0,936,-1240,0,256,0,6:931,-1240,0,256,0,3,935,-1240,0,256,0,7,939,-1240,0,256,0,3,403,-32,952,0,256,5:932,-1240,0,256,0,0,940,-1240,0,256,0,4,944,-1240,0,256,0,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:943,-1240,0,256,0,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:1625,0,0,0,0,3,1629,0,0,0,0,7,1637,0,0,0,0,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,937,-1240,0,256,0,5:1626,0,0,0,0,0,-22,-32,696,0,256,4,934,-1240,0,256,0,2,938,-1240,0,256,0,4:933,-1240,0,256,0,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-1,3,2,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-1,4,3,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-1,5,4,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "-1,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "0,-5,-5,5:-448,0,200,0,256,2,-480,0,-56,0,256,6,-476,0,-56,0,256,2,-468,0,-56,0,256,6,-464,0,-56,0,256,0,-420,0,-312,0,256,4,-376,0,-312,0,256,0:-449,0,200,0,256,1,-445,0,200,0,256,5,-441,0,200,0,256,3,-437,0,200,0,256,5,-481,0,-56,0,256,1,-477,0,-56,0,256,7,-469,0,-56,0,256,1:-444,0,200,0,256,0,-440,0,200,0,256,4,-436,0,200,0,256,0,-428,0,200,0,256,6:-265,0,456,0,256,3,-477,0,200,0,256,5,-433,0,200,0,256,3,-429,0,200,0,256,7:-423,0,200,0,256,3,-479,0,-56,0,256,5,-467,0,-56,0,256,1,-463,0,-56,0,256,5,-375,0,-312,0,256,1:-442,0,200,0,256,2,-426,0,200,0,256,6,-422,0,200,0,256,0,-478,0,-56,0,256,4,-462,0,-56,0,256,0,-458,0,-56,0,256,6:-443,0,200,0,256,1,-435,0,200,0,256,5,-427,0,200,0,256,1,-459,0,-56,0,256,7:-266,0,456,0,256,2,-434,0,200,0,256,4,-430,0,200,0,256,2:-424,0,200,0,256,2,-456,0,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,0,200,0,256,1,-421,0,200,0,256,5,-413,0,200,0,256,3,-461,0,-56,0,256,5,-457,0,-56,0,256,1,-449,32,-56,0,256,7:-420,0,200,0,256,0,-416,0,200,0,256,6,-412,0,200,0,256,0,-460,0,-56,0,256,4:-253,32,456,0,256,3,-417,0,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,0,-312,0,256,7:-414,0,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,0,200,0,256,5,-415,0,200,0,256,1,-411,0,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,0,200,0,256,4,-410,0,200,0,256,0,-406,0,200,0,256,6",
   "0,-4,-4,4:-448,0,200,0,256,2,-480,0,-56,0,256,6,-476,0,-56,0,256,2,-468,0,-56,0,256,6,-464,0,-56,0,256,0,-420,0,-312,0,256,4,-376,0,-312,0,256,0:-449,0,200,0,256,1,-445,0,200,0,256,5,-441,0,200,0,256,3,-437,0,200,0,256,5,-481,0,-56,0,256,1,-477,0,-56,0,256,7,-469,0,-56,0,256,1:-444,0,200,0,256,0,-440,0,200,0,256,4,-436,0,200,0,256,0,-428,0,200,0,256,6:2007,0,0,0,0,3,-477,0,200,0,256,5,-433,0,200,0,256,3,-429,0,200,0,256,7:-423,0,200,0,256,3,-479,0,-56,0,256,5,-467,0,-56,0,256,1,-463,0,-56,0,256,5,-375,0,-312,0,256,1:-442,0,200,0,256,2,-426,0,200,0,256,6,-422,0,200,0,256,0,-478,0,-56,0,256,4,-462,0,-56,0,256,0,-458,0,-56,0,256,6:-443,0,200,0,256,1,-435,0,200,0,256,5,-427,0,200,0,256,1,-459,0,-56,0,256,7:2006,0,0,0,0,2,-434,0,200,0,256,4,-430,0,200,0,256,2:-424,0,200,0,256,2,-456,0,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,0,200,0,256,1,-421,0,200,0,256,5,-413,0,200,0,256,3,-461,0,-56,0,256,5,-457,0,-56,0,256,1,-449,32,-56,0,256,7:-420,0,200,0,256,0,-416,0,200,0,256,6,-412,0,200,0,256,0,-460,0,-56,0,256,4:2019,0,0,0,0,3,-417,0,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,0,-312,0,256,7:-414,0,200,0,256,2,-450,32,-56,0,256,4:2029,0,0,0,0,3,-419,0,200,0,256,5,-415,0,200,0,256,1,-411,0,200,0,256,5:2018,0,0,0,0,2,2026,0,0,0,0,6,2030,0,0,0,0,0,-418,0,200,0,256,4,-410,0,200,0,256,0,-406,0,200,0,256,6",
   "0,-3,-3,3:1260,0,0,0,0,2,1992,0,0,0,0,6,1996,0,0,0,0,2,2004,0,0,0,0,6,2008,0,0,0,0,0,-420,0,-312,0,256,4,-376,0,-312,0,256,0:1259,0,0,0,0,1,1263,0,0,0,0,5,1267,0,0,0,0,3,1271,0,0,0,0,5,1991,0,0,0,0,1,1995,0,0,0,0,7,2003,0,0,0,0,1:1264,0,0,0,0,0,1268,0,0,0,0,4,1272,0,0,0,0,0,1276,0,0,0,0,6:343,0,0,0,0,3,1275,0,0,0,0,7:1281,0,0,0,0,3,1993,0,0,0,0,5,2005,0,0,0,0,1,2009,0,0,0,0,5,-375,0,-312,0,256,1:1266,0,0,0,0,2,1278,0,0,0,0,6,1282,0,0,0,0,0,1994,0,0,0,0,4,2010,0,0,0,0,0,2014,0,0,0,0,6:1265,0,0,0,0,1,1273,0,0,0,0,5,1277,0,0,0,0,1,2013,0,0,0,0,7:342,0,0,0,0,2,1274,0,0,0,0,4:1280,0,0,0,0,2,2016,0,0,0,0,6,2020,0,0,0,0,0,2024,0,0,0,0,6:1279,0,0,0,0,1,1283,0,0,0,0,5,1291,0,0,0,0,3,2011,0,0,0,0,5,2015,0,0,0,0,1,2023,0,0,0,0,7:1284,0,0,0,0,0,1288,0,0,0,0,6,1292,0,0,0,0,0,2012,0,0,0,0,4:707,0,0,0,0,3,1287,0,0,0,0,7,1355,0,0,0,0,3:2017,0,0,0,0,1,2021,0,0,0,0,5,2025,0,0,0,0,1,-351,0,-312,0,256,7:1290,0,0,0,0,2,2022,0,0,0,0,4:717,0,0,0,0,3,1285,0,0,0,0,5,1289,0,0,0,0,1,1293,0,0,0,0,5:706,0,0,0,0,2,714,0,0,0,0,6,718,0,0,0,0,0,1286,0,0,0,0,4,1294,0,0,0,0,0,1342,0,0,0,0,6,1354,0,0,0,0,2,1358,0,0,0,0,6",
   "0,-2,-2,2:340,0,0,0,0,6,344,0,0,0,0,0,352,0,0,0,0,6,684,0,0,0,0,2:339,0,0,0,0,1,351,0,0,0,0,7,683,0,0,0,0,1,687,0,0,0,0,5,695,0,0,0,0,3,699,0,0,0,0,5:268,0,0,0,0,2,276,0,0,0,0,6,688,0,0,0,0,0,696,0,0,0,0,4,700,0,0,0,0,0:267,0,0,0,0,1,271,0,0,0,0,5,275,0,0,0,0,1:341,0,0,0,0,1,345,0,0,0,0,5,349,0,0,0,0,3,353,0,0,0,0,5:346,0,0,0,0,0,350,0,0,0,0,4,354,0,0,0,0,0,690,0,0,0,0,6,694,0,0,0,0,2,702,0,0,0,0,6:277,0,0,0,0,5,689,0,0,0,0,1,693,0,0,0,0,7,701,0,0,0,0,1:278,0,0,0,0,0:348,0,0,0,0,2,704,0,0,0,0,6,708,0,0,0,0,0,712,0,0,0,0,6,1356,0,0,0,0,0:347,0,0,0,0,1,355,0,0,0,0,5,363,0,0,0,0,3,691,0,0,0,0,5,703,0,0,0,0,1,711,0,0,0,0,7,1335,0,0,0,0,3:356,0,0,0,0,0,360,0,0,0,0,6,364,0,0,0,0,0,692,0,0,0,0,4,1336,0,0,0,0,0:67,0,0,0,0,3,279,0,0,0,0,5,283,0,0,0,0,3,359,0,0,0,0,7:705,0,0,0,0,1,709,0,0,0,0,5,713,0,0,0,0,1,1341,0,0,0,0,7,1345,0,0,0,0,3,1353,0,0,0,0,7,1357,0,0,0,0,1:362,0,0,0,0,2,710,0,0,0,0,4,1334,0,0,0,0,2,1338,0,0,0,0,6,1346,0,0,0,0,0,1350,0,0,0,0,6:77,0,0,0,0,3,357,0,0,0,0,5,361,0,0,0,0,1,365,0,0,0,0,5,765,0,0,0,0,3,1333,0,0,0,0,7,1337,0,0,0,0,1,1349,0,0,0,0,7:66,0,0,0,0,2,74,0,0,0,0,6,78,0,0,0,0,0,86,0,0,0,0,6,282,0,0,0,0,2,358,0,0,0,0,4,366,0,0,0,0,0,406,0,0,0,0,6,766,0,0,0,0,0",
   "0,-1,-1,1:28,0,0,0,0,2,252,0,0,0,0,6,260,0,0,0,0,2,272,0,0,0,0,4:27,0,0,0,0,1,31,0,0,0,0,5,35,0,0,0,0,3,39,0,0,0,0,5,59,0,0,0,0,3,251,0,0,0,0,7,255,0,0,0,0,3,259,0,0,0,0,7,287,0,0,0,0,3,299,0,0,0,0,5:32,0,0,0,0,0,36,0,0,0,0,4,40,0,0,0,0,0,52,0,0,0,0,6,60,0,0,0,0,0,124,0,0,0,0,6,256,0,0,0,0,0,288,0,0,0,0,4,292,0,0,0,0,2,300,0,0,0,0,4:3,0,0,0,0,3,15,0,0,0,0,5,43,0,0,0,0,3,51,0,0,0,0,7,115,0,0,0,0,3,123,0,0,0,0,7,127,0,0,0,0,3,167,0,0,0,0,5,171,0,0,0,0,3,187,0,0,0,0,5,291,0,0,0,0,1:253,0,0,0,0,5,285,0,0,0,0,3:34,0,0,0,0,2,54,0,0,0,0,6,58,0,0,0,0,2,62,0,0,0,0,6,250,0,0,0,0,2,254,0,0,0,0,4,258,0,0,0,0,2,286,0,0,0,0,4:33,0,0,0,0,1,41,0,0,0,0,5,53,0,0,0,0,1,57,0,0,0,0,7,61,0,0,0,0,1,125,0,0,0,0,5,201,0,0,0,0,3,249,0,0,0,0,7,257,0,0,0,0,1:2,0,0,0,0,2,42,0,0,0,0,4,50,0,0,0,0,2,102,0,0,0,0,6,114,0,0,0,0,2,118,0,0,0,0,6,122,0,0,0,0,2,126,0,0,0,0,4,170,0,0,0,0,2,198,0,0,0,0,6,202,0,0,0,0,0,242,0,0,0,0,6:64,0,0,0,0,6,68,0,0,0,0,0,72,0,0,0,0,6,280,0,0,0,0,0,284,0,0,0,0,4:55,0,0,0,0,5,63,0,0,0,0,1,71,0,0,0,0,7:56,0,0,0,0,4,200,0,0,0,0,2,244,0,0,0,0,6,248,0,0,0,0,2:99,0,0,0,0,3,103,0,0,0,0,5,107,0,0,0,0,3,119,0,0,0,0,5,199,0,0,0,0,1,203,0,0,0,0,5,243,0,0,0,0,1,247,0,0,0,0,7,487,0,0,0,0,3:65,0,0,0,0,1,69,0,0,0,0,5,73,0,0,0,0,1,85,0,0,0,0,7,281,0,0,0,0,1,405,0,0,0,0,7,421,0,0,0,0,3:70,0,0,0,0,4,422,0,0,0,0,0:97,0,0,0,0,3,245,0,0,0,0,5,841,0,0,0,0,3:98,0,0,0,0,4,106,0,0,0,0,2,246,0,0,0,0,4,486,0,0,0,0,2,838,0,0,0,0,6,842,0,0,0,0,0,854,0,0,0,0,6",
   "0,0,0,0:0,0,0,0,0,0,4,0,0,0,0,4,8,0,0,0,0,2,16,0,0,0,0,4,44,0,0,0,0,0,48,0,0,0,0,6,116,0,0,0,0,0,128,0,0,0,0,4,168,0,0,0,0,0,172,0,0,0,0,4,188,0,0,0,0,0,196,0,0,0,0,6,556,0,0,0,0,2:7,0,0,0,0,1,47,0,0,0,0,7,191,0,0,0,0,3,195,0,0,0,0,7,555,0,0,0,0,1,1019,0,0,0,0,5,1023,0,0,0,0,3,1035,0,0,0,0,5:192,0,0,0,0,0,500,0,0,0,0,6,1020,0,0,0,0,0,1024,0,0,0,0,4,1032,0,0,0,0,2,1036,0,0,0,0,4:495,0,0,0,0,3,499,0,0,0,0,7,503,0,0,0,0,3,1027,0,0,0,0,5,1031,0,0,0,0,1,1039,0,0,0,0,5,1043,0,0,0,0,3:1,0,0,0,0,1,45,0,0,0,0,5,49,0,0,0,0,1,101,0,0,0,0,7,109,0,0,0,0,3,113,0,0,0,0,7,117,0,0,0,0,1,121,0,0,0,0,7,169,0,0,0,0,1,189,0,0,0,0,5,197,0,0,0,0,1,241,0,0,0,0,7:46,0,0,0,0,4,110,0,0,0,0,0,190,0,0,0,0,4,194,0,0,0,0,2,238,0,0,0,0,6,1022,0,0,0,0,2:193,0,0,0,0,1,237,0,0,0,0,7,493,0,0,0,0,3,501,0,0,0,0,5,1021,0,0,0,0,1:494,0,0,0,0,4,498,0,0,0,0,2,502,0,0,0,0,4,1042,0,0,0,0,2:100,0,0,0,0,4,104,0,0,0,0,0,108,0,0,0,0,4,112,0,0,0,0,2,120,0,0,0,0,4,204,0,0,0,0,0,212,0,0,0,0,6,240,0,0,0,0,2,484,0,0,0,0,6,488,0,0,0,0,0,836,0,0,0,0,6:111,0,0,0,0,1,211,0,0,0,0,7,239,0,0,0,0,1,483,0,0,0,0,7,491,0,0,0,0,3,835,0,0,0,0,7:236,0,0,0,0,2,492,0,0,0,0,4:231,0,0,0,0,3,235,0,0,0,0,7:105,0,0,0,0,1,205,0,0,0,0,5,209,0,0,0,0,3,213,0,0,0,0,5,485,0,0,0,0,1,489,0,0,0,0,5,837,0,0,0,0,1,853,0,0,0,0,7:206,0,0,0,0,0,210,0,0,0,0,4,214,0,0,0,0,0,226,0,0,0,0,6,482,0,0,0,0,2,490,0,0,0,0,4,834,0,0,0,0,2:221,0,0,0,0,3,225,0,0,0,0,7,229,0,0,0,0,3,481,0,0,0,0,7,821,0,0,0,0,3,833,0,0,0,0,7:222,0,0,0,0,0,230,0,0,0,0,4,234,0,0,0,0,2,478,0,0,0,0,6,822,0,0,0,0,0,830,0,0,0,0,6",
   "0,1,1,-1:496,0,0,0,0,0,504,0,0,0,0,4,508,0,0,0,0,2,972,0,0,0,0,6,980,0,0,0,0,2,1028,0,0,0,0,4,1040,0,0,0,0,0,1044,0,0,0,0,4:507,0,0,0,0,1,971,0,0,0,0,7,975,0,0,0,0,3,979,0,0,0,0,7:976,0,0,0,0,0,1620,0,0,0,0,6:1615,0,0,0,0,3,1619,0,0,0,0,7,1623,0,0,0,0,3,959,-32,1208,0,256,5:497,0,0,0,0,1,973,0,0,0,0,5,1041,0,0,0,0,1:970,0,0,0,0,2,974,0,0,0,0,4,978,0,0,0,0,2,1610,0,0,0,0,6:965,0,0,0,0,3,969,0,0,0,0,7,977,0,0,0,0,1,1609,0,0,0,0,7,1613,0,0,0,0,3,1621,0,0,0,0,5:966,0,0,0,0,0,1614,0,0,0,0,4,1618,0,0,0,0,2,1622,0,0,0,0,4:232,0,0,0,0,0,960,0,0,0,0,6:955,0,0,0,0,3,959,0,0,0,0,7,963,0,0,0,0,3,1611,0,0,0,0,5:956,0,0,0,0,0,964,0,0,0,0,4,968,0,0,0,0,2,1600,0,0,0,0,6,1608,0,0,0,0,2,1612,0,0,0,0,4:967,0,0,0,0,1,1599,0,0,0,0,7,1603,0,0,0,0,3,1607,0,0,0,0,7:233,0,0,0,0,1,477,0,0,0,0,7,825,0,0,0,0,3,829,0,0,0,0,7,953,0,0,0,0,3,961,0,0,0,0,5:826,0,0,0,0,0,954,0,0,0,0,4,958,0,0,0,0,2,962,0,0,0,0,4:957,0,0,0,0,1,1601,0,0,0,0,5:1598,0,0,0,0,2,1602,0,0,0,0,4,1606,0,0,0,0,2,926,-32,1208,0,256,6",
   "0,2,2,-2:1616,0,0,0,0,0,1624,0,0,0,0,4,1628,0,0,0,0,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:1627,0,0,0,0,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:1617,0,0,0,0,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:1604,0,0,0,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:1593,0,0,0,0,3,1597,0,0,0,0,7,1605,0,0,0,0,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:1594,0,0,0,0,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "0,3,3,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "0,4,4,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "0,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "1,-5,-5,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-352,0,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-404,0,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-409,0,200,0,256,5,-405,0,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "1,-5,-4,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-352,0,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-404,0,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-409,0,200,0,256,5,-405,0,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "1,-4,-3,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-352,0,-312,0,256,4:1271,1368,0,256,0,3,-469,32,-56,0,256,7:2028,0,0,0,0,2,-404,0,200,0,256,6,1272,1368,0,256,0,0,1276,1368,0,256,0,6:2027,0,0,0,0,1,2031,0,0,0,0,5,2039,0,0,0,0,3,-409,0,200,0,256,5,-405,0,200,0,256,1,1275,1368,0,256,0,7:1281,1368,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:1270,1368,0,256,0,2,1278,1368,0,256,0,6,1282,1368,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:1269,1368,0,256,0,1,1273,1368,0,256,0,5,1277,1368,0,256,0,1,-459,32,-56,0,256,7:2038,0,0,0,0,2,1274,1368,0,256,0,4:1280,1368,0,256,0,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:1279,1368,0,256,0,1,1283,1368,0,256,0,5,1291,1368,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:1284,1368,0,256,0,0,1288,1368,0,256,0,6,1292,1368,0,256,0,0,-460,32,-56,0,256,4:2051,0,0,0,0,3,1287,1368,0,256,0,7,1355,1368,0,256,0,3:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:1290,1368,0,256,0,2,-450,32,-56,0,256,4:2061,0,0,0,0,3,1285,1368,0,256,0,5,1289,1368,0,256,0,1,1293,1368,0,256,0,5:2050,0,0,0,0,2,2058,0,0,0,0,6,2062,0,0,0,0,0,1286,1368,0,256,0,4,1294,1368,0,256,0,0,1342,1368,0,256,0,6,1354,1368,0,256,0,2,1358,1368,0,256,0,6",
   "1,-3,-2,4:2032,0,0,0,0,0,2036,0,0,0,0,6,2040,0,0,0,0,0,-352,0,-312,0,256,4:1299,0,0,0,0,3,2035,0,0,0,0,7:716,0,0,0,0,2,1296,0,0,0,0,6,1300,0,0,0,0,0,1360,0,0,0,0,6:715,0,0,0,0,1,719,0,0,0,0,5,1295,0,0,0,0,1,1343,0,0,0,0,5,1359,0,0,0,0,1:1365,0,0,0,0,3,2033,0,0,0,0,5,2037,0,0,0,0,1,2041,0,0,0,0,5:1298,0,0,0,0,2,1362,0,0,0,0,6,1366,0,0,0,0,0,2034,0,0,0,0,4,2042,0,0,0,0,0,2046,0,0,0,0,6:1297,0,0,0,0,1,1301,0,0,0,0,5,1361,0,0,0,0,1,2045,0,0,0,0,7:1302,0,0,0,0,0:1364,0,0,0,0,2,2048,0,0,0,0,6,2052,0,0,0,0,0,2056,0,0,0,0,6,1356,1368,0,256,0,0:1363,0,0,0,0,1,1367,0,0,0,0,5,1375,0,0,0,0,3,2043,0,0,0,0,5,2047,0,0,0,0,1,2055,0,0,0,0,7,1335,1368,0,256,0,3:1368,0,0,0,0,0,1372,0,0,0,0,6,1376,0,0,0,0,0,2044,0,0,0,0,4,1336,1368,0,256,0,0:727,0,0,0,0,3,1303,0,0,0,0,5,1307,0,0,0,0,3,1371,0,0,0,0,7:2049,0,0,0,0,1,2053,0,0,0,0,5,2057,0,0,0,0,1,1341,1368,0,256,0,7,1345,1368,0,256,0,3,1353,1368,0,256,0,7,1357,1368,0,256,0,1:1374,0,0,0,0,2,2054,0,0,0,0,4,1334,1368,0,256,0,2,1338,1368,0,256,0,6,1346,1368,0,256,0,0,1350,1368,0,256,0,6:737,0,0,0,0,3,1369,0,0,0,0,5,1373,0,0,0,0,1,1377,0,0,0,0,5,2109,0,0,0,0,3,1333,1368,0,256,0,7,1337,1368,0,256,0,1,1349,1368,0,256,0,7:726,0,0,0,0,2,734,0,0,0,0,6,738,0,0,0,0,0,746,0,0,0,0,6,1306,0,0,0,0,2,1370,0,0,0,0,4,1378,0,0,0,0,0,1418,0,0,0,0,6,2110,0,0,0,0,0",
   "1,-2,-1,3:720,0,0,0,0,0,1312,0,0,0,0,6,1340,0,0,0,0,2,1344,0,0,0,0,4,1352,0,0,0,0,2,1440,0,0,0,0,6:371,0,0,0,0,3,1311,0,0,0,0,7,1339,0,0,0,0,1,1347,0,0,0,0,5,1351,0,0,0,0,1,1439,0,0,0,0,7:76,0,0,0,0,2,368,0,0,0,0,6,372,0,0,0,0,0,376,0,0,0,0,6,764,0,0,0,0,2,768,0,0,0,0,6,1332,0,0,0,0,2,1348,0,0,0,0,4:75,0,0,0,0,1,79,0,0,0,0,5,83,0,0,0,0,3,87,0,0,0,0,5,367,0,0,0,0,1,375,0,0,0,0,7,403,0,0,0,0,3,407,0,0,0,0,5,419,0,0,0,0,3,763,0,0,0,0,7,767,0,0,0,0,1,1331,0,0,0,0,7:381,0,0,0,0,3,721,0,0,0,0,5,1309,0,0,0,0,3,1313,0,0,0,0,5,1437,0,0,0,0,3,1441,0,0,0,0,5:370,0,0,0,0,2,378,0,0,0,0,6,382,0,0,0,0,0,390,0,0,0,0,6,722,0,0,0,0,0,1310,0,0,0,0,4,1314,0,0,0,0,0,1438,0,0,0,0,4,1442,0,0,0,0,0:369,0,0,0,0,1,373,0,0,0,0,5,377,0,0,0,0,1,389,0,0,0,0,7,761,0,0,0,0,3,769,0,0,0,0,5,1329,0,0,0,0,3:82,0,0,0,0,2,374,0,0,0,0,4,402,0,0,0,0,2,410,0,0,0,0,6,418,0,0,0,0,2,762,0,0,0,0,4,770,0,0,0,0,0,1330,0,0,0,0,4:380,0,0,0,0,2,724,0,0,0,0,6,728,0,0,0,0,0,732,0,0,0,0,6,1304,0,0,0,0,0,1308,0,0,0,0,4,1436,0,0,0,0,2,1444,0,0,0,0,6:379,0,0,0,0,1,383,0,0,0,0,5,387,0,0,0,0,3,391,0,0,0,0,5,723,0,0,0,0,1,731,0,0,0,0,7,759,0,0,0,0,3,1315,0,0,0,0,5,1327,0,0,0,0,3,1435,0,0,0,0,7,1443,0,0,0,0,1:384,0,0,0,0,0,388,0,0,0,0,4,392,0,0,0,0,0,760,0,0,0,0,4,1316,0,0,0,0,0,1328,0,0,0,0,4:399,0,0,0,0,3,411,0,0,0,0,5,415,0,0,0,0,3,771,0,0,0,0,5:725,0,0,0,0,1,729,0,0,0,0,5,733,0,0,0,0,1,745,0,0,0,0,7,1305,0,0,0,0,1,1417,0,0,0,0,7,1433,0,0,0,0,3,1445,0,0,0,0,5:386,0,0,0,0,2,730,0,0,0,0,4,758,0,0,0,0,2,1318,0,0,0,0,6,1326,0,0,0,0,2,1434,0,0,0,0,4,1446,0,0,0,0,0:385,0,0,0,0,1,393,0,0,0,0,5,397,0,0,0,0,3,757,0,0,0,0,7,1317,0,0,0,0,1,1325,0,0,0,0,7:394,0,0,0,0,0,398,0,0,0,0,4,414,0,0,0,0,2",
   "1,-1,0,2:80,0,0,0,0,0,84,0,0,0,0,4,88,0,0,0,0,0,404,0,0,0,0,4,408,0,0,0,0,0,420,0,0,0,0,4:95,0,0,0,0,3,423,0,0,0,0,5:96,0,0,0,0,4,424,0,0,0,0,0,432,0,0,0,0,6,840,0,0,0,0,2:431,0,0,0,0,7,839,0,0,0,0,1,843,0,0,0,0,5,851,0,0,0,0,3,855,0,0,0,0,5:81,0,0,0,0,1,89,0,0,0,0,5,93,0,0,0,0,3,401,0,0,0,0,7,409,0,0,0,0,1,417,0,0,0,0,7:90,0,0,0,0,0,94,0,0,0,0,4:425,0,0,0,0,5,429,0,0,0,0,3,433,0,0,0,0,5,861,0,0,0,0,3:426,0,0,0,0,0,430,0,0,0,0,4,434,0,0,0,0,0,846,0,0,0,0,6,850,0,0,0,0,2,858,0,0,0,0,6,862,0,0,0,0,0:92,0,0,0,0,2,400,0,0,0,0,4,412,0,0,0,0,0,416,0,0,0,0,4,772,0,0,0,0,0,780,0,0,0,0,6:91,0,0,0,0,1,779,0,0,0,0,7:428,0,0,0,0,2,792,0,0,0,0,6,860,0,0,0,0,2:427,0,0,0,0,1,435,0,0,0,0,5,439,0,0,0,0,3,791,0,0,0,0,7,799,0,0,0,0,3,847,0,0,0,0,5,859,0,0,0,0,1,863,0,0,0,0,5:413,0,0,0,0,1,773,0,0,0,0,5,777,0,0,0,0,3,781,0,0,0,0,5:774,0,0,0,0,0,778,0,0,0,0,4,782,0,0,0,0,0,1478,0,0,0,0,6:789,0,0,0,0,3,793,0,0,0,0,5,797,0,0,0,0,3,1477,0,0,0,0,7:438,0,0,0,0,2,790,0,0,0,0,4,794,0,0,0,0,0,798,0,0,0,0,4",
   "1,0,1,1:208,0,0,0,0,2,816,0,0,0,0,6,844,0,0,0,0,0,852,0,0,0,0,4,856,0,0,0,0,0,944,0,0,0,0,6:207,0,0,0,0,1,215,0,0,0,0,5,219,0,0,0,0,3,227,0,0,0,0,5,443,0,0,0,0,3,815,0,0,0,0,7,819,0,0,0,0,3,943,0,0,0,0,7,947,0,0,0,0,3:216,0,0,0,0,0,220,0,0,0,0,4,224,0,0,0,0,2,228,0,0,0,0,4,444,0,0,0,0,0,452,0,0,0,0,6,480,0,0,0,0,2,820,0,0,0,0,4,832,0,0,0,0,2,940,0,0,0,0,6,948,0,0,0,0,0:223,0,0,0,0,1,451,0,0,0,0,7,479,0,0,0,0,1,823,0,0,0,0,5,831,0,0,0,0,1,939,0,0,0,0,7,951,0,0,0,0,3:441,0,0,0,0,3,817,0,0,0,0,5,845,0,0,0,0,1,849,0,0,0,0,7,857,0,0,0,0,1,945,0,0,0,0,5:218,0,0,0,0,2,442,0,0,0,0,4,814,0,0,0,0,2,818,0,0,0,0,4,942,0,0,0,0,2,946,0,0,0,0,4:217,0,0,0,0,1,445,0,0,0,0,5,449,0,0,0,0,3,453,0,0,0,0,5,809,0,0,0,0,3,813,0,0,0,0,7,941,0,0,0,0,1,949,0,0,0,0,5:446,0,0,0,0,0,450,0,0,0,0,4,454,0,0,0,0,0,466,0,0,0,0,6,810,0,0,0,0,0,922,0,0,0,0,6,938,0,0,0,0,2,950,0,0,0,0,4:436,0,0,0,0,0,440,0,0,0,0,4,800,0,0,0,0,0,848,0,0,0,0,4,864,0,0,0,0,0:807,0,0,0,0,3:448,0,0,0,0,2,808,0,0,0,0,4,812,0,0,0,0,2,876,0,0,0,0,6:447,0,0,0,0,1,455,0,0,0,0,5,459,0,0,0,0,3,467,0,0,0,0,5,811,0,0,0,0,1,875,0,0,0,0,7,883,0,0,0,0,3,923,0,0,0,0,5,1575,0,0,0,0,3:437,0,0,0,0,1,801,0,0,0,0,5,805,0,0,0,0,3,865,0,0,0,0,5:802,0,0,0,0,0,806,0,0,0,0,4,866,0,0,0,0,0,1510,0,0,0,0,6:873,0,0,0,0,3,877,0,0,0,0,5,881,0,0,0,0,3,1509,0,0,0,0,7,817,1176,0,256,0,3:458,0,0,0,0,2,874,0,0,0,0,4,878,0,0,0,0,0,882,0,0,0,0,4,1574,0,0,0,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "1,1,2,0:476,0,0,0,0,2,824,0,0,0,0,4,828,0,0,0,0,2,952,0,0,0,0,4:471,0,0,0,0,3,475,0,0,0,0,7,827,0,0,0,0,1:472,0,0,0,0,0,1588,0,0,0,0,6:1583,0,0,0,0,3,1587,0,0,0,0,7,1591,0,0,0,0,3,959,-32,1208,0,256,5:461,0,0,0,0,3,465,0,0,0,0,7,469,0,0,0,0,3,921,0,0,0,0,7,925,0,0,0,0,3,937,0,0,0,0,7:462,0,0,0,0,0,470,0,0,0,0,4,474,0,0,0,0,2,918,0,0,0,0,6,926,0,0,0,0,0,934,0,0,0,0,6:473,0,0,0,0,1,917,0,0,0,0,7,929,0,0,0,0,3,933,0,0,0,0,7,1581,0,0,0,0,3,1589,0,0,0,0,5:930,0,0,0,0,0,1582,0,0,0,0,4,1586,0,0,0,0,2,1590,0,0,0,0,4:456,0,0,0,0,0,460,0,0,0,0,4,464,0,0,0,0,2,468,0,0,0,0,4,884,0,0,0,0,0,892,0,0,0,0,6,920,0,0,0,0,2,924,0,0,0,0,4,936,0,0,0,0,2,1572,0,0,0,0,6,1576,0,0,0,0,0,812,1176,0,256,0,6:463,0,0,0,0,1,891,0,0,0,0,7,919,0,0,0,0,1,927,0,0,0,0,5,935,0,0,0,0,1,1571,0,0,0,0,7,1579,0,0,0,0,3,811,1176,0,256,0,7:916,0,0,0,0,2,928,0,0,0,0,4,932,0,0,0,0,2,1580,0,0,0,0,4:911,0,0,0,0,3,915,0,0,0,0,7,931,0,0,0,0,1:457,0,0,0,0,1,885,0,0,0,0,5,889,0,0,0,0,3,893,0,0,0,0,5,1573,0,0,0,0,1,1577,0,0,0,0,5,813,1176,0,256,0,1,829,1176,0,256,0,7:886,0,0,0,0,0,890,0,0,0,0,4,894,0,0,0,0,0,906,0,0,0,0,6,1570,0,0,0,0,2,1578,0,0,0,0,4,810,1176,0,256,0,2:901,0,0,0,0,3,905,0,0,0,0,7,909,0,0,0,0,3,1569,0,0,0,0,7,797,1176,0,256,0,3,809,1176,0,256,0,7:902,0,0,0,0,0,910,0,0,0,0,4,914,0,0,0,0,2,1566,0,0,0,0,6,798,1176,0,256,0,0,806,1176,0,256,0,6",
   "1,2,3,-1:1584,0,0,0,0,0,1592,0,0,0,0,4,1596,0,0,0,0,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:1595,0,0,0,0,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:1585,0,0,0,0,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:912,0,0,0,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:913,0,0,0,0,1,1565,0,0,0,0,7,801,1176,0,256,0,3,805,1176,0,256,0,7,929,1176,0,256,0,3,-15,-32,696,0,256,5:802,1176,0,256,0,0,930,1176,0,256,0,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "1,3,4,-2:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "1,4,5,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "1,5,5,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "1,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "2,-5,-5,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "2,-5,-4,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "2,-5,-3,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:1271,1368,0,256,0,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,1272,1368,0,256,0,0,1276,1368,0,256,0,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,1275,1368,0,256,0,7:1281,1368,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:1270,1368,0,256,0,2,1278,1368,0,256,0,6,1282,1368,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:1269,1368,0,256,0,1,1273,1368,0,256,0,5,1277,1368,0,256,0,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,1274,1368,0,256,0,4:1280,1368,0,256,0,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:1279,1368,0,256,0,1,1283,1368,0,256,0,5,1291,1368,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:1284,1368,0,256,0,0,1288,1368,0,256,0,6,1292,1368,0,256,0,0,-460,32,-56,0,256,4:683,1112,0,256,0,3,1287,1368,0,256,0,7,1355,1368,0,256,0,3:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:1290,1368,0,256,0,2,-450,32,-56,0,256,4:693,1112,0,256,0,3,1285,1368,0,256,0,5,1289,1368,0,256,0,1,1293,1368,0,256,0,5:682,1112,0,256,0,2,690,1112,0,256,0,6,694,1112,0,256,0,0,1286,1368,0,256,0,4,1294,1368,0,256,0,0,1342,1368,0,256,0,6,1354,1368,0,256,0,2,1358,1368,0,256,0,6",
   "2,-4,-2,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:187,856,0,256,0,3,-469,32,-56,0,256,7:2060,0,0,0,0,2,184,856,0,256,0,6,188,856,0,256,0,0,248,856,0,256,0,6:2059,0,0,0,0,1,2063,0,0,0,0,5,183,856,0,256,0,1,231,856,0,256,0,5,247,856,0,256,0,1:253,856,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:186,856,0,256,0,2,250,856,0,256,0,6,254,856,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:185,856,0,256,0,1,189,856,0,256,0,5,249,856,0,256,0,1,-459,32,-56,0,256,7:190,856,0,256,0,0:252,856,0,256,0,2,-456,32,-56,0,256,6,684,1112,0,256,0,0,688,1112,0,256,0,6,1356,1368,0,256,0,0:251,856,0,256,0,1,255,856,0,256,0,5,263,856,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,687,1112,0,256,0,7,1335,1368,0,256,0,3:256,856,0,256,0,0,260,856,0,256,0,6,264,856,0,256,0,0,-460,32,-56,0,256,4,1336,1368,0,256,0,0:2071,0,0,0,0,3,191,856,0,256,0,5,195,856,0,256,0,3,259,856,0,256,0,7:681,1112,0,256,0,1,685,1112,0,256,0,5,689,1112,0,256,0,1,1341,1368,0,256,0,7,1345,1368,0,256,0,3,1353,1368,0,256,0,7,1357,1368,0,256,0,1:262,856,0,256,0,2,686,1112,0,256,0,4,1334,1368,0,256,0,2,1338,1368,0,256,0,6,1346,1368,0,256,0,0,1350,1368,0,256,0,6:2081,0,0,0,0,3,257,856,0,256,0,5,261,856,0,256,0,1,265,856,0,256,0,5,741,1112,0,256,0,3,1333,1368,0,256,0,7,1337,1368,0,256,0,1,1349,1368,0,256,0,7:2070,0,0,0,0,2,2078,0,0,0,0,6,2082,0,0,0,0,0,2090,0,0,0,0,6,194,856,0,256,0,2,258,856,0,256,0,4,266,856,0,256,0,0,306,856,0,256,0,6,742,1112,0,256,0,0",
   "2,-3,-1,5:2064,0,0,0,0,0,200,856,0,256,0,6,228,856,0,256,0,2,232,856,0,256,0,4,240,856,0,256,0,2,328,856,0,256,0,6:1383,0,0,0,0,3,199,856,0,256,0,7,227,856,0,256,0,1,235,856,0,256,0,5,239,856,0,256,0,1,327,856,0,256,0,7:736,0,0,0,0,2,1380,0,0,0,0,6,1384,0,0,0,0,0,1388,0,0,0,0,6,2108,0,0,0,0,2,2112,0,0,0,0,6,220,856,0,256,0,2,236,856,0,256,0,4:735,0,0,0,0,1,739,0,0,0,0,5,743,0,0,0,0,3,747,0,0,0,0,5,1379,0,0,0,0,1,1387,0,0,0,0,7,1415,0,0,0,0,3,1419,0,0,0,0,5,1431,0,0,0,0,3,2107,0,0,0,0,7,2111,0,0,0,0,1,219,856,0,256,0,7:1393,0,0,0,0,3,2065,0,0,0,0,5,197,856,0,256,0,3,201,856,0,256,0,5,325,856,0,256,0,3,329,856,0,256,0,5:1382,0,0,0,0,2,1390,0,0,0,0,6,1394,0,0,0,0,0,1402,0,0,0,0,6,2066,0,0,0,0,0,198,856,0,256,0,4,202,856,0,256,0,0,326,856,0,256,0,4,330,856,0,256,0,0:1381,0,0,0,0,1,1385,0,0,0,0,5,1389,0,0,0,0,1,1401,0,0,0,0,7,2105,0,0,0,0,3,2113,0,0,0,0,5,217,856,0,256,0,3:742,0,0,0,0,2,1386,0,0,0,0,4,1414,0,0,0,0,2,1422,0,0,0,0,6,1430,0,0,0,0,2,2106,0,0,0,0,4,2114,0,0,0,0,0,218,856,0,256,0,4:1392,0,0,0,0,2,2068,0,0,0,0,6,2072,0,0,0,0,0,2076,0,0,0,0,6,192,856,0,256,0,0,196,856,0,256,0,4,324,856,0,256,0,2,332,856,0,256,0,6:1391,0,0,0,0,1,1395,0,0,0,0,5,1399,0,0,0,0,3,1403,0,0,0,0,5,2067,0,0,0,0,1,2075,0,0,0,0,7,2103,0,0,0,0,3,203,856,0,256,0,5,215,856,0,256,0,3,323,856,0,256,0,7,331,856,0,256,0,1:1396,0,0,0,0,0,1400,0,0,0,0,4,1404,0,0,0,0,0,2104,0,0,0,0,4,204,856,0,256,0,0,216,856,0,256,0,4:1411,0,0,0,0,3,1423,0,0,0,0,5,1427,0,0,0,0,3,2115,0,0,0,0,5:2069,0,0,0,0,1,2073,0,0,0,0,5,2077,0,0,0,0,1,2089,0,0,0,0,7,193,856,0,256,0,1,305,856,0,256,0,7,321,856,0,256,0,3,333,856,0,256,0,5:1398,0,0,0,0,2,2074,0,0,0,0,4,2102,0,0,0,0,2,206,856,0,256,0,6,214,856,0,256,0,2,322,856,0,256,0,4,334,856,0,256,0,0:1397,0,0,0,0,1,1405,0,0,0,0,5,1409,0,0,0,0,3,2101,0,0,0,0,7,205,856,0,256,0,1,213,856,0,256,0,7:1406,0,0,0,0,0,1410,0,0,0,0,4,1426,0,0,0,0,2",
   "2,-2,0,4:740,0,0,0,0,0,744,0,0,0,0,4,748,0,0,0,0,0,1416,0,0,0,0,4,1420,0,0,0,0,0,1432,0,0,0,0,4:755,0,0,0,0,3,1319,0,0,0,0,5,1323,0,0,0,0,3,1447,0,0,0,0,5:396,0,0,0,0,2,756,0,0,0,0,4,1320,0,0,0,0,0,1324,0,0,0,0,4,1448,0,0,0,0,0,1456,0,0,0,0,6:395,0,0,0,0,1,1455,0,0,0,0,7:741,0,0,0,0,1,749,0,0,0,0,5,753,0,0,0,0,3,1413,0,0,0,0,7,1421,0,0,0,0,1,1429,0,0,0,0,7:750,0,0,0,0,0,754,0,0,0,0,4,1322,0,0,0,0,2:1321,0,0,0,0,1,1449,0,0,0,0,5,1453,0,0,0,0,3,1457,0,0,0,0,5:1450,0,0,0,0,0,1454,0,0,0,0,4,1458,0,0,0,0,0,-78,632,32,256,0,6:752,0,0,0,0,2,1412,0,0,0,0,4,1424,0,0,0,0,0,1428,0,0,0,0,4,2116,0,0,0,0,0,-100,632,32,256,0,6:751,0,0,0,0,1,-101,632,32,256,0,7:1452,0,0,0,0,2,-88,632,32,256,0,6:1451,0,0,0,0,1,1459,0,0,0,0,5,1463,0,0,0,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:1425,0,0,0,0,1,2117,0,0,0,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:1462,0,0,0,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "2,-1,1,3:776,0,0,0,0,2,1468,0,0,0,0,6:775,0,0,0,0,1,783,0,0,0,0,5,787,0,0,0,0,3,1467,0,0,0,0,7,1475,0,0,0,0,3,1479,0,0,0,0,5:784,0,0,0,0,0,788,0,0,0,0,4,796,0,0,0,0,2,1476,0,0,0,0,4,1480,0,0,0,0,0,1488,0,0,0,0,6:795,0,0,0,0,1,1487,0,0,0,0,7:1465,0,0,0,0,3,1469,0,0,0,0,5,1473,0,0,0,0,3,-111,632,32,256,0,7:786,0,0,0,0,2,1466,0,0,0,0,4,1470,0,0,0,0,0,1474,0,0,0,0,4:785,0,0,0,0,1,1481,0,0,0,0,5,1485,0,0,0,0,3,1489,0,0,0,0,5:1482,0,0,0,0,0,1486,0,0,0,0,4,1490,0,0,0,0,0,-78,632,32,256,0,6:1460,0,0,0,0,0,1464,0,0,0,0,4,1472,0,0,0,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:1471,0,0,0,0,1,-101,632,32,256,0,7:1484,0,0,0,0,2,-88,632,32,256,0,6:1483,0,0,0,0,1,1491,0,0,0,0,5,1495,0,0,0,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:1461,0,0,0,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:1494,0,0,0,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "2,0,2,2:804,0,0,0,0,2,1500,0,0,0,0,6:803,0,0,0,0,1,867,0,0,0,0,5,871,0,0,0,0,3,1499,0,0,0,0,7,1507,0,0,0,0,3,1511,0,0,0,0,5:868,0,0,0,0,0,872,0,0,0,0,4,880,0,0,0,0,2,1508,0,0,0,0,4,1512,0,0,0,0,0,1520,0,0,0,0,6,-104,664,0,256,0,2:879,0,0,0,0,1,1519,0,0,0,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:1497,0,0,0,0,3,1501,0,0,0,0,5,1505,0,0,0,0,3,-111,632,32,256,0,7:870,0,0,0,0,2,1498,0,0,0,0,4,1502,0,0,0,0,0,1506,0,0,0,0,4:869,0,0,0,0,1,1513,0,0,0,0,5,1517,0,0,0,0,3,1521,0,0,0,0,5,-83,664,0,256,0,3:1514,0,0,0,0,0,1518,0,0,0,0,4,1522,0,0,0,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:1492,0,0,0,0,0,1496,0,0,0,0,4,1504,0,0,0,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:1503,0,0,0,0,1,-165,664,0,256,0,7:1516,0,0,0,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:1515,0,0,0,0,1,1523,0,0,0,0,5,1527,0,0,0,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:1493,0,0,0,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:1526,0,0,0,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "2,1,3,1:888,0,0,0,0,2,-128,664,0,256,0,6,-100,664,0,256,0,0,-92,664,0,256,0,4,-88,664,0,256,0,0,0,664,0,256,0,6:887,0,0,0,0,1,895,0,0,0,0,5,899,0,0,0,0,3,907,0,0,0,0,5,1531,0,0,0,0,3,-129,664,0,256,0,7,-125,664,0,256,0,3,-1,664,0,256,0,7,3,664,0,256,0,3:896,0,0,0,0,0,900,0,0,0,0,4,904,0,0,0,0,2,908,0,0,0,0,4,1532,0,0,0,0,0,1540,0,0,0,0,6,1568,0,0,0,0,2,-124,664,0,256,0,4,-112,664,0,256,0,2,-4,664,0,256,0,6,4,664,0,256,0,0:903,0,0,0,0,1,1539,0,0,0,0,7,1567,0,0,0,0,1,-121,664,0,256,0,5,-113,664,0,256,0,1,-5,664,0,256,0,7,7,664,0,256,0,3:1529,0,0,0,0,3,-127,664,0,256,0,5,-99,664,0,256,0,1,-95,664,0,256,0,7,-87,664,0,256,0,1,1,664,0,256,0,5:898,0,0,0,0,2,1530,0,0,0,0,4,-130,664,0,256,0,2,-126,664,0,256,0,4,-2,664,0,256,0,2,2,664,0,256,0,4:897,0,0,0,0,1,1533,0,0,0,0,5,1537,0,0,0,0,3,1541,0,0,0,0,5,-135,664,0,256,0,3,-131,664,0,256,0,7,-3,664,0,256,0,1,5,664,0,256,0,5:1534,0,0,0,0,0,1538,0,0,0,0,4,1542,0,0,0,0,0,1554,0,0,0,0,6,-134,664,0,256,0,0,-22,664,0,256,0,6,-6,664,0,256,0,2,6,664,0,256,0,4:1524,0,0,0,0,0,1528,0,0,0,0,4,-144,664,0,256,0,0,-96,664,0,256,0,4,-80,664,0,256,0,0:-137,664,0,256,0,3:1536,0,0,0,0,2,-136,664,0,256,0,4,-132,664,0,256,0,2,-68,664,0,256,0,6:1535,0,0,0,0,1,1543,0,0,0,0,5,1547,0,0,0,0,3,1555,0,0,0,0,5,-133,664,0,256,0,1,-69,664,0,256,0,7,-61,664,0,256,0,3,-21,664,0,256,0,5,399,920,0,256,0,3:1525,0,0,0,0,1,-143,664,0,256,0,5,-139,664,0,256,0,3,-79,664,0,256,0,5:-142,664,0,256,0,0,-138,664,0,256,0,4,-78,664,0,256,0,0,366,888,32,256,0,6:-71,664,0,256,0,3,-67,664,0,256,0,5,-63,664,0,256,0,3,365,888,32,256,0,7,817,1176,0,256,0,3:1546,0,0,0,0,2,-70,664,0,256,0,4,-66,664,0,256,0,0,-62,664,0,256,0,4,398,920,0,256,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "2,2,4,0:1564,0,0,0,0,2,-120,664,0,256,0,4,-116,664,0,256,0,2,8,664,0,256,0,4:1559,0,0,0,0,3,1563,0,0,0,0,7,-117,664,0,256,0,1:1560,0,0,0,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:1549,0,0,0,0,3,1553,0,0,0,0,7,1557,0,0,0,0,3,-23,664,0,256,0,7,-19,664,0,256,0,3,-7,664,0,256,0,7:1550,0,0,0,0,0,1558,0,0,0,0,4,1562,0,0,0,0,2,-26,664,0,256,0,6,-18,664,0,256,0,0,-10,664,0,256,0,6:1561,0,0,0,0,1,-27,664,0,256,0,7,-15,664,0,256,0,3,-11,664,0,256,0,7,405,920,0,256,0,3,413,-32,952,0,256,5:-14,664,0,256,0,0,406,920,0,256,0,4,410,-32,952,0,256,2,414,-32,952,0,256,4:1544,0,0,0,0,0,1548,0,0,0,0,4,1552,0,0,0,0,2,1556,0,0,0,0,4,-60,664,0,256,0,0,-52,664,0,256,0,6,-24,664,0,256,0,2,-20,664,0,256,0,4,-8,664,0,256,0,2,396,920,0,256,0,6,400,920,0,256,0,0,812,1176,0,256,0,6:1551,0,0,0,0,1,-53,664,0,256,0,7,-25,664,0,256,0,1,-17,664,0,256,0,5,-9,664,0,256,0,1,395,920,0,256,0,7,403,920,0,256,0,3,811,1176,0,256,0,7:-28,664,0,256,0,2,-16,664,0,256,0,4,-12,664,0,256,0,2,404,920,0,256,0,4:-33,664,0,256,0,3,-29,664,0,256,0,7,-13,664,0,256,0,1:1545,0,0,0,0,1,-59,664,0,256,0,5,-55,664,0,256,0,3,-51,664,0,256,0,5,397,920,0,256,0,1,401,920,0,256,0,5,813,1176,0,256,0,1,829,1176,0,256,0,7:-58,664,0,256,0,0,-54,664,0,256,0,4,-50,664,0,256,0,0,-38,664,0,256,0,6,394,920,0,256,0,2,402,920,0,256,0,4,810,1176,0,256,0,2:-43,664,0,256,0,3,-39,664,0,256,0,7,-35,664,0,256,0,3,393,920,0,256,0,7,797,1176,0,256,0,3,809,1176,0,256,0,7:-42,664,0,256,0,0,-34,664,0,256,0,4,-30,664,0,256,0,2,390,920,0,256,0,6,798,1176,0,256,0,0,806,1176,0,256,0,6",
   "2,3,5,-1:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-32,664,0,256,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-31,664,0,256,0,1,389,920,0,256,0,7,801,1176,0,256,0,3,805,1176,0,256,0,7,929,1176,0,256,0,3,-15,-32,696,0,256,5:802,1176,0,256,0,0,930,1176,0,256,0,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "2,4,5,-2:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "2,5,5,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "2,5,5,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "2,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "3,-5,-5,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "3,-5,-4,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "3,-5,-3,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:1271,1368,0,256,0,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,1272,1368,0,256,0,0,1276,1368,0,256,0,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,1275,1368,0,256,0,7:1281,1368,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:1270,1368,0,256,0,2,1278,1368,0,256,0,6,1282,1368,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:1269,1368,0,256,0,1,1273,1368,0,256,0,5,1277,1368,0,256,0,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,1274,1368,0,256,0,4:1280,1368,0,256,0,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:1279,1368,0,256,0,1,1283,1368,0,256,0,5,1291,1368,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:1284,1368,0,256,0,0,1288,1368,0,256,0,6,1292,1368,0,256,0,0,-460,32,-56,0,256,4:683,1112,0,256,0,3,1287,1368,0,256,0,7,1355,1368,0,256,0,3:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:1290,1368,0,256,0,2,-450,32,-56,0,256,4:693,1112,0,256,0,3,1285,1368,0,256,0,5,1289,1368,0,256,0,1,1293,1368,0,256,0,5:682,1112,0,256,0,2,690,1112,0,256,0,6,694,1112,0,256,0,0,1286,1368,0,256,0,4,1294,1368,0,256,0,0,1342,1368,0,256,0,6,1354,1368,0,256,0,2,1358,1368,0,256,0,6",
   "3,-5,-2,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:187,856,0,256,0,3,-469,32,-56,0,256,7:-164,600,0,256,0,2,184,856,0,256,0,6,188,856,0,256,0,0,248,856,0,256,0,6:-165,600,0,256,0,1,-161,600,0,256,0,5,183,856,0,256,0,1,231,856,0,256,0,5,247,856,0,256,0,1:253,856,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:186,856,0,256,0,2,250,856,0,256,0,6,254,856,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:185,856,0,256,0,1,189,856,0,256,0,5,249,856,0,256,0,1,-459,32,-56,0,256,7:190,856,0,256,0,0:252,856,0,256,0,2,-456,32,-56,0,256,6,684,1112,0,256,0,0,688,1112,0,256,0,6,1356,1368,0,256,0,0:251,856,0,256,0,1,255,856,0,256,0,5,263,856,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,687,1112,0,256,0,7,1335,1368,0,256,0,3:256,856,0,256,0,0,260,856,0,256,0,6,264,856,0,256,0,0,-460,32,-56,0,256,4,1336,1368,0,256,0,0:-153,600,0,256,0,3,191,856,0,256,0,5,195,856,0,256,0,3,259,856,0,256,0,7:681,1112,0,256,0,1,685,1112,0,256,0,5,689,1112,0,256,0,1,1341,1368,0,256,0,7,1345,1368,0,256,0,3,1353,1368,0,256,0,7,1357,1368,0,256,0,1:262,856,0,256,0,2,686,1112,0,256,0,4,1334,1368,0,256,0,2,1338,1368,0,256,0,6,1346,1368,0,256,0,0,1350,1368,0,256,0,6:-143,600,0,256,0,3,257,856,0,256,0,5,261,856,0,256,0,1,265,856,0,256,0,5,741,1112,0,256,0,3,1333,1368,0,256,0,7,1337,1368,0,256,0,1,1349,1368,0,256,0,7:-154,600,0,256,0,2,-146,600,0,256,0,6,-142,600,0,256,0,0,-134,600,0,256,0,6,194,856,0,256,0,2,258,856,0,256,0,4,266,856,0,256,0,0,306,856,0,256,0,6,742,1112,0,256,0,0",
   "3,-4,-1,5:-160,600,0,256,0,0,200,856,0,256,0,6,228,856,0,256,0,2,232,856,0,256,0,4,240,856,0,256,0,2,328,856,0,256,0,6:-329,344,0,256,0,3,199,856,0,256,0,7,227,856,0,256,0,1,235,856,0,256,0,5,239,856,0,256,0,1,327,856,0,256,0,7:2080,0,0,0,0,2,-332,344,0,256,0,6,-328,344,0,256,0,0,-324,344,0,256,0,6,-116,600,0,256,0,2,-112,600,0,256,0,6,220,856,0,256,0,2,236,856,0,256,0,4:2079,0,0,0,0,1,2083,0,0,0,0,5,2087,0,0,0,0,3,2091,0,0,0,0,5,-333,344,0,256,0,1,-325,344,0,256,0,7,-297,344,0,256,0,3,-293,344,0,256,0,5,-281,344,0,256,0,3,-117,600,0,256,0,7,-113,600,0,256,0,1,219,856,0,256,0,7:-319,344,0,256,0,3,-159,600,0,256,0,5,197,856,0,256,0,3,201,856,0,256,0,5,325,856,0,256,0,3,329,856,0,256,0,5:-330,344,0,256,0,2,-322,344,0,256,0,6,-318,344,0,256,0,0,-310,344,0,256,0,6,-158,600,0,256,0,0,198,856,0,256,0,4,202,856,0,256,0,0,326,856,0,256,0,4,330,856,0,256,0,0:-331,344,0,256,0,1,-327,344,0,256,0,5,-323,344,0,256,0,1,-311,344,0,256,0,7,-119,600,0,256,0,3,-111,600,0,256,0,5,217,856,0,256,0,3:2086,0,0,0,0,2,-326,344,0,256,0,4,-298,344,0,256,0,2,-290,344,0,256,0,6,-282,344,0,256,0,2,-118,600,0,256,0,4,-110,600,0,256,0,0,218,856,0,256,0,4:-320,344,0,256,0,2,-156,600,0,256,0,6,-152,600,0,256,0,0,-148,600,0,256,0,6,192,856,0,256,0,0,196,856,0,256,0,4,324,856,0,256,0,2,332,856,0,256,0,6:-321,344,0,256,0,1,-317,344,0,256,0,5,-313,344,0,256,0,3,-309,344,0,256,0,5,-157,600,0,256,0,1,-149,600,0,256,0,7,-121,600,0,256,0,3,203,856,0,256,0,5,215,856,0,256,0,3,323,856,0,256,0,7,331,856,0,256,0,1:-316,344,0,256,0,0,-312,344,0,256,0,4,-308,344,0,256,0,0,-120,600,0,256,0,4,204,856,0,256,0,0,216,856,0,256,0,4:-301,344,0,256,0,3,-289,344,0,256,0,5,-285,344,0,256,0,3,-109,600,0,256,0,5:-155,600,0,256,0,1,-151,600,0,256,0,5,-147,600,0,256,0,1,-135,600,0,256,0,7,193,856,0,256,0,1,305,856,0,256,0,7,321,856,0,256,0,3,333,856,0,256,0,5:-314,344,0,256,0,2,-150,600,0,256,0,4,-122,600,0,256,0,2,206,856,0,256,0,6,214,856,0,256,0,2,322,856,0,256,0,4,334,856,0,256,0,0:-315,344,0,256,0,1,-307,344,0,256,0,5,-303,344,0,256,0,3,-123,600,0,256,0,7,205,856,0,256,0,1,213,856,0,256,0,7:-306,344,0,256,0,0,-302,344,0,256,0,4,-286,344,0,256,0,2",
   "3,-3,0,5:2084,0,0,0,0,0,2088,0,0,0,0,4,2092,0,0,0,0,0,-296,344,0,256,0,4,-292,344,0,256,0,0,-280,344,0,256,0,4:2099,0,0,0,0,3,-393,344,0,256,0,5,-389,344,0,256,0,3,-265,344,0,256,0,5:1408,0,0,0,0,2,2100,0,0,0,0,4,-392,344,0,256,0,0,-388,344,0,256,0,4,-264,344,0,256,0,0,-256,376,32,256,0,6:1407,0,0,0,0,1,-257,376,32,256,0,7:2085,0,0,0,0,1,2093,0,0,0,0,5,2097,0,0,0,0,3,-299,344,0,256,0,7,-291,344,0,256,0,1,-283,344,0,256,0,7:2094,0,0,0,0,0,2098,0,0,0,0,4,-390,344,0,256,0,2:-391,344,0,256,0,1,-263,344,0,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:2096,0,0,0,0,2,-300,344,0,256,0,4,-288,344,0,256,0,0,-284,344,0,256,0,4,-108,600,0,256,0,0,-100,632,32,256,0,6:2095,0,0,0,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-287,344,0,256,0,1,-107,600,0,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "3,-2,1,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "3,-1,2,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "3,0,3,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "3,1,4,2:-548,152,0,256,0,2,-276,376,32,256,0,6:-549,152,0,256,0,1,-485,152,0,256,0,5,-481,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-484,152,0,256,0,0,-480,152,0,256,0,4,-472,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-320,408,0,256,0,6,-104,664,0,256,0,2:-473,152,0,256,0,1,-321,408,0,256,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-482,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-483,152,0,256,0,1,-263,376,32,256,0,5,-323,408,0,256,0,3,-319,408,0,256,0,5,-83,664,0,256,0,3:-326,408,0,256,0,0,-322,408,0,256,0,4,-318,408,0,256,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:-273,376,32,256,0,1,-165,664,0,256,0,7:-324,408,0,256,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:-325,408,0,256,0,1,-317,408,0,256,0,5,-313,408,0,256,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:-314,408,0,256,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "3,2,5,1:-464,152,0,256,0,2,-128,664,0,256,0,6,-100,664,0,256,0,0,-92,664,0,256,0,4,-88,664,0,256,0,0,0,664,0,256,0,6:-465,152,0,256,0,1,-457,152,0,256,0,5,-453,152,0,256,0,3,-445,152,0,256,0,5,-309,408,0,256,0,3,-129,664,0,256,0,7,-125,664,0,256,0,3,-1,664,0,256,0,7,3,664,0,256,0,3:-456,152,0,256,0,0,-452,152,0,256,0,4,-448,152,0,256,0,2,-444,152,0,256,0,4,-308,408,0,256,0,0,-300,408,0,256,0,6,-272,408,0,256,0,2,-124,664,0,256,0,4,-112,664,0,256,0,2,-4,664,0,256,0,6,4,664,0,256,0,0:-449,152,0,256,0,1,-301,408,0,256,0,7,-273,408,0,256,0,1,-121,664,0,256,0,5,-113,664,0,256,0,1,-5,664,0,256,0,7,7,664,0,256,0,3:-311,408,0,256,0,3,-127,664,0,256,0,5,-99,664,0,256,0,1,-95,664,0,256,0,7,-87,664,0,256,0,1,1,664,0,256,0,5:-454,152,0,256,0,2,-310,408,0,256,0,4,-130,664,0,256,0,2,-126,664,0,256,0,4,-2,664,0,256,0,2,2,664,0,256,0,4:-455,152,0,256,0,1,-307,408,0,256,0,5,-303,408,0,256,0,3,-299,408,0,256,0,5,-135,664,0,256,0,3,-131,664,0,256,0,7,-3,664,0,256,0,1,5,664,0,256,0,5:-306,408,0,256,0,0,-302,408,0,256,0,4,-298,408,0,256,0,0,-286,408,0,256,0,6,-134,664,0,256,0,0,-22,664,0,256,0,6,-6,664,0,256,0,2,6,664,0,256,0,4:-316,408,0,256,0,0,-312,408,0,256,0,4,-144,664,0,256,0,0,-96,664,0,256,0,4,-80,664,0,256,0,0:-137,664,0,256,0,3:-304,408,0,256,0,2,-136,664,0,256,0,4,-132,664,0,256,0,2,-68,664,0,256,0,6:-305,408,0,256,0,1,-297,408,0,256,0,5,-293,408,0,256,0,3,-285,408,0,256,0,5,-133,664,0,256,0,1,-69,664,0,256,0,7,-61,664,0,256,0,3,-21,664,0,256,0,5,399,920,0,256,0,3:-315,408,0,256,0,1,-143,664,0,256,0,5,-139,664,0,256,0,3,-79,664,0,256,0,5:-142,664,0,256,0,0,-138,664,0,256,0,4,-78,664,0,256,0,0,366,888,32,256,0,6:-71,664,0,256,0,3,-67,664,0,256,0,5,-63,664,0,256,0,3,365,888,32,256,0,7,817,1176,0,256,0,3:-294,408,0,256,0,2,-70,664,0,256,0,4,-66,664,0,256,0,0,-62,664,0,256,0,4,398,920,0,256,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "3,3,5,0:-276,408,0,256,0,2,-120,664,0,256,0,4,-116,664,0,256,0,2,8,664,0,256,0,4:-281,408,0,256,0,3,-277,408,0,256,0,7,-117,664,0,256,0,1:-280,408,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-291,408,0,256,0,3,-287,408,0,256,0,7,-283,408,0,256,0,3,-23,664,0,256,0,7,-19,664,0,256,0,3,-7,664,0,256,0,7:-290,408,0,256,0,0,-282,408,0,256,0,4,-278,408,0,256,0,2,-26,664,0,256,0,6,-18,664,0,256,0,0,-10,664,0,256,0,6:-279,408,0,256,0,1,-27,664,0,256,0,7,-15,664,0,256,0,3,-11,664,0,256,0,7,405,920,0,256,0,3,413,-32,952,0,256,5:-14,664,0,256,0,0,406,920,0,256,0,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-296,408,0,256,0,0,-292,408,0,256,0,4,-288,408,0,256,0,2,-284,408,0,256,0,4,-60,664,0,256,0,0,-52,664,0,256,0,6,-24,664,0,256,0,2,-20,664,0,256,0,4,-8,664,0,256,0,2,396,920,0,256,0,6,400,920,0,256,0,0,812,1176,0,256,0,6:-289,408,0,256,0,1,-53,664,0,256,0,7,-25,664,0,256,0,1,-17,664,0,256,0,5,-9,664,0,256,0,1,395,920,0,256,0,7,403,920,0,256,0,3,811,1176,0,256,0,7:-28,664,0,256,0,2,-16,664,0,256,0,4,-12,664,0,256,0,2,404,920,0,256,0,4:-33,664,0,256,0,3,-29,664,0,256,0,7,-13,664,0,256,0,1:-295,408,0,256,0,1,-59,664,0,256,0,5,-55,664,0,256,0,3,-51,664,0,256,0,5,397,920,0,256,0,1,401,920,0,256,0,5,813,1176,0,256,0,1,829,1176,0,256,0,7:-58,664,0,256,0,0,-54,664,0,256,0,4,-50,664,0,256,0,0,-38,664,0,256,0,6,394,920,0,256,0,2,402,920,0,256,0,4,810,1176,0,256,0,2:-43,664,0,256,0,3,-39,664,0,256,0,7,-35,664,0,256,0,3,393,920,0,256,0,7,797,1176,0,256,0,3,809,1176,0,256,0,7:-42,664,0,256,0,0,-34,664,0,256,0,4,-30,664,0,256,0,2,390,920,0,256,0,6,798,1176,0,256,0,0,806,1176,0,256,0,6",
   "3,4,5,-1:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-32,664,0,256,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-31,664,0,256,0,1,389,920,0,256,0,7,801,1176,0,256,0,3,805,1176,0,256,0,7,929,1176,0,256,0,3,-15,-32,696,0,256,5:802,1176,0,256,0,0,930,1176,0,256,0,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "3,5,5,-2:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "3,5,5,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "3,5,5,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "3,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "4,-5,-5,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "4,-5,-4,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "4,-5,-3,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:1271,1368,0,256,0,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,1272,1368,0,256,0,0,1276,1368,0,256,0,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,1275,1368,0,256,0,7:1281,1368,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:1270,1368,0,256,0,2,1278,1368,0,256,0,6,1282,1368,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:1269,1368,0,256,0,1,1273,1368,0,256,0,5,1277,1368,0,256,0,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,1274,1368,0,256,0,4:1280,1368,0,256,0,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:1279,1368,0,256,0,1,1283,1368,0,256,0,5,1291,1368,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:1284,1368,0,256,0,0,1288,1368,0,256,0,6,1292,1368,0,256,0,0,-460,32,-56,0,256,4:683,1112,0,256,0,3,1287,1368,0,256,0,7,1355,1368,0,256,0,3:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:1290,1368,0,256,0,2,-450,32,-56,0,256,4:693,1112,0,256,0,3,1285,1368,0,256,0,5,1289,1368,0,256,0,1,1293,1368,0,256,0,5:682,1112,0,256,0,2,690,1112,0,256,0,6,694,1112,0,256,0,0,1286,1368,0,256,0,4,1294,1368,0,256,0,0,1342,1368,0,256,0,6,1354,1368,0,256,0,2,1358,1368,0,256,0,6",
   "4,-5,-2,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:187,856,0,256,0,3,-469,32,-56,0,256,7:-164,600,0,256,0,2,184,856,0,256,0,6,188,856,0,256,0,0,248,856,0,256,0,6:-165,600,0,256,0,1,-161,600,0,256,0,5,183,856,0,256,0,1,231,856,0,256,0,5,247,856,0,256,0,1:253,856,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:186,856,0,256,0,2,250,856,0,256,0,6,254,856,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:185,856,0,256,0,1,189,856,0,256,0,5,249,856,0,256,0,1,-459,32,-56,0,256,7:190,856,0,256,0,0:252,856,0,256,0,2,-456,32,-56,0,256,6,684,1112,0,256,0,0,688,1112,0,256,0,6,1356,1368,0,256,0,0:251,856,0,256,0,1,255,856,0,256,0,5,263,856,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,687,1112,0,256,0,7,1335,1368,0,256,0,3:256,856,0,256,0,0,260,856,0,256,0,6,264,856,0,256,0,0,-460,32,-56,0,256,4,1336,1368,0,256,0,0:-153,600,0,256,0,3,191,856,0,256,0,5,195,856,0,256,0,3,259,856,0,256,0,7:681,1112,0,256,0,1,685,1112,0,256,0,5,689,1112,0,256,0,1,1341,1368,0,256,0,7,1345,1368,0,256,0,3,1353,1368,0,256,0,7,1357,1368,0,256,0,1:262,856,0,256,0,2,686,1112,0,256,0,4,1334,1368,0,256,0,2,1338,1368,0,256,0,6,1346,1368,0,256,0,0,1350,1368,0,256,0,6:-143,600,0,256,0,3,257,856,0,256,0,5,261,856,0,256,0,1,265,856,0,256,0,5,741,1112,0,256,0,3,1333,1368,0,256,0,7,1337,1368,0,256,0,1,1349,1368,0,256,0,7:-154,600,0,256,0,2,-146,600,0,256,0,6,-142,600,0,256,0,0,-134,600,0,256,0,6,194,856,0,256,0,2,258,856,0,256,0,4,266,856,0,256,0,0,306,856,0,256,0,6,742,1112,0,256,0,0",
   "4,-5,-1,5:-160,600,0,256,0,0,200,856,0,256,0,6,228,856,0,256,0,2,232,856,0,256,0,4,240,856,0,256,0,2,328,856,0,256,0,6:-329,344,0,256,0,3,199,856,0,256,0,7,227,856,0,256,0,1,235,856,0,256,0,5,239,856,0,256,0,1,327,856,0,256,0,7:-488,88,0,256,0,2,-332,344,0,256,0,6,-328,344,0,256,0,0,-324,344,0,256,0,6,-116,600,0,256,0,2,-112,600,0,256,0,6,220,856,0,256,0,2,236,856,0,256,0,4:-489,88,0,256,0,1,-485,88,0,256,0,5,-481,88,0,256,0,3,-477,88,0,256,0,5,-333,344,0,256,0,1,-325,344,0,256,0,7,-297,344,0,256,0,3,-293,344,0,256,0,5,-281,344,0,256,0,3,-117,600,0,256,0,7,-113,600,0,256,0,1,219,856,0,256,0,7:-319,344,0,256,0,3,-159,600,0,256,0,5,197,856,0,256,0,3,201,856,0,256,0,5,325,856,0,256,0,3,329,856,0,256,0,5:-330,344,0,256,0,2,-322,344,0,256,0,6,-318,344,0,256,0,0,-310,344,0,256,0,6,-158,600,0,256,0,0,198,856,0,256,0,4,202,856,0,256,0,0,326,856,0,256,0,4,330,856,0,256,0,0:-331,344,0,256,0,1,-327,344,0,256,0,5,-323,344,0,256,0,1,-311,344,0,256,0,7,-119,600,0,256,0,3,-111,600,0,256,0,5,217,856,0,256,0,3:-482,88,0,256,0,2,-326,344,0,256,0,4,-298,344,0,256,0,2,-290,344,0,256,0,6,-282,344,0,256,0,2,-118,600,0,256,0,4,-110,600,0,256,0,0,218,856,0,256,0,4:-320,344,0,256,0,2,-156,600,0,256,0,6,-152,600,0,256,0,0,-148,600,0,256,0,6,192,856,0,256,0,0,196,856,0,256,0,4,324,856,0,256,0,2,332,856,0,256,0,6:-321,344,0,256,0,1,-317,344,0,256,0,5,-313,344,0,256,0,3,-309,344,0,256,0,5,-157,600,0,256,0,1,-149,600,0,256,0,7,-121,600,0,256,0,3,203,856,0,256,0,5,215,856,0,256,0,3,323,856,0,256,0,7,331,856,0,256,0,1:-316,344,0,256,0,0,-312,344,0,256,0,4,-308,344,0,256,0,0,-120,600,0,256,0,4,204,856,0,256,0,0,216,856,0,256,0,4:-301,344,0,256,0,3,-289,344,0,256,0,5,-285,344,0,256,0,3,-109,600,0,256,0,5:-155,600,0,256,0,1,-151,600,0,256,0,5,-147,600,0,256,0,1,-135,600,0,256,0,7,193,856,0,256,0,1,305,856,0,256,0,7,321,856,0,256,0,3,333,856,0,256,0,5:-314,344,0,256,0,2,-150,600,0,256,0,4,-122,600,0,256,0,2,206,856,0,256,0,6,214,856,0,256,0,2,322,856,0,256,0,4,334,856,0,256,0,0:-315,344,0,256,0,1,-307,344,0,256,0,5,-303,344,0,256,0,3,-123,600,0,256,0,7,205,856,0,256,0,1,213,856,0,256,0,7:-306,344,0,256,0,0,-302,344,0,256,0,4,-286,344,0,256,0,2",
   "4,-4,0,5:-484,88,0,256,0,0,-480,88,0,256,0,4,-476,88,0,256,0,0,-296,344,0,256,0,4,-292,344,0,256,0,0,-280,344,0,256,0,4:-469,88,0,256,0,3,-393,344,0,256,0,5,-389,344,0,256,0,3,-265,344,0,256,0,5:-392,-168,0,256,0,2,-468,88,0,256,0,4,-392,344,0,256,0,0,-388,344,0,256,0,4,-264,344,0,256,0,0,-256,376,32,256,0,6:-393,-168,0,256,0,1,-257,376,32,256,0,7:-483,88,0,256,0,1,-475,88,0,256,0,5,-471,88,0,256,0,3,-299,344,0,256,0,7,-291,344,0,256,0,1,-283,344,0,256,0,7:-474,88,0,256,0,0,-470,88,0,256,0,4,-390,344,0,256,0,2:-391,344,0,256,0,1,-263,344,0,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-472,88,0,256,0,2,-300,344,0,256,0,4,-288,344,0,256,0,0,-284,344,0,256,0,4,-108,600,0,256,0,0,-100,632,32,256,0,6:-473,88,0,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-287,344,0,256,0,1,-107,600,0,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,-3,1,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,-2,2,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,-1,3,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,0,4,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,1,5,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "4,2,5,2:-548,152,0,256,0,2,-276,376,32,256,0,6:-549,152,0,256,0,1,-485,152,0,256,0,5,-481,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-484,152,0,256,0,0,-480,152,0,256,0,4,-472,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-320,408,0,256,0,6,-104,664,0,256,0,2:-473,152,0,256,0,1,-321,408,0,256,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-482,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-483,152,0,256,0,1,-263,376,32,256,0,5,-323,408,0,256,0,3,-319,408,0,256,0,5,-83,664,0,256,0,3:-326,408,0,256,0,0,-322,408,0,256,0,4,-318,408,0,256,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:-273,376,32,256,0,1,-165,664,0,256,0,7:-324,408,0,256,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:-325,408,0,256,0,1,-317,408,0,256,0,5,-313,408,0,256,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:-314,408,0,256,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "4,3,5,1:-464,152,0,256,0,2,-128,664,0,256,0,6,-100,664,0,256,0,0,-92,664,0,256,0,4,-88,664,0,256,0,0,0,664,0,256,0,6:-465,152,0,256,0,1,-457,152,0,256,0,5,-453,152,0,256,0,3,-445,152,0,256,0,5,-309,408,0,256,0,3,-129,664,0,256,0,7,-125,664,0,256,0,3,-1,664,0,256,0,7,3,664,0,256,0,3:-456,152,0,256,0,0,-452,152,0,256,0,4,-448,152,0,256,0,2,-444,152,0,256,0,4,-308,408,0,256,0,0,-300,408,0,256,0,6,-272,408,0,256,0,2,-124,664,0,256,0,4,-112,664,0,256,0,2,-4,664,0,256,0,6,4,664,0,256,0,0:-449,152,0,256,0,1,-301,408,0,256,0,7,-273,408,0,256,0,1,-121,664,0,256,0,5,-113,664,0,256,0,1,-5,664,0,256,0,7,7,664,0,256,0,3:-311,408,0,256,0,3,-127,664,0,256,0,5,-99,664,0,256,0,1,-95,664,0,256,0,7,-87,664,0,256,0,1,1,664,0,256,0,5:-454,152,0,256,0,2,-310,408,0,256,0,4,-130,664,0,256,0,2,-126,664,0,256,0,4,-2,664,0,256,0,2,2,664,0,256,0,4:-455,152,0,256,0,1,-307,408,0,256,0,5,-303,408,0,256,0,3,-299,408,0,256,0,5,-135,664,0,256,0,3,-131,664,0,256,0,7,-3,664,0,256,0,1,5,664,0,256,0,5:-306,408,0,256,0,0,-302,408,0,256,0,4,-298,408,0,256,0,0,-286,408,0,256,0,6,-134,664,0,256,0,0,-22,664,0,256,0,6,-6,664,0,256,0,2,6,664,0,256,0,4:-316,408,0,256,0,0,-312,408,0,256,0,4,-144,664,0,256,0,0,-96,664,0,256,0,4,-80,664,0,256,0,0:-137,664,0,256,0,3:-304,408,0,256,0,2,-136,664,0,256,0,4,-132,664,0,256,0,2,-68,664,0,256,0,6:-305,408,0,256,0,1,-297,408,0,256,0,5,-293,408,0,256,0,3,-285,408,0,256,0,5,-133,664,0,256,0,1,-69,664,0,256,0,7,-61,664,0,256,0,3,-21,664,0,256,0,5,399,920,0,256,0,3:-315,408,0,256,0,1,-143,664,0,256,0,5,-139,664,0,256,0,3,-79,664,0,256,0,5:-142,664,0,256,0,0,-138,664,0,256,0,4,-78,664,0,256,0,0,366,888,32,256,0,6:-71,664,0,256,0,3,-67,664,0,256,0,5,-63,664,0,256,0,3,365,888,32,256,0,7,817,1176,0,256,0,3:-294,408,0,256,0,2,-70,664,0,256,0,4,-66,664,0,256,0,0,-62,664,0,256,0,4,398,920,0,256,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "4,4,5,0:-276,408,0,256,0,2,-120,664,0,256,0,4,-116,664,0,256,0,2,8,664,0,256,0,4:-281,408,0,256,0,3,-277,408,0,256,0,7,-117,664,0,256,0,1:-280,408,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-291,408,0,256,0,3,-287,408,0,256,0,7,-283,408,0,256,0,3,-23,664,0,256,0,7,-19,664,0,256,0,3,-7,664,0,256,0,7:-290,408,0,256,0,0,-282,408,0,256,0,4,-278,408,0,256,0,2,-26,664,0,256,0,6,-18,664,0,256,0,0,-10,664,0,256,0,6:-279,408,0,256,0,1,-27,664,0,256,0,7,-15,664,0,256,0,3,-11,664,0,256,0,7,405,920,0,256,0,3,413,-32,952,0,256,5:-14,664,0,256,0,0,406,920,0,256,0,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-296,408,0,256,0,0,-292,408,0,256,0,4,-288,408,0,256,0,2,-284,408,0,256,0,4,-60,664,0,256,0,0,-52,664,0,256,0,6,-24,664,0,256,0,2,-20,664,0,256,0,4,-8,664,0,256,0,2,396,920,0,256,0,6,400,920,0,256,0,0,812,1176,0,256,0,6:-289,408,0,256,0,1,-53,664,0,256,0,7,-25,664,0,256,0,1,-17,664,0,256,0,5,-9,664,0,256,0,1,395,920,0,256,0,7,403,920,0,256,0,3,811,1176,0,256,0,7:-28,664,0,256,0,2,-16,664,0,256,0,4,-12,664,0,256,0,2,404,920,0,256,0,4:-33,664,0,256,0,3,-29,664,0,256,0,7,-13,664,0,256,0,1:-295,408,0,256,0,1,-59,664,0,256,0,5,-55,664,0,256,0,3,-51,664,0,256,0,5,397,920,0,256,0,1,401,920,0,256,0,5,813,1176,0,256,0,1,829,1176,0,256,0,7:-58,664,0,256,0,0,-54,664,0,256,0,4,-50,664,0,256,0,0,-38,664,0,256,0,6,394,920,0,256,0,2,402,920,0,256,0,4,810,1176,0,256,0,2:-43,664,0,256,0,3,-39,664,0,256,0,7,-35,664,0,256,0,3,393,920,0,256,0,7,797,1176,0,256,0,3,809,1176,0,256,0,7:-42,664,0,256,0,0,-34,664,0,256,0,4,-30,664,0,256,0,2,390,920,0,256,0,6,798,1176,0,256,0,0,806,1176,0,256,0,6",
   "4,5,5,-1:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-32,664,0,256,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-31,664,0,256,0,1,389,920,0,256,0,7,801,1176,0,256,0,3,805,1176,0,256,0,7,929,1176,0,256,0,3,-15,-32,696,0,256,5:802,1176,0,256,0,0,930,1176,0,256,0,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "4,5,5,-2:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "4,5,5,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "4,5,5,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "4,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,-5,-5,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "5,-5,-4,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:-433,32,200,0,256,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,-432,32,200,0,256,0,-428,32,200,0,256,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,-429,32,200,0,256,7:-423,32,200,0,256,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:-434,32,200,0,256,2,-426,32,200,0,256,6,-422,32,200,0,256,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:-435,32,200,0,256,1,-431,32,200,0,256,5,-427,32,200,0,256,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,-430,32,200,0,256,4:-424,32,200,0,256,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:-425,32,200,0,256,1,-421,32,200,0,256,5,-413,32,200,0,256,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:-420,32,200,0,256,0,-416,32,200,0,256,6,-412,32,200,0,256,0,-460,32,-56,0,256,4:-253,32,456,0,256,3,-417,32,200,0,256,7:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:-414,32,200,0,256,2,-450,32,-56,0,256,4:-243,32,456,0,256,3,-419,32,200,0,256,5,-415,32,200,0,256,1,-411,32,200,0,256,5:-254,32,456,0,256,2,-246,32,456,0,256,6,-242,32,456,0,256,0,-418,32,200,0,256,4,-410,32,200,0,256,0,-406,32,200,0,256,6",
   "5,-5,-3,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:1271,1368,0,256,0,3,-469,32,-56,0,256,7:-276,32,456,0,256,2,-436,32,200,0,256,6,1272,1368,0,256,0,0,1276,1368,0,256,0,6:-277,32,456,0,256,1,-273,32,456,0,256,5,-265,32,456,0,256,3,-441,32,200,0,256,5,-437,32,200,0,256,1,1275,1368,0,256,0,7:1281,1368,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:1270,1368,0,256,0,2,1278,1368,0,256,0,6,1282,1368,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:1269,1368,0,256,0,1,1273,1368,0,256,0,5,1277,1368,0,256,0,1,-459,32,-56,0,256,7:-266,32,456,0,256,2,1274,1368,0,256,0,4:1280,1368,0,256,0,2,-456,32,-56,0,256,6,-452,32,-56,0,256,0,-448,32,-56,0,256,6:1279,1368,0,256,0,1,1283,1368,0,256,0,5,1291,1368,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,-449,32,-56,0,256,7:1284,1368,0,256,0,0,1288,1368,0,256,0,6,1292,1368,0,256,0,0,-460,32,-56,0,256,4:683,1112,0,256,0,3,1287,1368,0,256,0,7,1355,1368,0,256,0,3:-455,32,-56,0,256,1,-451,32,-56,0,256,5,-447,32,-56,0,256,1,-351,32,-312,0,256,7:1290,1368,0,256,0,2,-450,32,-56,0,256,4:693,1112,0,256,0,3,1285,1368,0,256,0,5,1289,1368,0,256,0,1,1293,1368,0,256,0,5:682,1112,0,256,0,2,690,1112,0,256,0,6,694,1112,0,256,0,0,1286,1368,0,256,0,4,1294,1368,0,256,0,0,1342,1368,0,256,0,6,1354,1368,0,256,0,2,1358,1368,0,256,0,6",
   "5,-5,-2,5:-472,32,-56,0,256,0,-468,32,-56,0,256,6,-464,32,-56,0,256,0,-384,32,-312,0,256,4:187,856,0,256,0,3,-469,32,-56,0,256,7:-164,600,0,256,0,2,184,856,0,256,0,6,188,856,0,256,0,0,248,856,0,256,0,6:-165,600,0,256,0,1,-161,600,0,256,0,5,183,856,0,256,0,1,231,856,0,256,0,5,247,856,0,256,0,1:253,856,0,256,0,3,-471,32,-56,0,256,5,-467,32,-56,0,256,1,-463,32,-56,0,256,5:186,856,0,256,0,2,250,856,0,256,0,6,254,856,0,256,0,0,-470,32,-56,0,256,4,-462,32,-56,0,256,0,-458,32,-56,0,256,6:185,856,0,256,0,1,189,856,0,256,0,5,249,856,0,256,0,1,-459,32,-56,0,256,7:190,856,0,256,0,0:252,856,0,256,0,2,-456,32,-56,0,256,6,684,1112,0,256,0,0,688,1112,0,256,0,6,1356,1368,0,256,0,0:251,856,0,256,0,1,255,856,0,256,0,5,263,856,0,256,0,3,-461,32,-56,0,256,5,-457,32,-56,0,256,1,687,1112,0,256,0,7,1335,1368,0,256,0,3:256,856,0,256,0,0,260,856,0,256,0,6,264,856,0,256,0,0,-460,32,-56,0,256,4,1336,1368,0,256,0,0:-153,600,0,256,0,3,191,856,0,256,0,5,195,856,0,256,0,3,259,856,0,256,0,7:681,1112,0,256,0,1,685,1112,0,256,0,5,689,1112,0,256,0,1,1341,1368,0,256,0,7,1345,1368,0,256,0,3,1353,1368,0,256,0,7,1357,1368,0,256,0,1:262,856,0,256,0,2,686,1112,0,256,0,4,1334,1368,0,256,0,2,1338,1368,0,256,0,6,1346,1368,0,256,0,0,1350,1368,0,256,0,6:-143,600,0,256,0,3,257,856,0,256,0,5,261,856,0,256,0,1,265,856,0,256,0,5,741,1112,0,256,0,3,1333,1368,0,256,0,7,1337,1368,0,256,0,1,1349,1368,0,256,0,7:-154,600,0,256,0,2,-146,600,0,256,0,6,-142,600,0,256,0,0,-134,600,0,256,0,6,194,856,0,256,0,2,258,856,0,256,0,4,266,856,0,256,0,0,306,856,0,256,0,6,742,1112,0,256,0,0",
   "5,-5,-1,5:-160,600,0,256,0,0,200,856,0,256,0,6,228,856,0,256,0,2,232,856,0,256,0,4,240,856,0,256,0,2,328,856,0,256,0,6:-329,344,0,256,0,3,199,856,0,256,0,7,227,856,0,256,0,1,235,856,0,256,0,5,239,856,0,256,0,1,327,856,0,256,0,7:-488,88,0,256,0,2,-332,344,0,256,0,6,-328,344,0,256,0,0,-324,344,0,256,0,6,-116,600,0,256,0,2,-112,600,0,256,0,6,220,856,0,256,0,2,236,856,0,256,0,4:-489,88,0,256,0,1,-485,88,0,256,0,5,-481,88,0,256,0,3,-477,88,0,256,0,5,-333,344,0,256,0,1,-325,344,0,256,0,7,-297,344,0,256,0,3,-293,344,0,256,0,5,-281,344,0,256,0,3,-117,600,0,256,0,7,-113,600,0,256,0,1,219,856,0,256,0,7:-319,344,0,256,0,3,-159,600,0,256,0,5,197,856,0,256,0,3,201,856,0,256,0,5,325,856,0,256,0,3,329,856,0,256,0,5:-330,344,0,256,0,2,-322,344,0,256,0,6,-318,344,0,256,0,0,-310,344,0,256,0,6,-158,600,0,256,0,0,198,856,0,256,0,4,202,856,0,256,0,0,326,856,0,256,0,4,330,856,0,256,0,0:-331,344,0,256,0,1,-327,344,0,256,0,5,-323,344,0,256,0,1,-311,344,0,256,0,7,-119,600,0,256,0,3,-111,600,0,256,0,5,217,856,0,256,0,3:-482,88,0,256,0,2,-326,344,0,256,0,4,-298,344,0,256,0,2,-290,344,0,256,0,6,-282,344,0,256,0,2,-118,600,0,256,0,4,-110,600,0,256,0,0,218,856,0,256,0,4:-320,344,0,256,0,2,-156,600,0,256,0,6,-152,600,0,256,0,0,-148,600,0,256,0,6,192,856,0,256,0,0,196,856,0,256,0,4,324,856,0,256,0,2,332,856,0,256,0,6:-321,344,0,256,0,1,-317,344,0,256,0,5,-313,344,0,256,0,3,-309,344,0,256,0,5,-157,600,0,256,0,1,-149,600,0,256,0,7,-121,600,0,256,0,3,203,856,0,256,0,5,215,856,0,256,0,3,323,856,0,256,0,7,331,856,0,256,0,1:-316,344,0,256,0,0,-312,344,0,256,0,4,-308,344,0,256,0,0,-120,600,0,256,0,4,204,856,0,256,0,0,216,856,0,256,0,4:-301,344,0,256,0,3,-289,344,0,256,0,5,-285,344,0,256,0,3,-109,600,0,256,0,5:-155,600,0,256,0,1,-151,600,0,256,0,5,-147,600,0,256,0,1,-135,600,0,256,0,7,193,856,0,256,0,1,305,856,0,256,0,7,321,856,0,256,0,3,333,856,0,256,0,5:-314,344,0,256,0,2,-150,600,0,256,0,4,-122,600,0,256,0,2,206,856,0,256,0,6,214,856,0,256,0,2,322,856,0,256,0,4,334,856,0,256,0,0:-315,344,0,256,0,1,-307,344,0,256,0,5,-303,344,0,256,0,3,-123,600,0,256,0,7,205,856,0,256,0,1,213,856,0,256,0,7:-306,344,0,256,0,0,-302,344,0,256,0,4,-286,344,0,256,0,2",
   "5,-5,0,5:-484,88,0,256,0,0,-480,88,0,256,0,4,-476,88,0,256,0,0,-296,344,0,256,0,4,-292,344,0,256,0,0,-280,344,0,256,0,4:-469,88,0,256,0,3,-393,344,0,256,0,5,-389,344,0,256,0,3,-265,344,0,256,0,5:-392,-168,0,256,0,2,-468,88,0,256,0,4,-392,344,0,256,0,0,-388,344,0,256,0,4,-264,344,0,256,0,0,-256,376,32,256,0,6:-393,-168,0,256,0,1,-257,376,32,256,0,7:-483,88,0,256,0,1,-475,88,0,256,0,5,-471,88,0,256,0,3,-299,344,0,256,0,7,-291,344,0,256,0,1,-283,344,0,256,0,7:-474,88,0,256,0,0,-470,88,0,256,0,4,-390,344,0,256,0,2:-391,344,0,256,0,1,-263,344,0,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-472,88,0,256,0,2,-300,344,0,256,0,4,-288,344,0,256,0,0,-284,344,0,256,0,4,-108,600,0,256,0,0,-100,632,32,256,0,6:-473,88,0,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-287,344,0,256,0,1,-107,600,0,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-4,1,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-3,2,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-2,3,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-1,4,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,0,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,1,5,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,2,5,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,3,5,2:-548,152,0,256,0,2,-276,376,32,256,0,6:-549,152,0,256,0,1,-485,152,0,256,0,5,-481,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-484,152,0,256,0,0,-480,152,0,256,0,4,-472,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-320,408,0,256,0,6,-104,664,0,256,0,2:-473,152,0,256,0,1,-321,408,0,256,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-482,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-483,152,0,256,0,1,-263,376,32,256,0,5,-323,408,0,256,0,3,-319,408,0,256,0,5,-83,664,0,256,0,3:-326,408,0,256,0,0,-322,408,0,256,0,4,-318,408,0,256,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:-273,376,32,256,0,1,-165,664,0,256,0,7:-324,408,0,256,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:-325,408,0,256,0,1,-317,408,0,256,0,5,-313,408,0,256,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:-314,408,0,256,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "5,4,5,1:-464,152,0,256,0,2,-128,664,0,256,0,6,-100,664,0,256,0,0,-92,664,0,256,0,4,-88,664,0,256,0,0,0,664,0,256,0,6:-465,152,0,256,0,1,-457,152,0,256,0,5,-453,152,0,256,0,3,-445,152,0,256,0,5,-309,408,0,256,0,3,-129,664,0,256,0,7,-125,664,0,256,0,3,-1,664,0,256,0,7,3,664,0,256,0,3:-456,152,0,256,0,0,-452,152,0,256,0,4,-448,152,0,256,0,2,-444,152,0,256,0,4,-308,408,0,256,0,0,-300,408,0,256,0,6,-272,408,0,256,0,2,-124,664,0,256,0,4,-112,664,0,256,0,2,-4,664,0,256,0,6,4,664,0,256,0,0:-449,152,0,256,0,1,-301,408,0,256,0,7,-273,408,0,256,0,1,-121,664,0,256,0,5,-113,664,0,256,0,1,-5,664,0,256,0,7,7,664,0,256,0,3:-311,408,0,256,0,3,-127,664,0,256,0,5,-99,664,0,256,0,1,-95,664,0,256,0,7,-87,664,0,256,0,1,1,664,0,256,0,5:-454,152,0,256,0,2,-310,408,0,256,0,4,-130,664,0,256,0,2,-126,664,0,256,0,4,-2,664,0,256,0,2,2,664,0,256,0,4:-455,152,0,256,0,1,-307,408,0,256,0,5,-303,408,0,256,0,3,-299,408,0,256,0,5,-135,664,0,256,0,3,-131,664,0,256,0,7,-3,664,0,256,0,1,5,664,0,256,0,5:-306,408,0,256,0,0,-302,408,0,256,0,4,-298,408,0,256,0,0,-286,408,0,256,0,6,-134,664,0,256,0,0,-22,664,0,256,0,6,-6,664,0,256,0,2,6,664,0,256,0,4:-316,408,0,256,0,0,-312,408,0,256,0,4,-144,664,0,256,0,0,-96,664,0,256,0,4,-80,664,0,256,0,0:-137,664,0,256,0,3:-304,408,0,256,0,2,-136,664,0,256,0,4,-132,664,0,256,0,2,-68,664,0,256,0,6:-305,408,0,256,0,1,-297,408,0,256,0,5,-293,408,0,256,0,3,-285,408,0,256,0,5,-133,664,0,256,0,1,-69,664,0,256,0,7,-61,664,0,256,0,3,-21,664,0,256,0,5,399,920,0,256,0,3:-315,408,0,256,0,1,-143,664,0,256,0,5,-139,664,0,256,0,3,-79,664,0,256,0,5:-142,664,0,256,0,0,-138,664,0,256,0,4,-78,664,0,256,0,0,366,888,32,256,0,6:-71,664,0,256,0,3,-67,664,0,256,0,5,-63,664,0,256,0,3,365,888,32,256,0,7,817,1176,0,256,0,3:-294,408,0,256,0,2,-70,664,0,256,0,4,-66,664,0,256,0,0,-62,664,0,256,0,4,398,920,0,256,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "5,5,5,0:-276,408,0,256,0,2,-120,664,0,256,0,4,-116,664,0,256,0,2,8,664,0,256,0,4:-281,408,0,256,0,3,-277,408,0,256,0,7,-117,664,0,256,0,1:-280,408,0,256,0,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-291,408,0,256,0,3,-287,408,0,256,0,7,-283,408,0,256,0,3,-23,664,0,256,0,7,-19,664,0,256,0,3,-7,664,0,256,0,7:-290,408,0,256,0,0,-282,408,0,256,0,4,-278,408,0,256,0,2,-26,664,0,256,0,6,-18,664,0,256,0,0,-10,664,0,256,0,6:-279,408,0,256,0,1,-27,664,0,256,0,7,-15,664,0,256,0,3,-11,664,0,256,0,7,405,920,0,256,0,3,413,-32,952,0,256,5:-14,664,0,256,0,0,406,920,0,256,0,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-296,408,0,256,0,0,-292,408,0,256,0,4,-288,408,0,256,0,2,-284,408,0,256,0,4,-60,664,0,256,0,0,-52,664,0,256,0,6,-24,664,0,256,0,2,-20,664,0,256,0,4,-8,664,0,256,0,2,396,920,0,256,0,6,400,920,0,256,0,0,812,1176,0,256,0,6:-289,408,0,256,0,1,-53,664,0,256,0,7,-25,664,0,256,0,1,-17,664,0,256,0,5,-9,664,0,256,0,1,395,920,0,256,0,7,403,920,0,256,0,3,811,1176,0,256,0,7:-28,664,0,256,0,2,-16,664,0,256,0,4,-12,664,0,256,0,2,404,920,0,256,0,4:-33,664,0,256,0,3,-29,664,0,256,0,7,-13,664,0,256,0,1:-295,408,0,256,0,1,-59,664,0,256,0,5,-55,664,0,256,0,3,-51,664,0,256,0,5,397,920,0,256,0,1,401,920,0,256,0,5,813,1176,0,256,0,1,829,1176,0,256,0,7:-58,664,0,256,0,0,-54,664,0,256,0,4,-50,664,0,256,0,0,-38,664,0,256,0,6,394,920,0,256,0,2,402,920,0,256,0,4,810,1176,0,256,0,2:-43,664,0,256,0,3,-39,664,0,256,0,7,-35,664,0,256,0,3,393,920,0,256,0,7,797,1176,0,256,0,3,809,1176,0,256,0,7:-42,664,0,256,0,0,-34,664,0,256,0,4,-30,664,0,256,0,2,390,920,0,256,0,6,798,1176,0,256,0,0,806,1176,0,256,0,6",
   "5,5,5,-1:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-32,664,0,256,0,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-31,664,0,256,0,1,389,920,0,256,0,7,801,1176,0,256,0,3,805,1176,0,256,0,7,929,1176,0,256,0,3,-15,-32,696,0,256,5:802,1176,0,256,0,0,930,1176,0,256,0,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,5,5,-2:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,5,5,-3:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,5,5,-4:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,5,5,-5:-288,-32,440,0,256,0,-280,-32,440,0,256,4,-276,-32,440,0,256,2,-4,-32,696,0,256,6,4,-32,696,0,256,2,8,-32,696,0,256,4:-277,-32,440,0,256,1,-5,-32,696,0,256,7,-1,-32,696,0,256,3,3,-32,696,0,256,7:0,-32,696,0,256,0,412,-32,952,0,256,6:407,-32,952,0,256,3,411,-32,952,0,256,7,415,-32,952,0,256,3,959,-32,1208,0,256,5:-287,-32,440,0,256,1,-3,-32,696,0,256,5:-6,-32,696,0,256,2,-2,-32,696,0,256,4,2,-32,696,0,256,2,402,-32,952,0,256,6:-11,-32,696,0,256,3,-7,-32,696,0,256,7,1,-32,696,0,256,1,401,-32,952,0,256,7,405,-32,952,0,256,3,413,-32,952,0,256,5:-10,-32,696,0,256,0,406,-32,952,0,256,4,410,-32,952,0,256,2,414,-32,952,0,256,4:-300,-32,440,0,256,0,-16,-32,696,0,256,6:-21,-32,696,0,256,3,-17,-32,696,0,256,7,-13,-32,696,0,256,3,403,-32,952,0,256,5:-20,-32,696,0,256,0,-12,-32,696,0,256,4,-8,-32,696,0,256,2,392,-32,952,0,256,6,400,-32,952,0,256,2,404,-32,952,0,256,4:-9,-32,696,0,256,1,391,-32,952,0,256,7,395,-32,952,0,256,3,399,-32,952,0,256,7:-311,-32,440,0,256,3,-307,-32,440,0,256,7,-299,-32,440,0,256,1,-27,-32,696,0,256,7,-23,-32,696,0,256,3,-15,-32,696,0,256,5:-310,-32,440,0,256,0,-22,-32,696,0,256,4,-18,-32,696,0,256,2,-14,-32,696,0,256,4:-19,-32,696,0,256,1,393,-32,952,0,256,5:390,-32,952,0,256,2,394,-32,952,0,256,4,398,-32,952,0,256,2,926,-32,1208,0,256,6",
   "5,-5,1,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-4,2,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-3,3,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-2,4,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-1,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,1,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,2,5,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,3,5,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,4,5,2:-548,152,0,256,0,2,-276,376,32,256,0,6:-549,152,0,256,0,1,-485,152,0,256,0,5,-481,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-484,152,0,256,0,0,-480,152,0,256,0,4,-472,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-320,408,0,256,0,6,-104,664,0,256,0,2:-473,152,0,256,0,1,-321,408,0,256,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-482,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-483,152,0,256,0,1,-263,376,32,256,0,5,-323,408,0,256,0,3,-319,408,0,256,0,5,-83,664,0,256,0,3:-326,408,0,256,0,0,-322,408,0,256,0,4,-318,408,0,256,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:-273,376,32,256,0,1,-165,664,0,256,0,7:-324,408,0,256,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:-325,408,0,256,0,1,-317,408,0,256,0,5,-313,408,0,256,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:-314,408,0,256,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "5,5,5,1:-464,152,0,256,0,2,-128,664,0,256,0,6,-100,664,0,256,0,0,-92,664,0,256,0,4,-88,664,0,256,0,0,0,664,0,256,0,6:-465,152,0,256,0,1,-457,152,0,256,0,5,-453,152,0,256,0,3,-445,152,0,256,0,5,-309,408,0,256,0,3,-129,664,0,256,0,7,-125,664,0,256,0,3,-1,664,0,256,0,7,3,664,0,256,0,3:-456,152,0,256,0,0,-452,152,0,256,0,4,-448,152,0,256,0,2,-444,152,0,256,0,4,-308,408,0,256,0,0,-300,408,0,256,0,6,-272,408,0,256,0,2,-124,664,0,256,0,4,-112,664,0,256,0,2,-4,664,0,256,0,6,4,664,0,256,0,0:-449,152,0,256,0,1,-301,408,0,256,0,7,-273,408,0,256,0,1,-121,664,0,256,0,5,-113,664,0,256,0,1,-5,664,0,256,0,7,7,664,0,256,0,3:-311,408,0,256,0,3,-127,664,0,256,0,5,-99,664,0,256,0,1,-95,664,0,256,0,7,-87,664,0,256,0,1,1,664,0,256,0,5:-454,152,0,256,0,2,-310,408,0,256,0,4,-130,664,0,256,0,2,-126,664,0,256,0,4,-2,664,0,256,0,2,2,664,0,256,0,4:-455,152,0,256,0,1,-307,408,0,256,0,5,-303,408,0,256,0,3,-299,408,0,256,0,5,-135,664,0,256,0,3,-131,664,0,256,0,7,-3,664,0,256,0,1,5,664,0,256,0,5:-306,408,0,256,0,0,-302,408,0,256,0,4,-298,408,0,256,0,0,-286,408,0,256,0,6,-134,664,0,256,0,0,-22,664,0,256,0,6,-6,664,0,256,0,2,6,664,0,256,0,4:-316,408,0,256,0,0,-312,408,0,256,0,4,-144,664,0,256,0,0,-96,664,0,256,0,4,-80,664,0,256,0,0:-137,664,0,256,0,3:-304,408,0,256,0,2,-136,664,0,256,0,4,-132,664,0,256,0,2,-68,664,0,256,0,6:-305,408,0,256,0,1,-297,408,0,256,0,5,-293,408,0,256,0,3,-285,408,0,256,0,5,-133,664,0,256,0,1,-69,664,0,256,0,7,-61,664,0,256,0,3,-21,664,0,256,0,5,399,920,0,256,0,3:-315,408,0,256,0,1,-143,664,0,256,0,5,-139,664,0,256,0,3,-79,664,0,256,0,5:-142,664,0,256,0,0,-138,664,0,256,0,4,-78,664,0,256,0,0,366,888,32,256,0,6:-71,664,0,256,0,3,-67,664,0,256,0,5,-63,664,0,256,0,3,365,888,32,256,0,7,817,1176,0,256,0,3:-294,408,0,256,0,2,-70,664,0,256,0,4,-66,664,0,256,0,0,-62,664,0,256,0,4,398,920,0,256,0,2,814,1176,0,256,0,6,818,1176,0,256,0,0,830,1176,0,256,0,6",
   "5,-5,2,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-4,3,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-3,4,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-2,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,2,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,3,5,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,4,5,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,5,5,2:-548,152,0,256,0,2,-276,376,32,256,0,6:-549,152,0,256,0,1,-485,152,0,256,0,5,-481,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-484,152,0,256,0,0,-480,152,0,256,0,4,-472,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-320,408,0,256,0,6,-104,664,0,256,0,2:-473,152,0,256,0,1,-321,408,0,256,0,7,-105,664,0,256,0,1,-101,664,0,256,0,5,-93,664,0,256,0,3,-89,664,0,256,0,5:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-482,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-483,152,0,256,0,1,-263,376,32,256,0,5,-323,408,0,256,0,3,-319,408,0,256,0,5,-83,664,0,256,0,3:-326,408,0,256,0,0,-322,408,0,256,0,4,-318,408,0,256,0,0,-98,664,0,256,0,6,-94,664,0,256,0,2,-86,664,0,256,0,6,-82,664,0,256,0,0:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-164,664,0,256,0,6:-273,376,32,256,0,1,-165,664,0,256,0,7:-324,408,0,256,0,2,-152,664,0,256,0,6,-84,664,0,256,0,2:-325,408,0,256,0,1,-317,408,0,256,0,5,-313,408,0,256,0,3,-153,664,0,256,0,7,-145,664,0,256,0,3,-97,664,0,256,0,5,-85,664,0,256,0,1,-81,664,0,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-167,664,0,256,0,3,-163,664,0,256,0,5:-170,664,0,256,0,0,-166,664,0,256,0,4,-162,664,0,256,0,0,366,888,32,256,0,6:-155,664,0,256,0,3,-151,664,0,256,0,5,-147,664,0,256,0,3,365,888,32,256,0,7:-314,408,0,256,0,2,-154,664,0,256,0,4,-150,664,0,256,0,0,-146,664,0,256,0,4",
   "5,-5,3,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-4,4,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-3,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,3,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,4,5,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,5,5,3:-576,152,0,256,0,2,-276,376,32,256,0,6:-577,152,0,256,0,1,-569,152,0,256,0,5,-565,152,0,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-568,152,0,256,0,0,-564,152,0,256,0,4,-556,152,0,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-557,152,0,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-566,152,0,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-567,152,0,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-5,4,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-4,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,4,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,5,5,4:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,-5,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4",
   "5,5,5,5:-480,120,32,256,0,2,-276,376,32,256,0,6:-481,120,32,256,0,1,-473,120,32,256,0,5,-469,120,32,256,0,3,-277,376,32,256,0,7,-269,376,32,256,0,3,-265,376,32,256,0,5:-472,120,32,256,0,0,-468,120,32,256,0,4,-460,120,32,256,0,2,-268,376,32,256,0,4,-264,376,32,256,0,0,-256,376,32,256,0,6:-461,120,32,256,0,1,-257,376,32,256,0,7:-279,376,32,256,0,3,-275,376,32,256,0,5,-271,376,32,256,0,3,-111,632,32,256,0,7:-470,120,32,256,0,2,-278,376,32,256,0,4,-274,376,32,256,0,0,-270,376,32,256,0,4:-471,120,32,256,0,1,-263,376,32,256,0,5,-259,376,32,256,0,3,-255,376,32,256,0,5:-262,376,32,256,0,0,-258,376,32,256,0,4,-254,376,32,256,0,0,-78,632,32,256,0,6:-284,376,32,256,0,0,-280,376,32,256,0,4,-272,376,32,256,0,2,-112,632,32,256,0,4,-108,632,32,256,0,0,-100,632,32,256,0,6:-273,376,32,256,0,1,-101,632,32,256,0,7:-260,376,32,256,0,2,-88,632,32,256,0,6:-261,376,32,256,0,1,-253,376,32,256,0,5,-249,376,32,256,0,3,-89,632,32,256,0,7,-81,632,32,256,0,3,-77,632,32,256,0,5:-283,376,32,256,0,1,-107,632,32,256,0,5,-103,632,32,256,0,3,-99,632,32,256,0,5:-106,632,32,256,0,0,-102,632,32,256,0,4,-98,632,32,256,0,0,366,888,32,256,0,6:-91,632,32,256,0,3,-87,632,32,256,0,5,-83,632,32,256,0,3,365,888,32,256,0,7:-250,376,32,256,0,2,-90,632,32,256,0,4,-86,632,32,256,0,0,-82,632,32,256,0,4"])
end Ant

/-  06. Coverage  -/
namespace Ant

def chains : List (Event Q) → Q → Bool → Bool
 | [],_,_ => true
 | a::l,k,b => k.le a.t && decide (a.b = b) && chains l (a.t.shift 1) (!b)

theorem chains_ok (r : Args) (l : List (Event Q)) (k : Q) (b : Bool)
    (h : chains l k b) : Chain (l.map (project r)) (k.atP r) b := by
 induction l generalizing k b with
 | nil => trivial
 | cons a l ih =>
    simp only [chains,Bool.and_eq_true,decide_eq_true_eq] at h
    have hz := ih _ _ h.2
    rw [Q.shift_ev] at hz
    exact ⟨k.le_ev _ r h.1.1,h.1.2,hz⟩

def comesFrom (A : Atlas) (x y : L) (a : Event Q) :=
  (orig x y && decide (a.t = Q.const 0 ∧ a.d = Dir.n)) ||
  (let u := x.shift (-(dx a.d))
   let v := y.shift (-(dy a.d))
   stable u v && (forms A u v).any fun e =>
       decide (e.t.shift 1 = a.t ∧ e.out = a.d))

def goesTo (A : Atlas) (x y : L) (a : Event Q) :=
  let u := x.shift (dx a.out)
  let v := y.shift (dy a.out)
  stable u v && (forms A u v).any fun e =>
       decide (e.t = a.t.shift 1 ∧ e.d = a.out)

def siteTest (A : Atlas) (x y : L) :=
 let l := forms A x y
 stable x y && fixedSite x y &&
    (decide (0 < l.length ∧ l.length = (if x.c = 0 ∧ y.c = 0 then 13 else l.length) ∧
      l.length ≤ (if x.c = 0 ∧ y.c = 0 then 13 else 12))) &&
    chains l (Q.const 0) (seed (x.c,y.c)) &&
    l.all (fun a => comesFrom A x y a && goesTo A x y a)

structure Local (F : Chart) (p : Pt) : Prop where
 size : 0 < (F p).length ∧ (if p = (0,0) then (F p).length = 13 else (F p).length ≤ 12)
 chain : Chain (F p) 0 (seed p)
 prev : ∀ a ∈ F p, (a.t = 0 ∧ p = (0,0) ∧ a.d = Dir.n) ∨
   ∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d
 next : ∀ a ∈ F p, ∃ v ∈ F (go p a.out), v.t = a.t+1 ∧ v.d = a.out

theorem site_sound {A : Atlas} {x y : L} (r : Args) (h : siteTest A x y) :
    Local (chart A) (x.atP r,y.atP r) := by
 simp only [siteTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨hs,hf⟩,len⟩,hc⟩,ht⟩ := h
 have he := forms_ok A hs r
 obtain ⟨hp,ho⟩ := fixed_ok r hf
 constructor
 · simp only [he,List.length_map,ho]
   refine ⟨len.1,?_⟩
   split
   · next e => simpa [e] using len.2.1
   · next e => simpa [e] using len.2.2
 · rw [he,hp]
   have g := chains_ok r _ _ _ hc
   simpa using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,comesFrom,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at c
   rcases c.1 with ⟨o,t,d⟩|⟨st,e,hm,t,d⟩
   · left
     exact ⟨by simp [project,t],orig_ok r o,d⟩
   · right
     refine ⟨project r e,?_,?_,d⟩
     · have eq := forms_ok A st r
       simp only [L.shift_ev,← Int.sub_eq_add_neg] at eq
       have hv := List.mem_map_of_mem (f:=project r) hm
       rw [← eq] at hv
       exact hv
     · have g := congrArg (fun q => Q.atP q r) t
       simpa [project] using g
 · intro a ha
   rw [he] at ha
   obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
   have c := List.all_eq_true.mp ht z hz
   simp only [Bool.and_eq_true,goesTo,List.any_eq_true,decide_eq_true_eq] at c
   obtain ⟨st,e,hm,t,d⟩ := c.2
   refine ⟨project r e,?_,?_,d⟩
   · have eq := forms_ok A st r
     simp only [L.shift_ev] at eq
     have hv := List.mem_map_of_mem (f:=project r) hm
     rw [← eq] at hv
     exact hv
   · simp [project,t]

def initial (A : Atlas) := (chart A (0,0)).any (fun a => decide (a.t = 0))

theorem global_sound {A : Atlas} (h : checks (siteTest A)) :
    ∀ p, Local (chart A) p := by
 intro p
 obtain ⟨x,y,r,hx,hp⟩ := exhaustive h p
 rw [← hp]
 exact site_sound r hx

theorem valid_of {A : Atlas} (i : initial A) (h : checks (siteTest A)) : Valid seed (chart A) := by
 refine ⟨?_,fun p => (global_sound h p).chain,fun p => (global_sound h p).prev,
    fun p => (global_sound h p).next⟩
 simpa [initial,List.any_eq_true] using i

end Ant

/-  07. Main  -/
namespace Ant
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
theorem start_check : initial atlas = true := by native_decide
theorem region_check : checks (siteTest atlas) = true := by native_decide
theorem correctness : Valid seed (chart atlas) := valid_of start_check region_check

theorem every_square (p : Pt) : ∃ t, (run seed t).p = p := by
 have hp := (global_sound region_check p).size.1
 have g : ∃ e, e ∈ chart atlas p := by
   cases h : chart atlas p with
   | nil => simp [h] at hp
   | cons a l => exact ⟨a,by simp⟩
 obtain ⟨e,he⟩ := g
 exact ⟨e.t.toNat, correctness.locate he⟩

theorem exact_visits (p : Pt) :
    ∃ k : Nat, 1 ≤ k ∧ (if p = (0,0) then k = 13 else k ≤ 12) ∧
     ∃ T : Nat, ∀ t ≥ T, (run seed t).hits p = k := by
 have h := (global_sound region_check p).size
 exact ⟨_,h.1,h.2,correctness.eventually p⟩

theorem fifteen : marks.length = 15 ∧ marks.Nodup := by decide
#print axioms every_square
#print axioms exact_visits
end Ant

/-  08. Flight  -/
namespace Ant

def plus (p q : Pt) : Pt := (p.1+q.1,p.2+q.2)
theorem cancel {p q : Pt} (v : Pt) : plus p v = plus q v ↔ p = q := by cases p; cases q; simp [plus]
theorem left_cancel {p q : Pt} (v : Pt) : plus v p = plus v q ↔ p = q := by cases p; cases q; simp [plus]
theorem commute (p v : Pt) (d : Dir) : go (plus p v) d = plus (go p d) v := by
 simp only [go,plus,Prod.mk.injEq]; omega
theorem translate (v p : Pt) (d : Dir) : go (plus v p) d = plus v (go p d) := by
 simp [go,plus,Int.add_assoc]

structure Frame where
 p : Pt
 d : Dir
 b : Bool
 deriving Repr, Inhabited, DecidableEq

def Frame.out (a : Frame) := turn a.d a.b
def Frame.move (a : Frame) (v : Pt) : Frame := ⟨plus a.p v,a.d,a.b⟩
structure Ray where
 base : Pt
 delta : Pt
 face : Dir
 A : Nat
 B : Nat
 data : Array Frame

def Ray.mark (R : Ray) (k : Nat) : Pt :=
 (R.base.1+(k:Int)*(R.delta.1+R.delta.1),R.base.2+(k:Int)*(R.delta.2+R.delta.2))
def Ray.time (R : Ray) (k : Nat) := 256*k*k+R.A*k+R.B
def Ray.extra (R : Ray) (k : Nat) : Board := fun p => if p = R.mark k then true else seed p
def Ray.path (R : Ray) (t : Nat) : Frame :=
 if t < 174 ∨ R.data.size ≠ 278 then R.data[t]?.getD default else
  let k : Int := ((t-174)/104 : Nat)
  (R.data[174 + (t-174)%104]?.getD default).move (k*R.delta.1,k*R.delta.2)
def Ray.jump (R : Ray) := plus R.delta R.delta

variable (R : Ray)
theorem Ray.mark_succ (k : Nat) : R.mark (k+1) = plus (R.mark k) R.jump := by
 simp [Ray.mark,jump,plus,Int.add_mul,Int.add_assoc]
theorem Ray.time_mono (k : Nat) : R.time k ≤ R.time (k+1) := by
 unfold time
 simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
 omega

theorem Ray.period (sz : R.data.size = 278) {t : Nat} (ht : 174 ≤ t) :
    R.path (t+104) = (R.path t).move R.delta := by
 have k : (t+104-174)/104 = (t-174)/104+1 := by omega
 have m : (t+104-174)%104 = (t-174)%104 := by omega
 unfold path
 rw [if_neg (by omega), if_neg (by omega)]
 simp only [k,m,Frame.move,plus,Int.natCast_add, Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_assoc]

theorem Ray.twice (sz : R.data.size = 278) {t : Nat} (ht : 174 ≤ t) :
    R.path (t+208) = (R.path t).move R.jump := by
 rw [show t+208 = t+104+104 by omega, R.period sz (by omega),R.period sz ht]
 simp [Frame.move,jump,plus,Int.add_assoc]

def tally (f : Nat → Frame) (p : Pt) : Nat → Nat
 | 0 => 0
 | t+1 => tally f p t + if (f t).p = p then 1 else 0

def ahead (d : Dir) (p : Pt) : Int :=
 match d with
 | .e => p.1 | .w => -p.1 | .n => p.2 | .s => -p.2

theorem ahead_add (d : Dir) (u v : Pt) : ahead d (plus u v) = ahead d u + ahead d v := by
 cases d <;> simp [ahead,plus,Int.neg_add]

def Link (a b : Frame) : Prop := b.p = go a.p a.out ∧ b.d = a.out

def Ray.shape (s : Ray) : Bool :=
 decide (s.data.size = 278 ∧ (s.path 0).p = (0,0) ∧ (s.path 0).d = s.face ∧
    ahead s.face s.delta = 2 ∧ (s.path 173).b ≠ (s.path 277).b) &&
 (List.range 278).all (fun t =>
    decide ((s.path (t+1)).p = go (s.path t).p (s.path t).out ∧
            (s.path (t+1)).d = (s.path t).out)) &&
 (List.range 382).all (fun t => decide (ahead s.face (s.path t).p < 12)) &&
 (List.range 104).all (fun t => decide (12 ≤ ahead s.face (s.path (590+t)).p))

structure Shape (s : Ray) : Prop where
 size : s.data.size = 278
 first : (s.path 0).p = (0,0) ∧ (s.path 0).d = s.face
 inc : ahead s.face s.delta = 2
 diff : (s.path 173).b ≠ (s.path 277).b
 link : ∀ t, Link (s.path t) (s.path (t+1))
 past : ∀ t < 382, ahead s.face (s.path t).p < 12
 far : ∀ t ≥ 590, 12 ≤ ahead s.face (s.path t).p

theorem Ray.shape_ok (h : R.shape) : Shape R := by
 simp only [shape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
 obtain ⟨⟨⟨⟨sz,e,g,inc,d⟩,lk⟩,ps⟩,far⟩ := h
 refine ⟨sz,⟨e,g⟩,inc,d,?_,ps,?_⟩
 · intro t
   induction t using Nat.strongRecOn with
   | ind t ih =>
     by_cases ht : t < 278
     · exact lk _ ht
     let i := t - 104
     have ei : 174 ≤ i := by unfold i; omega
     have l := ih i (by unfold i; omega)
     rw [show t = i+104 by unfold i; omega,show i+104+1 = i+1+104 by omega,
       R.period sz ei,R.period sz (show 174 ≤ i+1 by omega)]
     unfold Link at *
     simp only [Frame.move,Frame.out,commute]
     exact ⟨congrArg (fun p => plus p R.delta) l.1,l.2⟩
 · intro t
   induction t using Nat.strongRecOn with
   | ind t ih =>
     intro ht
     by_cases hl : t < 694
     · have f := far (t-590) (by omega)
       rwa [show 590+(t-590) = t by omega] at f
     have f := ih (t-104) (by omega) (by omega)
     rw [show t = t-104+104 by omega, R.period sz (by omega)]
     simp only [Frame.move,ahead_add,inc]; omega

theorem tally_zero (f : Nat → Frame) (p : Pt) {t : Nat}
    (h : ∀ i < t, (f i).p ≠ p) : tally f p t = 0 := by
 induction t with
 | zero => rfl
 | succ t ih => rw [tally,if_neg (h t (by omega)),Nat.add_zero,ih (fun i hi => h i (by omega))]

theorem Shape.count_jump {s : Ray} (h : Shape s) (p : Pt) (hp : 12 ≤ ahead s.face p)
    (t : Nat) (ht : 174 ≤ t) :
    tally s.path (plus p s.jump) (t+208) = tally s.path p t := by
 have hj : ahead s.face (plus p s.jump) ≥ 12 := by
   rw [ahead_add,Ray.jump,ahead_add,h.inc]; omega
 induction t with
 | zero => omega
 | succ t ih =>
   by_cases hx : 174 ≤ t
   · rw [show t+1+208 = t+208+1 by omega,tally,ih hx,tally,s.twice h.size hx]
     simp only [Frame.move,cancel]
   · have H (q : Pt) (k : Nat) (hq : 12 ≤ ahead s.face q) (hk : k ≤ 382) :
           tally s.path q k = 0 := by
       apply tally_zero
       intro i hi eq
       have e := h.past i (by omega)
       rw [eq] at e; omega
     rw [H _ _ hj (by omega),H _ _ hp (by omega)]
end Ant

/-  09. Escape  -/
namespace Ant
variable (R : Ray)

def Ray.atSite (s : Ray) (k i : Nat) := plus (s.mark k) (s.path i).p
def Ray.First (s : Ray) (k : Nat) : Prop :=
  seed (s.mark k) = false ∧ prior (chart atlas (s.mark k)) (s.time k) = 0 ∧
  ∃ a ∈ chart atlas (s.mark k), a.t = (s.time k : Int) ∧ a.d = s.face
def Ray.ReadOK (s : Ray) (k i : Nat) : Prop :=
  ink (if (s.path i).p = (0,0) then true else seed (s.atSite k i))
    (prior (chart atlas (s.atSite k i)) (s.time k) + tally s.path (s.path i).p i)
       = (s.path i).b
def Ray.Fresh (s : Ray) (k i : Nat) : Prop :=
  seed (s.atSite k i) = false ∧ prior (chart atlas (s.atSite k i)) (s.time k) = 0

structure ProofData (s : Ray) : Prop where
 shape : Shape s
 first : ∀ k, s.First k
 initial : ∀ k i, i < 798 → s.ReadOK k i
 far : ∀ k i, 590 ≤ i → i < 798 → s.Fresh k i

theorem prior_mono_zero {l : List E} {a b : Nat} (h : a ≤ b) (hz : prior l b = 0) :
    prior l a = 0 := by
 simp only [prior,List.countP_eq_zero,decide_eq_true_eq] at *
 intro e he
 have := hz e he
 omega

variable {R}
theorem ProofData.fresh (h : ProofData R) (i : Nat) (hi : 590 ≤ i) : ∀ k, R.Fresh k i := by
 induction i using Nat.strongRecOn with
 | ind t ih =>
   intro k
   by_cases ht : t < 798
   · exact h.far k t hi ht
   let j := t - 208
   have hj : 590 ≤ j := by unfold j; omega
   obtain ⟨a,b⟩ := ih j (by unfold j; omega) hj (k+1)
   have e : R.atSite k t = R.atSite (k+1) j := by
     unfold Ray.atSite
     rw [show t = j+208 by unfold j; omega,R.twice h.shape.size (by omega),R.mark_succ]
     simp only [Frame.move,plus,Prod.mk.injEq]; omega
   unfold Ray.Fresh
   rw [e]
   exact ⟨a,prior_mono_zero (R.time_mono k) b⟩

theorem ProofData.white (h : ProofData R) (k i : Nat) (hi : 590 ≤ i) :
    R.ReadOK k i ↔ ink false (tally R.path (R.path i).p i) = (R.path i).b := by
 have z := h.shape.far i hi
 have hp : (R.path i).p ≠ (0,0) := by
   intro eq
   rw [eq] at z
   cases e : R.face <;> rw [e] at z <;> simp [ahead] at z
 obtain ⟨a,b⟩ := h.fresh i hi k
 simp only [Ray.ReadOK,hp,if_false,a,b,Nat.zero_add]

theorem ProofData.reads (h : ProofData R) (k i : Nat) : R.ReadOK k i := by
 induction i using Nat.strongRecOn with
 | ind t ih =>
   by_cases ht : t < 798
   · exact h.initial k t ht
   let j := t - 208
   have hj : 590 ≤ j := by unfold j; omega
   have e := (h.white k j hj).mp (ih j (by unfold j; omega))
   apply (h.white k t (by omega)).mpr
   rw [show t = j+208 by unfold j; omega,R.twice h.shape.size (by omega)]
   simp only [Frame.move,h.shape.count_jump _ (h.shape.far j hj) j (by omega)]
   exact e

theorem hits_mono (B : Board) (p : Pt) {u t : Nat} (h : u ≤ t) :
    (run B u).hits p ≤ (run B t).hits p := by
 induction h with
 | refl => exact Nat.le_refl _
 | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem prior_agree (B C : Board) (p : Pt) (he : ∀ q, q ≠ p → B q = C q) (t : Nat)
    (ht : (run B t).hits p = 0) : run B t = run C t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   change (run B t).hits p + (if (run B t).p = p then 1 else 0) = 0 at ht
   have ne : (run B t).p ≠ p := by intro g; rw [if_pos g] at ht; omega
   rw [run,run,← ih (by omega)]
   unfold step State.read
   rw [he _ ne]

theorem ProofData.agree (h : ProofData R) (k t : Nat) (ht : t ≤ R.time k) :
    run (R.extra k) t = run seed t ∧ (run seed t).hits (R.mark k) = 0 := by
 have m := hits_mono seed (R.mark k) ht
 rw [(correctness.fits (R.time k)).hits,(h.first k).2.1] at m
 have z : (run seed t).hits (R.mark k) = 0 := Nat.eq_zero_of_le_zero m
 exact ⟨(prior_agree seed (R.extra k) (R.mark k) (by
   intro q ne; simp [Ray.extra,ne]) t z).symm,z⟩

structure Following (s : Ray) (k i : Nat) : Prop where
 pos : (run (s.extra k) (s.time k+i)).p = s.atSite k i
 dir : (run (s.extra k) (s.time k+i)).d = (s.path i).d
 count : ∀ p, (run (s.extra k) (s.time k+i)).hits (plus (s.mark k) p) =
    prior (chart atlas (plus (s.mark k) p)) (s.time k) + tally s.path p i

theorem Following.color {k i : Nat} (f : Following R k i) (h : ProofData R) :
   (run (R.extra k) (R.time k+i)).read (R.extra k) = (R.path i).b := by
 unfold State.read
 rw [f.pos]
 unfold Ray.atSite
 rw [f.count]
 have m (p q : Pt) : plus p q = p ↔ q = (0,0) := by cases p; cases q; simp [plus]; omega
 simpa only [Ray.extra,m,Ray.atSite] using h.reads k i

theorem ProofData.follows (h : ProofData R) (k i : Nat) : Following R k i := by
 induction i with
 | zero =>
   obtain ⟨a,ha,ht,hd⟩ := (h.first k).2.2
   have g := (correctness.fits _).unique (R.mark k) a ha ht
   have e := (h.agree k _ (Nat.le_refl _)).1
   constructor
   · rw [Nat.add_zero,e,Ray.atSite,h.shape.first.1]
     simpa [plus] using g.1.symm
   · rw [Nat.add_zero,e,h.shape.first.2,← hd,g.2]
   · intro p
     rw [Nat.add_zero,e,(correctness.fits _).hits,tally,Nat.add_zero]
 | succ i ih =>
   have col := ih.color h
   obtain ⟨p,d⟩ := h.shape.link i
   constructor
   · rw [Nat.add_succ,run]
     change go _ (turn _ _) = _
     rw [col,ih.pos,ih.dir]
     unfold Ray.atSite
     rw [translate,p]; rfl
   · rw [Nat.add_succ,run]
     change turn _ _ = _
     rw [col,ih.dir,d]; rfl
   · intro q
     rw [Nat.add_succ,run]
     simp only [step,ih.count,ih.pos,Ray.atSite,left_cancel,tally,Nat.add_assoc]
end Ant

/-  10. RayCheck  -/
namespace Ant

def earlier (t : Q) (e : Event Q) := (e.t.shift 1).le t
def timed (t : Q) (l : List (Event Q)) :=
 l.all fun e => earlier t e || t.le e.t

theorem time_rank {t : Q} {l : List (Event Q)} (r : Args) (h : timed t l) :
    prior (l.map (project r)) (t.atP r) = l.countP (earlier t) := by
 induction l with
 | nil => rfl
 | cons a l ih =>
    simp only [timed,List.all_cons,Bool.and_eq_true,Bool.or_eq_true] at h
    have e : a.t.atP r < t.atP r ↔ earlier t a = true := by
      have g : earlier t a = true → a.t.atP r < t.atP r := by
        intro y
        have z := Q.le_ev _ _ r y
        rw [Q.shift_ev] at z
        omega
      refine ⟨?_,g⟩
      intro d
      rcases h.1 with y|y
      · exact y
      · have := Q.le_ev _ _ r y
        omega
    have z := ih h.2
    simp only [prior,List.map_cons,List.countP_cons,project,decide_eq_true_eq,e] at z ⊢
    rw [z]

def Ray.poly (s : Ray) (x : L) : Q :=
 ((L.times 256 x).prod x).plus (((L.times s.A x).shift s.B).quad)

def Ray.siteX (s : Ray) (x : L) : L :=
 (L.times (s.delta.1+s.delta.1) x).shift s.base.1
def Ray.siteY (s : Ray) (x : L) : L :=
 (L.times (s.delta.2+s.delta.2) x).shift s.base.2

variable (R : Ray) (n : L) (r : Args) (k : Nat)

theorem Ray.poly_ok (h : n.atP r = k) : (R.poly n).atP r = R.time k := by
 simp [poly,Q.plus_ev,L.prod_ev,L.times_ev,L.quad_ev,L.shift_ev,h,
   time,Int.natCast_add,Int.natCast_mul,Int.add_assoc]

theorem Ray.site_ok (h : n.atP r = k) :
    ((R.siteX n).atP r,(R.siteY n).atP r) = R.mark k := by
 simp only [siteX,siteY,L.shift_ev,L.times_ev,h,mark]
 simp [Int.add_comm,Int.mul_comm]

def begins (s : Ray) (x : L) :=
 let a := s.siteX x
 let b := s.siteY x
 let l := forms atlas a b
 let T := s.poly x
 stable a b && fixedSite a b && !seed (a.c,b.c) &&
   timed T l && decide (l.countP (earlier T) = 0) &&
   l.any (fun e => decide (e.t = T ∧ e.d = s.face))

theorem begins_ok (h : n.atP r = k) (c : begins R n) : R.First k := by
 simp only [begins,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.any_eq_true] at c
 obtain ⟨⟨⟨⟨⟨hs,hf⟩,hb⟩,ht⟩,hz⟩,e,he,et,hd⟩ := c
 have m := R.site_ok n r k h
 have g := forms_ok atlas hs r
 rw [m] at g
 have y := (fixed_ok r hf).1
 rw [m,hb] at y
 unfold Ray.First
 rw [g,← R.poly_ok n r k h,time_rank r ht]
 refine ⟨y,hz,project r e,List.mem_map_of_mem he,?_,hd⟩
 simp [project,et]

def splash (s : Ray) (i : Nat) (p : Frame) (cnt : Nat) (x : L) : Bool :=
 let a := (s.siteX x).shift p.p.1
 let b := (s.siteY x).shift p.p.2
 let l := forms atlas a b
 let T := s.poly x
 let priorCount := l.countP (earlier T)
 let dark := seed (a.c,b.c)
 stable a b && fixedSite a b && timed T l &&
   decide (ink (if p.p = (0,0) then true else dark) (priorCount+cnt) = p.b) &&
   decide (590 ≤ i → dark = false ∧ priorCount = 0)

theorem splash_ok (h : n.atP r = k) (i : Nat)
    (c : splash R i (R.path i) (tally R.path (R.path i).p i) n) :
    R.ReadOK k i ∧ (590 ≤ i → R.Fresh k i) := by
 simp only [splash,Bool.and_eq_true,decide_eq_true_eq] at c
 obtain ⟨⟨⟨⟨hs,hf⟩,ht⟩,h1⟩,h2⟩ := c
 have g := forms_ok atlas hs r
 have y := (fixed_ok r hf).1
 have e : (((R.siteX n).shift (R.path i).p.1).atP r,
            ((R.siteY n).shift (R.path i).p.2).atP r) = R.atSite k i := by
    simp only [L.shift_ev,Ray.atSite,← R.site_ok n r k h,plus]
 rw [e] at g y
 unfold Ray.ReadOK Ray.Fresh
 rw [y,g,← R.poly_ok n r k h,time_rank r ht]
 exact ⟨h1,h2⟩

def line (i : Nat) : L := if i < 12 then L.const i else ⟨12,1,0⟩
theorem lines (j : Nat) : ∃ (i : Nat) (r : Args), i < 13 ∧ (line i).atP r = j := by
 refine ⟨min j 12,⟨(j:Int)-min j 12,0,by omega,by omega⟩,by omega,?_⟩
 simp [line,L.const,L.atP]
 split <;> simp <;> omega

def rangeCheck (s : Ray) : Bool :=
 s.shape && ((List.range 13).all fun j => begins s (line j)) &&
 ((List.range 798).all fun i =>
   let p := s.path i
   let t := tally s.path p.p i
   (List.range 13).all fun j => splash s i p t (line j))

theorem check_sound (c : rangeCheck R) : ProofData R := by
 simp only [rangeCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range] at c
 constructor
 · exact R.shape_ok c.1.1
 · intro a
   obtain ⟨i,u,hi,h⟩ := lines a
   exact begins_ok R _ u a h (c.1.2 i hi)
 · intro a i hi
   obtain ⟨j,u,hj,h⟩ := lines a
   exact (splash_ok R _ u a h i (c.2 i hi j hj)).1
 · intro a i lo hi
   obtain ⟨j,u,hj,h⟩ := lines a
   exact (splash_ok R _ u a h i (c.2 i hi j hj)).2 lo

def parsePath (v : String) : Array Frame :=
 ((v.splitOn ";").map fun row =>
   match nums row with
   | [a,b,d,c] => Frame.mk (a,b)
     (match d with | 0 => .n | 1 => .e | 2 => .s | _ => .w) (decide (c = 1))
   | _ => default).toArray

end Ant

/-  11. Rays  -/
namespace Ant

def SE : Ray := ⟨(13,-7),(2,-2),.s, 1624, 2130, parsePath "0,0,2,1;1,0,1,0;1,-1,2,0;0,-1,3,0;0,0,0,0;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,1;0,0,2,1;1,0,1,1;1,1,0,0;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,1;1,2,3,0;1,3,0,1;0,3,3,0;0,4,0,0;1,4,1,0;1,3,2,0;0,3,3,1;0,2,2,0;-1,2,3,0;-1,3,0,0;0,3,1,0;0,2,2,1;1,2,1,1;1,3,0,1;0,3,3,1;0,2,2,0;-1,2,3,1;-1,1,2,1;0,1,1,0;0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,1;0,2,0,1;-1,2,3,0;-1,3,0,1;-2,3,3,1;-2,2,2,1;-1,2,1,1;-1,3,0,0;0,3,1,0;0,2,2,0;-1,2,3,0;-1,3,0,1;-2,3,3,0;-2,4,0,0;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,0;-3,2,3,1;-3,1,2,1;-2,1,1,0;-2,0,2,1;-1,0,1,1;-1,1,0,1;-2,1,3,1;-2,0,2,0;-3,0,3,0;-3,1,0,0;-2,1,1,0;-2,0,2,1;-1,0,1,0;-1,-1,2,1;0,-1,1,1;0,0,0,1;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,0;-1,-2,3,1;-1,-3,2,0;-2,-3,3,0;-2,-2,0,1;-3,-2,3,0;-3,-1,0,0;-2,-1,1,1;-2,0,0,1;-3,0,3,1;-3,-1,2,1;-2,-1,1,0;-2,-2,2,0;-3,-2,3,1;-3,-3,2,0;-4,-3,3,0;-4,-2,0,1;-5,-2,3,1;-5,-3,2,0;-6,-3,3,1;-6,-4,2,0;-7,-4,3,0;-7,-3,0,0;-6,-3,1,0;-6,-4,2,1;-5,-4,1,1;-5,-3,0,1;-6,-3,3,1;-6,-4,2,0;-7,-4,3,1;-7,-5,2,0;-8,-5,3,0;-8,-4,0,0;-7,-4,1,0;-7,-5,2,1;-6,-5,1,1;-6,-4,0,1;-7,-4,3,1;-7,-5,2,0;-8,-5,3,1;-8,-6,2,1;-7,-6,1,1;-7,-5,0,1;-8,-5,3,0;-8,-4,0,1;-9,-4,3,0;-9,-3,0,0;-8,-3,1,0;-8,-4,2,0;-9,-4,3,1;-9,-5,2,1;-8,-5,1,1;-8,-4,0,1;-9,-4,3,0;-9,-3,0,1;-10,-3,3,0;-10,-2,0,0;-9,-2,1,1;-9,-1,0,0;-8,-1,1,0;-8,-2,2,1;-7,-2,1,0;-7,-3,2,1;-6,-3,1,0;-6,-4,2,0;-7,-4,3,0;-7,-3,0,0;-6,-3,1,1;-6,-2,0,1;-7,-2,3,1;-7,-3,2,1;-6,-3,1,0;-6,-4,2,1;-5,-4,1,0;-5,-5,2,1;-4,-5,1,0;-4,-6,2,0;-5,-6,3,0;-5,-5,0,0;-4,-5,1,1;-4,-4,0,1;-5,-4,3,1;-5,-5,2,1;-4,-5,1,0;-4,-6,2,1;-3,-6,1,1;-3,-5,0,0;-2,-5,1,0;-2,-6,2,0;-3,-6,3,0;-3,-5,0,1;-4,-5,3,1;-4,-6,2,0;-5,-6,3,1;-5,-7,2,1;-4,-7,1,0;-4,-8,2,0;-5,-8,3,0;-5,-7,0,0;-4,-7,1,1;-4,-6,0,1;-5,-6,3,0;-5,-5,0,0;-4,-5,1,0;-4,-6,2,0;-5,-6,3,1;-5,-7,2,1;-4,-7,1,0;-4,-8,2,1;-3,-8,1,0;-3,-9,2,0;-4,-9,3,0;-4,-8,0,0;-3,-8,1,1;-3,-7,0,0;-2,-7,1,1;-2,-6,0,1;-3,-6,3,1;-3,-7,2,1;-2,-7,1,0;-2,-8,2,0;-3,-8,3,0;-3,-7,0,0;-2,-7,1,1;-2,-6,0,0;-1,-6,1,0;-1,-7,2,1;0,-7,1,0;0,-8,2,0;-1,-8,3,0;-1,-7,0,0;0,-7,1,1;0,-6,0,1;-1,-6,3,1;-1,-7,2,1;0,-7,1,0;0,-8,2,1;1,-8,1,0;1,-9,2,0;0,-9,3,0;0,-8,0,0;1,-8,1,1;1,-7,0,0;2,-7,1,0;2,-8,2,0;1,-8,3,0;1,-7,0,1;0,-7,3,1;0,-8,2,1;1,-8,1,1;1,-7,0,0;2,-7,1,1;2,-6,0,0;3,-6,1,0;3,-7,2,0;2,-7,3,0;2,-6,0,1;1,-6,3,0;1,-5,0,1;0,-5,3,1;0,-6,2,0;-1,-6,3,0;-1,-5,0,1;-2,-5,3,1;-2,-6,2,1;-1,-6,1,1;-1,-5,0,0;0,-5,1,0;0,-6,2,1;1,-6,1,1;1,-5,0,0;2,-5,1,0;2,-6,2,0;1,-6,3,0;1,-5,0,1;0,-5,3,1;0,-6,2,0;-1,-6,3,0;-1,-5,0,1;-2,-5,3,0;-2,-4,0,1;-3,-4,3,1;-3,-5,2,0;-4,-5,3,1;-4,-6,2,1;-3,-6,1,0"⟩
def SW : Ray := ⟨(-5,-16),(-2,-2),.w, 1816, 2797, parsePath "0,0,3,1;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,0;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,1;0,0,3,1;0,-1,2,1;1,-1,1,0;1,-2,2,1;2,-2,1,0;2,-3,2,0;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,0;3,-1,1,0;3,-2,2,0;2,-2,3,0;2,-1,0,1;1,-1,3,1;1,-2,2,1;2,-2,1,1;2,-1,0,0;3,-1,1,1;3,0,0,0;4,0,1,0;4,-1,2,0;3,-1,3,0;3,0,0,1;2,0,3,0;2,1,0,0;3,1,1,0;3,0,2,0;2,0,3,1;2,-1,2,1;3,-1,1,1;3,0,0,1;2,0,3,0;2,1,0,1;1,1,3,1;1,0,2,0;0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,1;2,0,1,1;2,1,0,0;3,1,1,1;3,2,0,1;2,2,3,1;2,1,2,1;3,1,1,0;3,0,2,0;2,0,3,0;2,1,0,0;3,1,1,1;3,2,0,0;4,2,1,0;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,0;2,3,0,1;1,3,3,1;1,2,2,0;0,2,3,1;0,1,2,1;1,1,1,1;1,2,0,1;0,2,3,0;0,3,0,0;1,3,1,0;1,2,2,0;0,2,3,1;0,1,2,0;-1,1,3,1;-1,0,2,1;0,0,1,1;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,0;-2,1,0,1;-3,1,3,0;-3,2,0,0;-2,2,1,1;-2,3,0,0;-1,3,1,0;-1,2,2,1;0,2,1,1;0,3,0,1;-1,3,3,1;-1,2,2,0;-2,2,3,0;-2,3,0,1;-3,3,3,0;-3,4,0,0;-2,4,1,1;-2,5,0,1;-3,5,3,0;-3,6,0,1;-4,6,3,0;-4,7,0,0;-3,7,1,0;-3,6,2,0;-4,6,3,1;-4,5,2,1;-3,5,1,1;-3,6,0,1;-4,6,3,0;-4,7,0,1;-5,7,3,0;-5,8,0,0;-4,8,1,0;-4,7,2,0;-5,7,3,1;-5,6,2,1;-4,6,1,1;-4,7,0,1;-5,7,3,0;-5,8,0,1;-6,8,3,1;-6,7,2,1;-5,7,1,1;-5,8,0,0;-4,8,1,1;-4,9,0,0;-3,9,1,0;-3,8,2,0;-4,8,3,0;-4,9,0,1;-5,9,3,1;-5,8,2,1;-4,8,1,1;-4,9,0,0;-3,9,1,1;-3,10,0,0;-2,10,1,0;-2,9,2,1;-1,9,1,0;-1,8,2,0;-2,8,3,1;-2,7,2,0;-3,7,3,1;-3,6,2,0;-4,6,3,0;-4,7,0,0;-3,7,1,0;-3,6,2,1;-2,6,1,1;-2,7,0,1;-3,7,3,1;-3,6,2,0;-4,6,3,1;-4,5,2,0;-5,5,3,1;-5,4,2,0;-6,4,3,0;-6,5,0,0;-5,5,1,0;-5,4,2,1;-4,4,1,1;-4,5,0,1;-5,5,3,1;-5,4,2,0;-6,4,3,1;-6,3,2,1;-5,3,1,0;-5,2,2,0;-6,2,3,0;-6,3,0,0;-5,3,1,1;-5,4,0,1;-6,4,3,0;-6,5,0,1;-7,5,3,1;-7,4,2,0;-8,4,3,0;-8,5,0,0;-7,5,1,0;-7,4,2,1;-6,4,1,1;-6,5,0,0;-5,5,1,0;-5,4,2,0;-6,4,3,0;-6,5,0,1;-7,5,3,1;-7,4,2,0;-8,4,3,1;-8,3,2,0;-9,3,3,0;-9,4,0,0;-8,4,1,0;-8,3,2,1;-7,3,1,0;-7,2,2,1;-6,2,1,1;-6,3,0,1;-7,3,3,1;-7,2,2,0;-8,2,3,0;-8,3,0,0;-7,3,1,0;-7,2,2,1;-6,2,1,0;-6,1,2,0;-7,1,3,1;-7,0,2,0;-8,0,3,0;-8,1,0,0;-7,1,1,0;-7,0,2,1;-6,0,1,1;-6,1,0,1;-7,1,3,1;-7,0,2,0;-8,0,3,1;-8,-1,2,0;-9,-1,3,0;-9,0,0,0;-8,0,1,0;-8,-1,2,1;-7,-1,1,0;-7,-2,2,0;-8,-2,3,0;-8,-1,0,0;-7,-1,1,1;-7,0,0,1;-8,0,3,1;-8,-1,2,1;-7,-1,1,0;-7,-2,2,1;-6,-2,1,0;-6,-3,2,0;-7,-3,3,0;-7,-2,0,0;-6,-2,1,1;-6,-1,0,0;-5,-1,1,1;-5,0,0,1;-6,0,3,0;-6,1,0,0;-5,1,1,1;-5,2,0,1;-6,2,3,1;-6,1,2,1;-5,1,1,0;-5,0,2,0;-6,0,3,1;-6,-1,2,1;-5,-1,1,0;-5,-2,2,0;-6,-2,3,0;-6,-1,0,0;-5,-1,1,1;-5,0,0,1;-6,0,3,0;-6,1,0,0;-5,1,1,1;-5,2,0,0;-4,2,1,1;-4,3,0,1;-5,3,3,0;-5,4,0,1;-6,4,3,1;-6,3,2,0"⟩
def NE : Ray := ⟨(8,13),(2,2),.e, 1944, 3283, parsePath "0,0,1,1;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,0;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,1;0,0,1,1;0,1,0,1;-1,1,3,0;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,0;-3,1,3,1;-3,0,2,0;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,1;-2,0,1,0;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,1;-2,1,0,1;-3,1,3,1;-3,0,2,1;-2,0,1,0;-2,-1,2,1;-1,-1,1,1;-1,0,0,0;0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,1;-2,0,3,1;-2,-1,2,0;-3,-1,3,1;-3,-2,2,1;-2,-2,1,1;-2,-1,0,1;-3,-1,3,0;-3,0,0,0;-2,0,1,0;-2,-1,2,0;-3,-1,3,1;-3,-2,2,0;-4,-2,3,0;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,0;-2,-3,2,1;-1,-3,1,1;-1,-2,0,0;0,-2,1,1;0,-1,0,1;-1,-1,3,1;-1,-2,2,1;0,-2,1,0;0,-3,2,0;-1,-3,3,0;-1,-2,0,0;0,-2,1,1;0,-1,0,0;1,-1,1,1;1,0,0,1;0,0,3,1;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,0;2,0,1,0;2,-1,2,1;3,-1,1,0;3,-2,2,0;2,-2,3,1;2,-3,2,0;1,-3,3,0;1,-2,0,1;0,-2,3,1;0,-3,2,1;1,-3,1,1;1,-2,0,0;2,-2,1,0;2,-3,2,1;3,-3,1,0;3,-4,2,0;2,-4,3,1;2,-5,2,1;3,-5,1,0;3,-6,2,1;4,-6,1,0;4,-7,2,0;3,-7,3,0;3,-6,0,0;4,-6,1,1;4,-5,0,1;3,-5,3,1;3,-6,2,1;4,-6,1,0;4,-7,2,1;5,-7,1,0;5,-8,2,0;4,-8,3,0;4,-7,0,0;5,-7,1,1;5,-6,0,1;4,-6,3,1;4,-7,2,1;5,-7,1,0;5,-8,2,1;6,-8,1,1;6,-7,0,1;5,-7,3,1;5,-8,2,0;4,-8,3,1;4,-9,2,0;3,-9,3,0;3,-8,0,0;4,-8,1,0;4,-9,2,1;5,-9,1,1;5,-8,0,1;4,-8,3,1;4,-9,2,0;3,-9,3,1;3,-10,2,0;2,-10,3,0;2,-9,0,1;1,-9,3,0;1,-8,0,0;2,-8,1,1;2,-7,0,0;3,-7,1,1;3,-6,0,0;4,-6,1,0;4,-7,2,0;3,-7,3,0;3,-6,0,1;2,-6,3,1;2,-7,2,1;3,-7,1,1;3,-6,0,0;4,-6,1,1;4,-5,0,0;5,-5,1,1;5,-4,0,0;6,-4,1,0;6,-5,2,0;5,-5,3,0;5,-4,0,1;4,-4,3,1;4,-5,2,1;5,-5,1,1;5,-4,0,0;6,-4,1,1;6,-3,0,1;5,-3,3,0;5,-2,0,0;6,-2,1,0;6,-3,2,0;5,-3,3,1;5,-4,2,1;6,-4,1,0;6,-5,2,1;7,-5,1,1;7,-4,0,0;8,-4,1,0;8,-5,2,0;7,-5,3,0;7,-4,0,1;6,-4,3,1;6,-5,2,0;5,-5,3,0;5,-4,0,0;6,-4,1,0;6,-5,2,1;7,-5,1,1;7,-4,0,0;8,-4,1,1;8,-3,0,0;9,-3,1,0;9,-4,2,0;8,-4,3,0;8,-3,0,1;7,-3,3,0;7,-2,0,1;6,-2,3,1;6,-3,2,1;7,-3,1,1;7,-2,0,0;8,-2,1,0;8,-3,2,0;7,-3,3,0;7,-2,0,1;6,-2,3,0;6,-1,0,0;7,-1,1,1;7,0,0,0;8,0,1,0;8,-1,2,0;7,-1,3,0;7,0,0,1;6,0,3,1;6,-1,2,1;7,-1,1,1;7,0,0,0;8,0,1,1;8,1,0,0;9,1,1,0;9,0,2,0;8,0,3,0;8,1,0,1;7,1,3,0;7,2,0,0;8,2,1,0;8,1,2,0;7,1,3,1;7,0,2,1;8,0,1,1;8,1,0,1;7,1,3,0;7,2,0,1;6,2,3,0;6,3,0,0;7,3,1,0;7,2,2,0;6,2,3,1;6,1,2,0;5,1,3,1;5,0,2,1;6,0,1,0;6,-1,2,0;5,-1,3,1;5,-2,2,1;6,-2,1,1;6,-1,0,1;5,-1,3,0;5,0,0,0;6,0,1,1;6,1,0,1;5,1,3,0;5,2,0,0;6,2,1,0;6,1,2,0;5,1,3,1;5,0,2,1;6,0,1,0;6,-1,2,0;5,-1,3,1;5,-2,2,0;4,-2,3,1;4,-3,2,1;5,-3,1,0;5,-4,2,1;6,-4,1,1;6,-3,0,0"⟩
def NW : Ray := ⟨(-14,6),(-2,2),.n, 2008, 3480, parsePath "0,0,0,1;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,0;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,1;0,0,0,1;-1,0,3,1;-1,-1,2,0;-2,-1,3,1;-2,-2,2,0;-3,-2,3,0;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,0;-1,-3,2,0;-2,-3,3,0;-2,-2,0,0;-1,-2,1,1;-1,-1,0,1;-2,-1,3,1;-2,-2,2,1;-1,-2,1,0;-1,-3,2,1;0,-3,1,0;0,-4,2,0;-1,-4,3,0;-1,-3,0,0;0,-3,1,1;0,-2,0,0;1,-2,1,0;1,-3,2,0;0,-3,3,0;0,-2,0,1;-1,-2,3,1;-1,-3,2,1;0,-3,1,1;0,-2,0,0;1,-2,1,1;1,-1,0,1;0,-1,3,0;0,0,0,0;1,0,1,0;1,-1,2,0;0,-1,3,1;0,-2,2,1;1,-2,1,0;1,-3,2,1;2,-3,1,1;2,-2,0,1;1,-2,3,1;1,-3,2,0;0,-3,3,0;0,-2,0,0;1,-2,1,0;1,-3,2,1;2,-3,1,0;2,-4,2,0;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,0;3,-2,1,1;3,-1,0,1;2,-1,3,0;2,0,0,1;1,0,3,1;1,-1,2,1;2,-1,1,1;2,0,0,0;3,0,1,0;3,-1,2,0;2,-1,3,0;2,0,0,1;1,0,3,0;1,1,0,1;0,1,3,1;0,0,2,1;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,0;0,2,0,0;1,2,1,1;1,3,0,0;2,3,1,0;2,2,2,1;3,2,1,0;3,1,2,0;2,1,3,1;2,0,2,1;3,0,1,1;3,1,0,1;2,1,3,0;2,2,0,0;3,2,1,1;3,3,0,0;4,3,1,0;4,2,2,1;5,2,1,1;5,3,0,0;6,3,1,1;6,4,0,0;7,4,1,0;7,3,2,0;6,3,3,0;6,4,0,1;5,4,3,1;5,3,2,1;6,3,1,1;6,4,0,0;7,4,1,1;7,5,0,0;8,5,1,0;8,4,2,0;7,4,3,0;7,5,0,1;6,5,3,1;6,4,2,1;7,4,1,1;7,5,0,0;8,5,1,1;8,6,0,1;7,6,3,1;7,5,2,1;8,5,1,0;8,4,2,1;9,4,1,0;9,3,2,0;8,3,3,0;8,4,0,0;9,4,1,1;9,5,0,1;8,5,3,1;8,4,2,1;9,4,1,0;9,3,2,1;10,3,1,0;10,2,2,0;9,2,3,1;9,1,2,0;8,1,3,0;8,2,0,1;7,2,3,0;7,3,0,1;6,3,3,0;6,4,0,0;7,4,1,0;7,3,2,0;6,3,3,1;6,2,2,1;7,2,1,1;7,3,0,1;6,3,3,0;6,4,0,1;5,4,3,0;5,5,0,1;4,5,3,0;4,6,0,0;5,6,1,0;5,5,2,0;4,5,3,1;4,4,2,1;5,4,1,1;5,5,0,1;4,5,3,0;4,6,0,1;3,6,3,1;3,5,2,0;2,5,3,0;2,6,0,0;3,6,1,0;3,5,2,1;4,5,1,1;4,6,0,0;5,6,1,1;5,7,0,1;4,7,3,0;4,8,0,0;5,8,1,0;5,7,2,0;4,7,3,1;4,6,2,1;5,6,1,0;5,5,2,0;4,5,3,0;4,6,0,0;5,6,1,1;5,7,0,1;4,7,3,0;4,8,0,1;3,8,3,0;3,9,0,0;4,9,1,0;4,8,2,0;3,8,3,1;3,7,2,0;2,7,3,1;2,6,2,1;3,6,1,1;3,7,0,1;2,7,3,0;2,8,0,0;3,8,1,0;3,7,2,0;2,7,3,1;2,6,2,0;1,6,3,0;1,7,0,1;0,7,3,0;0,8,0,0;1,8,1,0;1,7,2,0;0,7,3,1;0,6,2,1;1,6,1,1;1,7,0,1;0,7,3,0;0,8,0,1;-1,8,3,0;-1,9,0,0;0,9,1,0;0,8,2,0;-1,8,3,1;-1,7,2,0;-2,7,3,0;-2,8,0,0;-1,8,1,0;-1,7,2,1;0,7,1,1;0,8,0,1;-1,8,3,1;-1,7,2,0;-2,7,3,1;-2,6,2,0;-3,6,3,0;-3,7,0,0;-2,7,1,0;-2,6,2,1;-1,6,1,0;-1,5,2,1;0,5,1,1;0,6,0,0;1,6,1,0;1,5,2,1;2,5,1,1;2,6,0,1;1,6,3,1;1,5,2,0;0,5,3,0;0,6,0,1;-1,6,3,1;-1,5,2,0;-2,5,3,0;-2,6,0,0;-1,6,1,0;-1,5,2,1;0,5,1,1;0,6,0,0;1,6,1,0;1,5,2,1;2,5,1,0;2,4,2,1;3,4,1,1;3,5,0,0;4,5,1,1;4,6,0,1;3,6,3,0"⟩
end Ant

/-  12. Checked  -/
namespace Ant

def shortTest (s : Ray) : Bool :=
 (List.range 103).all fun u => (List.range 104).any fun v =>
    decide ((s.path (174+v)).b ≠ (s.path (174+v+(u+1))).b)
def certificate (s : Ray) : Bool := rangeCheck s && shortTest s
theorem SE_ok : certificate SE = true := by native_decide
theorem SW_ok : certificate SW = true := by native_decide
theorem NE_ok : certificate NE = true := by native_decide
theorem NW_ok : certificate NW = true := by native_decide
end Ant

/-  13. Steering  -/
namespace Ant

def addMark (m : Pt) : Board := fun p => if p = m then true else seed p
def readAt (B : Board) (t : Nat) := (run B t).read B

/-- The two runs agree up to first contact, including the incoming pose.
The read at contact changes. From T+174 onwards every 104 steps translate
the path by v, preserving both heading and color. The onset is sharp and
there is no smaller period of the tail. -/
structure Control (m v : Pt) (T : Nat) : Prop where
 white : seed m = false
 agree : ∀ t ≤ T, run (addMark m) t = run seed t
 missed : ∀ t < T, (run seed t).p ≠ m
 hit : (run seed T).p = m
 changed : readAt (addMark m) T ≠ readAt seed T
 highway : ∀ t ≥ T+174,
   (run (addMark m) (t+104)).p = plus (run (addMark m) t).p v ∧
   (run (addMark m) (t+104)).d = (run (addMark m) t).d ∧
   readAt (addMark m) (t+104) = readAt (addMark m) t
 sharp : readAt (addMark m) (T+173) ≠ readAt (addMark m) (T+277)
 least : ∀ u : Nat, 0 < u → u < 104 → ∃ j : Nat, j < 104 ∧
   readAt (addMark m) (T+174+j) ≠ readAt (addMark m) (T+174+j+u)

theorem controls {R : Ray} (c : certificate R) (k : Nat) :
    Control (R.mark k) R.delta (R.time k) := by
 simp only [certificate,Bool.and_eq_true] at c
 have h := check_sound R c.1
 have e : (run seed (R.time k)).p = R.mark k := by
   obtain ⟨a,ha,ht,_⟩ := (h.first k).2.2
   exact ((correctness.fits _).unique _ a ha ht).1.symm
 have col (i : Nat) : readAt (addMark (R.mark k)) (R.time k+i) = (R.path i).b :=
   (h.follows k i).color h
 refine ⟨(h.first k).1,fun t ht => (h.agree k t ht).1,?_,e,?_,?_,?_,?_⟩
 · intro t ht eq
   have g := (h.agree k (t+1) ht).2
   change (run seed t).hits (R.mark k) + (if (run seed t).p = R.mark k then 1 else 0) = 0 at g
   rw [if_pos eq] at g
   omega
 · obtain ⟨g,z⟩ := h.agree k (R.time k) (Nat.le_refl _)
   change run (addMark (R.mark k)) (R.time k) = _ at g
   unfold readAt State.read
   rw [g,e,z,(h.first k).1]
   simp [ink,addMark]
 · intro t ht
   let i := t-R.time k
   have hi : 174 ≤ i := by unfold i; omega
   rw [show t = R.time k+i by unfold i; omega,Nat.add_assoc (R.time k) i 104]
   change (run (R.extra k) (R.time k+(i+104))).p = plus (run (R.extra k) (R.time k+i)).p R.delta ∧
         (run (R.extra k) (R.time k+(i+104))).d = (run (R.extra k) (R.time k+i)).d ∧ _
   rw [(h.follows k (i+104)).pos,(h.follows k i).pos,
       (h.follows k (i+104)).dir,(h.follows k i).dir,col,col]
   simp only [Ray.atSite,R.period h.shape.size hi,Frame.move,plus,Int.add_assoc]
   simp
 · rw [col,col]; exact h.shape.diff
 · intro u hu hl
   have f := c.2
   simp only [shortTest,List.all_eq_true,List.any_eq_true,List.mem_range,decide_eq_true_eq] at f
   obtain ⟨j,hj,d⟩ := f (u-1) (by omega)
   refine ⟨j,hj,?_⟩
   rw [Nat.add_assoc (R.time k) 174 j,Nat.add_assoc (R.time k) (174+j) u,col,col]
   rwa [Nat.sub_add_cancel hu] at d

theorem northeast (k : Nat) :
   Control (8+(k:Int)*4,13+(k:Int)*4) (2,2) (256*k*k+1944*k+3283) :=
 controls NE_ok k

theorem northwest (k : Nat) :
   Control (-14+(k:Int)*(-4),6+(k:Int)*4) (-2,2) (256*k*k+2008*k+3480) :=
 controls NW_ok k

theorem southeast (k : Nat) :
   Control (13+(k:Int)*4,-7+(k:Int)*(-4)) (2,-2) (256*k*k+1624*k+2130) :=
 controls SE_ok k

theorem southwest (k : Nat) :
   Control (-5+(k:Int)*(-4),-16+(k:Int)*(-4)) (-2,-2) (256*k*k+1816*k+2797) :=
 controls SW_ok k

theorem example_12_17 : Control (12,17) (2,2) 5483 := northeast 1
#print axioms northeast
#print axioms northwest
#print axioms southeast
#print axioms southwest
end Ant

/-  14. Join  -/
namespace Ant

def shade (B : Board) (t : Nat) (p : Pt) := ink (B p) ((run B t).hits p)

theorem shade_next (B : Board) (t : Nat) (p : Pt) :
   shade B (t+1) p = if (run B t).p = p then !(shade B t p) else shade B t p := by
 simp only [shade,run,step]
 split <;> simp [ink]

def Future (B : Board) (t : Nat) (q : Pt) := ∃ i, (run B (t+i)).p = q

theorem hits_before (B : Board) (t : Nat) (p : Pt) (h : 0 < (run B t).hits p) :
    ∃ i, i < t ∧ (run B i).p = p := by
 induction t with
 | zero => simp [run] at h
 | succ t ih =>
   by_cases he : (run B t).p = p
   · exact ⟨t,by omega,he⟩
   · have g : 0 < (run B t).hits p := by simpa [run,step,he] using h
     obtain ⟨i,hi,hp⟩ := ih g
     exact ⟨i,by omega,hp⟩

theorem later_iff (t : Nat) (q : Pt) :
    Future seed t q ↔ (run seed t).hits q < (chart atlas q).length := by
 obtain ⟨T,hT⟩ := correctness.eventually q
 constructor
 · rintro ⟨i,he⟩
   have h1 := hits_mono seed q (show t ≤ t+i by omega)
   have h2 := hits_mono seed q (show t+i+1 ≤ t+i+1+T by omega)
   rw [hT (t+i+1+T) (by omega)] at h2
   change (run seed (t+i)).hits q + (if (run seed (t+i)).p = q then 1 else 0) ≤ _ at h2
   rw [if_pos he] at h2
   omega
 · intro h
   apply Classical.byContradiction
   intro nh
   have same (i : Nat) : (run seed (t+i)).hits q = (run seed t).hits q := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have ne : (run seed (t+i)).p ≠ q := fun e => nh ⟨i,e⟩
        rw [Nat.add_succ,run]
        change (run seed (t+i)).hits q + (if (run seed (t+i)).p = q then 1 else 0) = _
        rw [if_neg ne,Nat.add_zero,ih]
   have g := same T
   rw [hT _ (by omega)] at g
   omega

structure Joined (B : Board) (u v : Nat) : Prop where
 pos : (run seed u).p = (run B v).p
 dir : (run seed u).d = (run B v).d
 same : ∀ q, Future seed u q → shade seed u q = shade B v q
 kept : ∀ q, ¬Future seed u q → 0 < (run B v).hits q

theorem Joined.tailEq {B u v} (h : Joined B u v) (i : Nat) :
    (run seed (u+i)).p = (run B (v+i)).p ∧ (run seed (u+i)).d = (run B (v+i)).d ∧
    ∀ q, Future seed u q → shade seed (u+i) q = shade B (v+i) q := by
 induction i with
 | zero => exact ⟨h.pos,h.dir,h.same⟩
 | succ i ih =>
   have color := ih.2.2 _ ⟨i,rfl⟩
   have d : (run seed (u+i)).read seed = (run B (v+i)).read B := by
     change shade seed (u+i) (run seed (u+i)).p = shade B _ _
     rw [color,ih.1]
   rw [Nat.add_succ,Nat.add_succ]
   refine ⟨?_,?_,?_⟩
   · simp only [run,step,ih.1,ih.2.1,d]
   · simp only [run,step,ih.2.1,d]
   · intro q hq
     rw [shade_next,shade_next,ih.1,ih.2.2 _ hq]

theorem Joined.covers {B u v} (h : Joined B u v) (q : Pt) : ∃ t, (run B t).p = q := by
 by_cases f : Future seed u q
 · obtain ⟨i,eq⟩ := f
   exact ⟨v+i,(h.tailEq i).1.symm.trans eq⟩
 · obtain ⟨i,_,e⟩ := hits_before _ _ _ (h.kept q f)
   exact ⟨i,e⟩

theorem untouched (B : Board) (t u : Nat) (p : Pt)
    (h : ∀ i < u, (run B (t+i)).p ≠ p) :
    (run B (t+u)).hits p = (run B t).hits p := by
 induction u with
 | zero => rfl
 | succ u ih =>
   rw [Nat.add_succ,run]
   simp only [step, if_neg (h u (by omega)),Nat.add_zero]
   exact ih fun i hi => h i (by omega)
end Ant

/-  15. Detour  -/
namespace Ant

structure Route (R : Ray) (k len : Nat) : Prop where
 first : R.First k
 enter : (R.path 0).p = (0,0) ∧ (R.path 0).d = R.face
 link : ∀ i < len, Link (R.path i) (R.path (i+1))
 reads : ∀ i < len, R.ReadOK k i

variable {R : Ray} {k len : Nat}
theorem Route.agree (h : Route R k len) (t : Nat) (ht : t ≤ R.time k) :
    run (R.extra k) t = run seed t ∧ (run seed t).hits (R.mark k) = 0 := by
 have m := hits_mono seed (R.mark k) ht
 rw [(correctness.fits (R.time k)).hits,h.first.2.1] at m
 have z : (run seed t).hits (R.mark k) = 0 := Nat.eq_zero_of_le_zero m
 exact ⟨(prior_agree seed (R.extra k) (R.mark k) (by
   intro q ne; simp [Ray.extra,ne]) t z).symm,z⟩

theorem Following.read_of {i : Nat} (f : Following R k i) (h : R.ReadOK k i) :
   (run (R.extra k) (R.time k+i)).read (R.extra k) = (R.path i).b := by
 unfold State.read
 rw [f.pos]
 unfold Ray.atSite
 rw [f.count]
 have m (p q : Pt) : plus p q = p ↔ q = (0,0) := by cases p; cases q; simp [plus]; omega
 simpa only [Ray.extra,m,Ray.atSite] using h

theorem Route.follows (h : Route R k len) (i : Nat) (hi : i ≤ len) : Following R k i := by
 induction i with
 | zero =>
   obtain ⟨a,ha,ht,hd⟩ := h.first.2.2
   have g := (correctness.fits _).unique (R.mark k) a ha ht
   have e := (h.agree _ (Nat.le_refl _)).1
   constructor
   · rw [Nat.add_zero,e,Ray.atSite,h.enter.1]
     simpa [plus] using g.1.symm
   · rw [Nat.add_zero,e,h.enter.2,← hd,g.2]
   · intro p
     rw [Nat.add_zero,e,(correctness.fits _).hits,tally,Nat.add_zero]
 | succ i ih =>
   have ih := ih (by omega)
   have col := ih.read_of (h.reads i hi)
   obtain ⟨p,d⟩ := h.link i hi
   constructor
   · rw [Nat.add_succ,run]
     change go _ (turn _ _) = _
     rw [col,ih.pos,ih.dir]
     unfold Ray.atSite
     rw [translate,p]; rfl
   · rw [Nat.add_succ,run]
     change turn _ _ = _
     rw [col,ih.dir,d]; rfl
   · intro q
     rw [Nat.add_succ,run]
     simp only [step,ih.count,ih.pos,Ray.atSite,left_cancel,tally,Nat.add_assoc]

structure Detour where
 ray : Ray
 old : Nat
 len : Nat
 frames : Array Frame

def Detour.src (D : Detour) (i : Nat) : Frame := D.frames[i]?.getD default
def Detour.touched (D : Detour) : List Pt :=
 (0,0) :: (((List.range D.old).map fun i => (D.src i).p) ++
           ((List.range D.len).map fun i => (D.ray.path i).p))

def Guard (p : Pt) (b : Bool) (before after total added : Nat) : Prop :=
 (after < total → ink b after = ink (if p = (0,0) then true else b) (before+added)) ∧
 (¬after < total → 0 < before+added)

instance (p : Pt) (b : Bool) (x y z w : Nat) : Decidable (Guard p b x y z w) := by
 unfold Guard
 infer_instance

def Detour.safe (D : Detour) (j : Nat) (p : Pt) :=
 let q := plus (D.ray.mark j) p
 let l := chart atlas q
 Guard p (seed q) (prior l (D.ray.time j)) (prior l (D.ray.time j+D.old)) l.length
  (tally D.ray.path p D.len)

structure Rejoin (D : Detour) (j : Nat) : Prop where
 route : Route D.ray j D.len
 oldPath : ∀ i ≤ D.old,
   plus (D.ray.mark j) (D.src i).p = (run seed (D.ray.time j+i)).p ∧
   (D.src i).d = (run seed (D.ray.time j+i)).d
 meet : (D.src D.old).p = (D.ray.path D.len).p ∧ (D.src D.old).d = (D.ray.path D.len).d
 guard : ∀ p ∈ D.touched, D.safe j p

variable {D : Detour}

theorem Rejoin.matches (h : Rejoin D k) (p : Pt) :
   let q := plus (D.ray.mark k) p
   let u := D.ray.time k + D.old
   let v := D.ray.time k + D.len
   (Future seed u q → shade seed u q = shade (D.ray.extra k) v q) ∧
   (¬Future seed u q → 0 < (run (D.ray.extra k) v).hits q) := by
 dsimp only
 have m (v w : Pt) : plus v w = v ↔ w = (0,0) := by cases v; cases w; simp [plus]; omega
 by_cases hp : p ∈ D.touched
 · simp only [later_iff,shade,(h.route.follows D.len (Nat.le_refl _)).count,
     (correctness.fits _).hits,Ray.extra,m]
   exact h.guard p hp
 · have nzero : p ≠ (0,0) := by intro e; apply hp; simp [Detour.touched,e]
   have f := untouched seed (D.ray.time k) D.old (plus (D.ray.mark k) p) (by
     intro i hi e
     rw [← (h.oldPath i (by omega)).1,left_cancel] at e
     apply hp
     exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
       ⟨i,List.mem_range.mpr hi,e⟩)))
   have g := untouched (D.ray.extra k) (D.ray.time k) D.len (plus (D.ray.mark k) p) (by
     intro i hi e
     rw [(h.route.follows i (by omega)).pos,Ray.atSite,left_cancel] at e
     apply hp
     exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
       ⟨i,List.mem_range.mpr hi,e⟩)))
   rw [(h.route.agree _ (Nat.le_refl _)).1,← f] at g
   constructor
   · intro _
     unfold shade
     rw [g]
     simp [Ray.extra,m,nzero]
   · intro hn
     rw [g]
     rw [later_iff] at hn
     have a := (global_sound region_check (plus (D.ray.mark k) p)).size.1
     omega

theorem Rejoin.joined (h : Rejoin D k) :
    Joined (D.ray.extra k) (D.ray.time k + D.old) (D.ray.time k + D.len) := by
 have f := h.route.follows D.len (Nat.le_refl _)
 have o := h.oldPath D.old (Nat.le_refl _)
 have shift (q : Pt) : ∃ p, plus (D.ray.mark k) p = q := by
   exact ⟨(q.1-(D.ray.mark k).1,q.2-(D.ray.mark k).2),by cases q; simp only [plus,Prod.mk.injEq]; omega⟩
 constructor
 · rw [← o.1,f.pos,Ray.atSite,h.meet.1]
 · rw [← o.2,f.dir,h.meet.2]
 · intro q
   obtain ⟨p,rfl⟩ := shift q
   exact (h.matches p).1
 · intro q
   obtain ⟨p,rfl⟩ := shift q
   exact (h.matches p).2
end Ant

/-  16. DetourCheck  -/
namespace Ant

def oldTest (D : Detour) (i : Nat) (x : L) :=
 let a := (D.ray.siteX x).shift (D.src i).p.1
 let b := (D.ray.siteY x).shift (D.src i).p.2
 let T := (D.ray.poly x).shift i
 stable a b && (forms atlas a b).any fun e => decide (e.t = T ∧ e.d = (D.src i).d)

def guardTest (D : Detour) (p : Pt) (added : Nat) (x : L) :=
 let a := (D.ray.siteX x).shift p.1
 let b := (D.ray.siteY x).shift p.2
 let T := D.ray.poly x
 let U := T.shift D.old
 let l := forms atlas a b
 stable a b && fixedSite a b && timed T l && timed U l &&
   decide (Guard p (seed (a.c,b.c)) (l.countP (earlier T)) (l.countP (earlier U)) l.length added)

variable (D : Detour) (n : L) (r : Args) (k : Nat)

theorem detour_site (h : n.atP r = k) (p : Pt) :
    (((D.ray.siteX n).shift p.1).atP r,((D.ray.siteY n).shift p.2).atP r) =
    plus (D.ray.mark k) p := by
 simp only [L.shift_ev,← D.ray.site_ok n r k h,plus]

theorem old_ok (h : n.atP r = k) (i : Nat) (c : oldTest D i n) :
    plus (D.ray.mark k) (D.src i).p = (run seed (D.ray.time k+i)).p ∧
    (D.src i).d = (run seed (D.ray.time k+i)).d := by
 simp only [oldTest,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at c
 obtain ⟨hs,e,he,ht,hd⟩ := c
 have g := forms_ok atlas hs r
 rw [detour_site D n r k h] at g
 have hm := List.mem_map_of_mem (f := project r) he
 rw [← g] at hm
 have t : (project r e).t = ((D.ray.time k+i : Nat):Int) := by
   simp [project,ht,Q.shift_ev,D.ray.poly_ok n r k h]
 have u := (correctness.fits _).unique _ _ hm t
 exact ⟨u.1,hd.symm.trans u.2⟩

theorem guard_ok (h : n.atP r = k) (p : Pt)
    (c : guardTest D p (tally D.ray.path p D.len) n) : D.safe k p := by
 simp only [guardTest,Bool.and_eq_true,decide_eq_true_eq] at c
 obtain ⟨⟨⟨⟨hs,hf⟩,ht⟩,hu⟩,hg⟩ := c
 have g := forms_ok atlas hs r
 have y := (fixed_ok r hf).1
 rw [detour_site D n r k h] at g y
 have t : ((D.ray.poly n).shift D.old).atP r = ((D.ray.time k+D.old : Nat):Int) := by
    simp [Q.shift_ev,D.ray.poly_ok n r k h]
 unfold Detour.safe
 dsimp only
 rw [Int.natCast_add] at t
 rw [y,g,← t,← D.ray.poly_ok n r k h,time_rank r ht,time_rank r hu,List.length_map]
 exact hg

def detourTestAt (width : Nat) (f : Nat → L) (a : Detour) :=
 let s := a.ray
 decide ((s.path 0).p = (0,0) ∧ (s.path 0).d = s.face ∧
    (a.src a.old).p = (s.path a.len).p ∧ (a.src a.old).d = (s.path a.len).d) &&
 ((List.range width).all fun j => begins s (f j)) &&
 ((List.range a.len).all fun i =>
   let p := s.path i
   let t := tally s.path p.p i
   decide ((s.path (i+1)).p = go p.p p.out ∧ (s.path (i+1)).d = p.out) &&
   (List.range width).all fun j => splash s i p t (f j)) &&
 ((List.range (a.old+1)).all fun i =>
   (List.range width).all fun j => oldTest a i (f j)) &&
 (a.touched.all fun p =>
   let cnt := tally s.path p a.len
   (List.range width).all fun j => guardTest a p cnt (f j))

def detourTest := detourTestAt 13 line

theorem detour_at {width : Nat} {f : Nat → L} (c : detourTestAt width f D) (j : Nat)
    (cover : ∃ (i : Nat) (r : Args), i < width ∧ (f i).atP r = j) : Rejoin D j := by
 simp only [detourTestAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at c
 obtain ⟨⟨⟨⟨⟨a,b,z⟩,w⟩,s⟩,o⟩,g⟩ := c
 obtain ⟨i,u,hi,h⟩ := cover
 refine ⟨⟨begins_ok D.ray _ u j h (w i hi),⟨a,b⟩,?_,?_⟩,?_,z,?_⟩
 · exact fun l hl => (s l hl).1
 · exact fun l hl => (splash_ok D.ray _ u j h l ((s l hl).2 i hi)).1
 · exact fun l hl => old_ok D _ u j h l (o l (by omega) i hi)
 · exact fun p hp => guard_ok D _ u j h p (g p hp i hi)
theorem detour_sound (c : detourTest D) (j : Nat) : Rejoin D j :=
 detour_at D (width := 13) (f := line) c j (lines j)
end Ant

/-  17. Alternatives  -/
namespace Ant

def alt0 : Detour := ⟨⟨(11,5),(2,2),.n, 1688, 2210, parsePath "0,0,0,1;-1,0,3,0;-1,1,0,1;-2,1,3,0;-2,2,0,0;-1,2,1,0;-1,1,2,0;-2,1,3,1;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1;-2,0,0,1;-3,0,3,0;-3,1,0,1;-4,1,3,0;-4,2,0,0;-3,2,1,1;-3,3,0,1;-4,3,3,0;-4,4,0,0;-3,4,1,0;-3,3,2,0;-4,3,3,1;-4,2,2,1;-3,2,1,0;-3,1,2,0;-4,1,3,1;-4,0,2,0;-5,0,3,1;-5,-1,2,1;-4,-1,1,0;-4,-2,2,1;-3,-2,1,0;-3,-3,2,0;-4,-3,3,0;-4,-2,0,0;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,1;-1,-1,0,1;-2,-1,3,1;-2,-2,2,0;-3,-2,3,0;-3,-1,0,1;-4,-1,3,1;-4,-2,2,1;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,0;-1,-3,2,0;-2,-3,3,0;-2,-2,0,0;-1,-2,1,1;-1,-1,0,0;0,-1,1,0;0,-2,2,0;-1,-2,3,0;-1,-1,0,1;-2,-1,3,1;-2,-2,2,1;-1,-2,1,1;-1,-1,0,0;0,-1,1,1;0,0,0,0;1,0,1,0;1,-1,2,0;0,-1,3,0;0,0,0,1;-1,0,3,1;-1,-1,2,1;0,-1,1,1;0,0,0,0;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,0;0,2,0,1;-1,2,3,1;-1,1,2,1;0,1,1,1;0,2,0,0;1,2,1,0;1,1,2,0;0,1,3,0;0,2,0,1;-1,2,3,0;-1,3,0,0;0,3,1,1;0,4,0,0;1,4,1,0;1,3,2,0;0,3,3,0;0,4,0,1;-1,4,3,1;-1,3,2,1;0,3,1,1;0,4,0,0;1,4,1,1;1,5,0,0;2,5,1,0;2,4,2,0;1,4,3,0;1,5,0,1;0,5,3,0;0,6,0,0;1,6,1,0;1,5,2,0;0,5,3,1;0,4,2,1;1,4,1,1;1,5,0,1;0,5,3,0;0,6,0,1;-1,6,3,0;-1,7,0,0;0,7,1,0;0,6,2,0;-1,6,3,1;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,1;-1,2,1,1;-1,3,0,1;-2,3,3,0;-2,4,0,0;-1,4,1,1;-1,5,0,1;-2,5,3,0;-2,6,0,0;-1,6,1,0;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,0;-3,2,3,1;-3,1,2,1;-2,1,1,0;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,0;-2,-2,2,0;-3,-2,3,0;-3,-1,0,0;-2,-1,1,1"⟩,143,159,parsePath "0,0,0,0;1,0,1,0;1,-1,2,0;0,-1,3,0;0,0,0,1;-1,0,3,0;-1,1,0,1;-2,1,3,0;-2,2,0,0;-1,2,1,0;-1,1,2,0;-2,1,3,1;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1;-2,0,0,1;-3,0,3,0;-3,1,0,1;-4,1,3,0;-4,2,0,0;-3,2,1,1;-3,3,0,1;-4,3,3,0;-4,4,0,0;-3,4,1,0;-3,3,2,0;-4,3,3,1;-4,2,2,1;-3,2,1,0;-3,1,2,0;-4,1,3,1;-4,0,2,0;-5,0,3,1;-5,-1,2,1;-4,-1,1,0;-4,-2,2,1;-3,-2,1,0;-3,-3,2,0;-4,-3,3,0;-4,-2,0,0;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,1;-1,-1,0,1;-2,-1,3,1;-2,-2,2,0;-3,-2,3,0;-3,-1,0,1;-4,-1,3,1;-4,-2,2,1;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,0;-1,-3,2,0;-2,-3,3,0;-2,-2,0,0;-1,-2,1,1;-1,-1,0,0;0,-1,1,1;0,0,0,0;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,0;0,2,0,1;-1,2,3,1;-1,1,2,1;0,1,1,1;0,2,0,0;1,2,1,0;1,1,2,0;0,1,3,0;0,2,0,1;-1,2,3,0;-1,3,0,0;0,3,1,1;0,4,0,0;1,4,1,0;1,3,2,0;0,3,3,0;0,4,0,1;-1,4,3,1;-1,3,2,1;0,3,1,1;0,4,0,0;1,4,1,1;1,5,0,0;2,5,1,0;2,4,2,0;1,4,3,0;1,5,0,1;0,5,3,0;0,6,0,0;1,6,1,0;1,5,2,0;0,5,3,1;0,4,2,1;1,4,1,1;1,5,0,1;0,5,3,0;0,6,0,1;-1,6,3,0;-1,7,0,0;0,7,1,0;0,6,2,0;-1,6,3,1;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,1;-1,2,1,1;-1,3,0,1;-2,3,3,0;-2,4,0,0;-1,4,1,1;-1,5,0,1;-2,5,3,0;-2,6,0,0;-1,6,1,0;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,0;-3,2,3,1;-3,1,2,1;-2,1,1,0;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1"⟩
def alt1 : Detour := ⟨⟨(-6,9),(-2,2),.w, 1752, 2455, parsePath "0,0,3,1;0,-1,2,0;-1,-1,3,1;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,1;-3,-3,3,1;-3,-4,2,0;-4,-4,3,0;-4,-3,0,0;-3,-3,1,0;-3,-4,2,1;-2,-4,1,1;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,1;1,-4,0,0;2,-4,1,1;2,-3,0,0;3,-3,1,0;3,-4,2,0;2,-4,3,0;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,1;1,-1,3,1;1,-2,2,1;2,-2,1,0;2,-3,2,0;1,-3,3,1;1,-4,2,1;2,-4,1,1;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,0;3,-1,1,0;3,-2,2,0;2,-2,3,0;2,-1,0,1;1,-1,3,0;1,0,0,0;2,0,1,0;2,-1,2,0;1,-1,3,1;1,-2,2,1;2,-2,1,1;2,-1,0,1;1,-1,3,0;1,0,0,1;0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,1;0,-1,2,1;1,-1,1,1;1,0,0,1;0,0,3,0;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,1;-1,-1,1,1;-1,0,0,1;-2,0,3,0;-2,1,0,0;-1,1,1,0;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,1;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,0;-4,0,3,1;-4,-1,2,1;-3,-1,1,1;-3,0,0,1;-4,0,3,0;-4,1,0,1;-5,1,3,0;-5,2,0,0;-4,2,1,0;-4,1,2,0;-5,1,3,1;-5,0,2,0;-6,0,3,0;-6,1,0,0;-5,1,1,0;-5,0,2,1;-4,0,1,1;-4,1,0,1;-5,1,3,1;-5,0,2,0;-6,0,3,1;-6,-1,2,0;-7,-1,3,0;-7,0,0,0;-6,0,1,0;-6,-1,2,1;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,1;-2,-1,0,1;-3,-1,3,1;-3,-2,2,0;-4,-2,3,0;-4,-1,0,1;-5,-1,3,1;-5,-2,2,0;-6,-2,3,0;-6,-1,0,0;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,0;-2,-3,2,1;-1,-3,1,1;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,0;2,-2,1,0;2,-3,2,0;1,-3,3,0;1,-2,0,1"⟩,143,159,parsePath "0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,1;0,-1,2,0;-1,-1,3,1;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,1;-3,-3,3,1;-3,-4,2,0;-4,-4,3,0;-4,-3,0,0;-3,-3,1,0;-3,-4,2,1;-2,-4,1,1;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,1;1,-4,0,0;2,-4,1,1;2,-3,0,0;3,-3,1,0;3,-4,2,0;2,-4,3,0;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,1;1,-1,3,1;1,-2,2,1;2,-2,1,0;2,-3,2,0;1,-3,3,1;1,-4,2,1;2,-4,1,1;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,0;3,-1,1,0;3,-2,2,0;2,-2,3,0;2,-1,0,1;1,-1,3,0;1,0,0,1;0,0,3,0;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,1;-1,-1,1,1;-1,0,0,1;-2,0,3,0;-2,1,0,0;-1,1,1,0;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,1;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,0;-4,0,3,1;-4,-1,2,1;-3,-1,1,1;-3,0,0,1;-4,0,3,0;-4,1,0,1;-5,1,3,0;-5,2,0,0;-4,2,1,0;-4,1,2,0;-5,1,3,1;-5,0,2,0;-6,0,3,0;-6,1,0,0;-5,1,1,0;-5,0,2,1;-4,0,1,1;-4,1,0,1;-5,1,3,1;-5,0,2,0;-6,0,3,1;-6,-1,2,0;-7,-1,3,0;-7,0,0,0;-6,0,1,0;-6,-1,2,1;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,1;-2,-1,0,1;-3,-1,3,1;-3,-2,2,0;-4,-2,3,0;-4,-1,0,1;-5,-1,3,1;-5,-2,2,0;-6,-2,3,0;-6,-1,0,0;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,0;-2,-3,2,1;-1,-3,1,1;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1"⟩
def alt2 : Detour := ⟨⟨(-12,-12),(-2,-2),.s, 2072, 3636, parsePath "0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,0;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1;2,0,2,1;3,0,1,0;3,-1,2,1;4,-1,1,0;4,-2,2,0;3,-2,3,1;3,-3,2,1;4,-3,1,0;4,-4,2,0;3,-4,3,0;3,-3,0,0;4,-3,1,1;4,-2,0,1;3,-2,3,0;3,-1,0,0;4,-1,1,1;4,0,0,0;5,0,1,1;5,1,0,1;4,1,3,0;4,2,0,1;3,2,3,0;3,3,0,0;4,3,1,0;4,2,2,0;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,1;4,1,1,1;4,2,0,1;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,0;0,2,0,0;1,2,1,0;1,1,2,1;2,1,1,1;2,2,0,1;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,1;1,1,0,1;0,1,3,1;0,0,2,0;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,1;1,-1,0,1;0,-1,3,1;0,-2,2,0;-1,-2,3,0;-1,-1,0,0;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,1;0,-4,2,0;-1,-4,3,0;-1,-3,0,0;0,-3,1,0;0,-4,2,1;1,-4,1,1;1,-3,0,1;0,-3,3,1;0,-4,2,0;-1,-4,3,1;-1,-5,2,0;-2,-5,3,0;-2,-4,0,0;-1,-4,1,0;-1,-5,2,1;0,-5,1,0;0,-6,2,0;-1,-6,3,0;-1,-5,0,0;0,-5,1,1;0,-4,0,1;-1,-4,3,1;-1,-5,2,1;0,-5,1,0;0,-6,2,1;1,-6,1,0;1,-7,2,0;0,-7,3,0;0,-6,0,0;1,-6,1,1;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,1;1,-2,3,1;1,-3,2,1;2,-3,1,0;2,-4,2,0;1,-4,3,1;1,-5,2,1;2,-5,1,0;2,-6,2,0;1,-6,3,0;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,0;3,-2,1,1;3,-1,0,1;2,-1,3,0;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,0;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,1"⟩,143,159,parsePath "0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,0;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1;2,0,2,1;3,0,1,0;3,-1,2,1;4,-1,1,0;4,-2,2,0;3,-2,3,1;3,-3,2,1;4,-3,1,0;4,-4,2,0;3,-4,3,0;3,-3,0,0;4,-3,1,1;4,-2,0,1;3,-2,3,0;3,-1,0,0;4,-1,1,1;4,0,0,0;5,0,1,1;5,1,0,1;4,1,3,0;4,2,0,1;3,2,3,0;3,3,0,0;4,3,1,0;4,2,2,0;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,1;4,1,1,1;4,2,0,1;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,1;1,-1,0,1;0,-1,3,1;0,-2,2,0;-1,-2,3,0;-1,-1,0,0;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,1;0,-4,2,0;-1,-4,3,0;-1,-3,0,0;0,-3,1,0;0,-4,2,1;1,-4,1,1;1,-3,0,1;0,-3,3,1;0,-4,2,0;-1,-4,3,1;-1,-5,2,0;-2,-5,3,0;-2,-4,0,0;-1,-4,1,0;-1,-5,2,1;0,-5,1,0;0,-6,2,0;-1,-6,3,0;-1,-5,0,0;0,-5,1,1;0,-4,0,1;-1,-4,3,1;-1,-5,2,1;0,-5,1,0;0,-6,2,1;1,-6,1,0;1,-7,2,0;0,-7,3,0;0,-6,0,0;1,-6,1,1;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,1;1,-2,3,1;1,-3,2,1;2,-3,1,0;2,-4,2,0;1,-4,3,1;1,-5,2,1;2,-5,1,0;2,-6,2,0;1,-6,3,0;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,0;3,-2,1,1;3,-1,0,1;2,-1,3,0;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1"⟩
def alt3 : Detour := ⟨⟨(9,-14),(2,-2),.e, 1880, 2921, parsePath "0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1;0,2,1,1;0,3,0,0;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,1;3,3,1,1;3,4,0,0;4,4,1,0;4,3,2,0;3,3,3,0;3,4,0,1;2,4,3,1;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,0;0,5,0,1;-1,5,3,1;-1,4,2,0;-2,4,3,1;-2,3,2,0;-3,3,3,0;-3,4,0,0;-2,4,1,0;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,1;-1,4,0,1;-2,4,3,1;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,0;-2,0,3,0;-2,1,0,0;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,1;-1,1,1,0;-1,0,2,1;0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,1;-1,1,3,1;-1,0,2,1;0,0,1,0;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,1;1,1,3,1;1,0,2,1;2,0,1,0;2,-1,2,0;1,-1,3,0;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,1;4,0,1,0;4,-1,2,0;3,-1,3,0;3,0,0,0;4,0,1,1;4,1,0,1;3,1,3,1;3,0,2,1;4,0,1,0;4,-1,2,1;5,-1,1,0;5,-2,2,0;4,-2,3,0;4,-1,0,0;5,-1,1,1;5,0,0,0;6,0,1,0;6,-1,2,0;5,-1,3,0;5,0,0,1;4,0,3,1;4,-1,2,1;5,-1,1,1;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,0;7,0,2,0;6,0,3,0;6,1,0,1;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,1;2,1,2,1;3,1,1,1;3,2,0,0;4,2,1,0;4,1,2,1;5,1,1,1;5,2,0,0;6,2,1,0;6,1,2,0;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,0;2,3,0,1;1,3,3,1;1,2,2,0;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,0;-2,2,3,0;-2,3,0,0;-1,3,1,0;-1,2,2,1"⟩,143,159,parsePath "0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1;0,2,1,1;0,3,0,0;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,1;3,3,1,1;3,4,0,0;4,4,1,0;4,3,2,0;3,3,3,0;3,4,0,1;2,4,3,1;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,0;0,5,0,1;-1,5,3,1;-1,4,2,0;-2,4,3,1;-2,3,2,0;-3,3,3,0;-3,4,0,0;-2,4,1,0;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,1;-1,4,0,1;-2,4,3,1;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,1;0,0,1,0;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,1;1,1,3,1;1,0,2,1;2,0,1,0;2,-1,2,0;1,-1,3,0;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,1;4,0,1,0;4,-1,2,0;3,-1,3,0;3,0,0,0;4,0,1,1;4,1,0,1;3,1,3,1;3,0,2,1;4,0,1,0;4,-1,2,1;5,-1,1,0;5,-2,2,0;4,-2,3,0;4,-1,0,0;5,-1,1,1;5,0,0,0;6,0,1,0;6,-1,2,0;5,-1,3,0;5,0,0,1;4,0,3,1;4,-1,2,1;5,-1,1,1;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,0;7,0,2,0;6,0,3,0;6,1,0,1;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,1;2,1,2,1;3,1,1,1;3,2,0,0;4,2,1,0;4,1,2,1;5,1,1,1;5,2,0,0;6,2,1,0;6,1,2,0;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,0;2,3,0,1;1,3,3,1;1,2,2,0;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1"⟩
def alt4 : Detour := ⟨⟨(-12,-2),(-2,0),.s, 2040, 3528, parsePath "0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,0;4,1,1,0;4,0,2,0;3,0,3,0;3,1,0,1;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,0;0,2,0,0;1,2,1,0;1,1,2,1;2,1,1,1;2,2,0,1;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,1;1,1,0,1;0,1,3,1"⟩,31,43,parsePath "0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,0;4,1,1,0;4,0,2,0;3,0,3,0;3,1,0,1;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,1"⟩
def alt5 : Detour := ⟨⟨(-11,-2),(-2,0),.e, 2040, 3533, parsePath "0,0,1,1;0,1,0,1;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,1;-1,0,0,1;-2,0,3,1;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,1;0,-1,0,1"⟩,49,21,parsePath "0,0,1,0;0,-1,2,1;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,0;2,0,3,0;2,1,0,1;1,1,3,0;1,2,0,1;0,2,3,1;0,1,2,1;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,0;1,3,1,0;1,2,2,0;0,2,3,1;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,1;-1,0,0,1;-2,0,3,1;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,1;0,-1,0,0;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,1"⟩
def alt6 : Detour := ⟨⟨(-1,-14),(0,-2),.e, 1848, 2813, parsePath "0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,0;-1,4,0,0;0,4,1,0;0,3,2,0;-1,3,3,1;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,0;-2,0,3,0;-2,1,0,0;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,1;-1,1,1,0;-1,0,2,1;0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,1;-1,1,3,1;-1,0,2,1"⟩,31,43,parsePath "0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,0;-1,4,0,0;0,4,1,0;0,3,2,0;-1,3,3,1;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,1"⟩
def alt7 : Detour := ⟨⟨(-1,-13),(0,-2),.n, 1848, 2818, parsePath "0,0,0,1;-1,0,3,1;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,0;0,-2,0,0;1,-2,1,1;1,-1,0,0;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,1;0,-1,3,1;0,-2,2,1;1,-2,1,1;1,-1,0,0;2,-1,1,1;2,0,0,1;1,0,3,1"⟩,49,21,parsePath "0,0,0,0;1,0,1,1;1,1,0,1;0,1,3,0;0,2,0,1;-1,2,3,0;-1,3,0,0;0,3,1,0;0,2,2,0;-1,2,3,1;-1,1,2,0;-2,1,3,1;-2,0,2,1;-1,0,1,1;-1,1,0,1;-2,1,3,0;-2,2,0,0;-1,2,1,0;-1,1,2,0;-2,1,3,1;-2,0,2,0;-3,0,3,0;-3,1,0,0;-2,1,1,0;-2,0,2,1;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,0;0,-2,0,0;1,-2,1,1;1,-1,0,0;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,1;0,-1,3,1;0,-2,2,1;1,-2,1,1;1,-1,0,0;2,-1,1,1;2,0,0,1;1,0,3,0;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,1"⟩
def alternatives := [alt0,alt1,alt2,alt3,alt4,alt5,alt6,alt7]
end Ant

/-  18. Preserved  -/
namespace Ant

theorem all_eight : alternatives.all detourTest = true := by native_decide

theorem detours (D : Detour) (h : D ∈ alternatives) (k : Nat) :
    seed (D.ray.mark k) = false ∧
    Joined (addMark (D.ray.mark k)) (D.ray.time k+D.old) (D.ray.time k+D.len) ∧
    ∀ p : Pt, ∃ t, (run (addMark (D.ray.mark k)) t).p = p := by
 have g := detour_sound D (List.all_eq_true.mp all_eight D h) k
 exact ⟨g.route.first.1,g.joined,g.joined.covers⟩
#print axioms detours
end Ant

/-  19. Finite  -/
namespace Ant
open Dir

/-! A second representation with an arbitrary initial pose and a finite list of
black cells. Coordinates can be reset to the origin facing north. -/

def board (l : List Pt) : Board := fun p => decide (p ∈ l)
def toggle (l : List Pt) (p : Pt) := if p ∈ l then l.erase p else p :: l

theorem toggle_ok {l : List Pt} (h : l.Nodup) (p : Pt) : (toggle l p).Nodup := by
 unfold toggle
 split
 · exact h.erase p
 · simp [*,h]

theorem toggle_color {l : List Pt} (h : l.Nodup) (p q : Pt) :
    board (toggle l p) q = if p = q then !(board l q) else board l q := by
 by_cases eq : p = q
 · subst q
   by_cases hm : p ∈ l <;> simp [board,toggle,hm,h.mem_erase_iff]
 · by_cases hm : p ∈ l <;> simp [board,toggle,hm,h.mem_erase_iff,eq,Ne.symm eq]

structure Cam where
 p : Pt
 d : Dir
 l : List Pt
 deriving Inhabited

def Cam.bit (c : Cam) := board c.l c.p
def Cam.tick (c : Cam) : Cam :=
 let d := turn c.d c.bit
 ⟨go c.p d,d,toggle c.l c.p⟩
def Cam.walk (c : Cam) : Nat → Cam
 | 0 => c
 | t+1 => (c.walk t).tick

theorem Cam.add (c : Cam) (t i : Nat) : c.walk (t+i) = (c.walk t).walk i := by
 induction i with
 | zero => rfl
 | succ i ih => rw [Nat.add_succ,walk,ih,walk]

theorem Cam.nd {c : Cam} (h : c.l.Nodup) (i : Nat) : (c.walk i).l.Nodup := by
 induction i with
 | zero => exact h
 | succ i ih => exact toggle_ok ih _

theorem Cam.col {c : Cam} (h : c.l.Nodup) (q : Pt) :
  board c.tick.l q = if c.p = q then !(board c.l q) else board c.l q :=
 toggle_color h _ _

theorem Cam.delta (c : Cam) :
    c.tick.l.length + (if c.bit then 2 else 0) = c.l.length + 1 := by
 simp only [tick,bit,board,toggle]
 split
 · rename_i hm
   have hp := List.length_pos_of_mem hm
   rw [List.length_erase_of_mem hm,if_pos (decide_eq_true hm)]
   omega
 · rename_i hm
   simp [hm]

def rot : Dir → Pt → Pt
 | n,p => p
 | e,p => (p.2,-p.1)
 | s,p => (-p.1,-p.2)
 | w,p => (-p.2,p.1)

def opp : Dir → Dir | n => s | e => w | s => n | w => e
def inv : Dir → Dir | n => n | e => w | s => s | w => e
def aim : Dir → Dir → Dir
 | n,d => d
 | e,d => turn d false
 | s,d => opp d
 | w,d => turn d true

def Cam.world (c : Cam) (p : Pt) := plus c.p (rot c.d p)
def Cam.localPt (c : Cam) (p : Pt) := rot (inv c.d) (p.1-c.p.1,p.2-c.p.2)

@[simp] theorem Cam.round (c : Cam) (p : Pt) : c.world (c.localPt p) = p := by
 cases p
 unfold world localPt
 cases c.d <;> simp [rot,inv,plus] <;> omega
@[simp] theorem Cam.round' (c : Cam) (p : Pt) : c.localPt (c.world p) = p := by
 cases p
 unfold world localPt
 cases c.d <;> simp [rot,inv,plus] <;> omega

theorem Cam.inject (c : Cam) (p q : Pt) : c.world p = c.world q ↔ p = q := by
 exact ⟨fun h => by simpa using congrArg c.localPt h,fun h => congrArg _ h⟩

theorem Cam.map_nd (c : Cam) {l : List Pt} (h : l.Nodup) : (l.map c.localPt).Nodup := by
 induction l with
 | nil => exact List.nodup_nil
 | cons a l ih =>
   have g := List.nodup_cons.mp h
   refine List.nodup_cons.mpr ⟨?_,ih g.2⟩
   intro hm
   obtain ⟨q,hq,e⟩ := List.mem_map.mp hm
   have eq : q = a := by simpa using congrArg c.world e
   exact g.1 (eq ▸ hq)

theorem Cam.mem (c : Cam) (p : Pt) (l : List Pt) :
    p ∈ l.map c.localPt ↔ c.world p ∈ l := by
 rw [List.mem_map]
 constructor
 · rintro ⟨q,hq,rfl⟩; simpa
 · intro h; exact ⟨_,h,c.round' p⟩

theorem rot_go (c : Cam) (p : Pt) (d : Dir) :
    c.world (go p d) = go (c.world p) (aim c.d d) := by
 unfold Cam.world
 cases c.d <;> cases d <;> simp [aim,turn,opp,go,rot,dx,dy,plus] <;> omega

theorem aim_turn (a d : Dir) (b : Bool) :
    aim a (turn d b) = turn (aim a d) b := by cases a <;> cases d <;> cases b <;> rfl

def Cam.normal (c : Cam) := board (c.l.map c.localPt)

theorem Cam.model (c : Cam) (h : c.l.Nodup) (i : Nat) :
    c.world (run c.normal i).p = (c.walk i).p ∧
    aim c.d (run c.normal i).d = (c.walk i).d ∧
    ∀ q, shade c.normal i q = board (c.walk i).l (c.world q) := by
 induction i with
 | zero =>
   constructor
   · change plus c.p (rot c.d (0,0)) = c.p
     cases c.d <;> simp [plus,rot]
   constructor
   · change aim c.d n = c.d
     cases c.d <;> rfl
   · intro q
     simp [shade,run,ink,normal,board,c.mem,walk]
 | succ i ih =>
   have g : (run c.normal i).read c.normal = (c.walk i).bit := by
     change shade c.normal i (run c.normal i).p = _
     rw [ih.2.2,ih.1]; rfl
   refine ⟨?_,?_,?_⟩
   · simp only [run,step,walk,tick,rot_go,aim_turn,ih.1,ih.2.1,g]
   · simp only [run,step,walk,tick,aim_turn,ih.2.1,g]
   · intro q
     rw [shade_next,walk,Cam.col (Cam.nd h i),ih.2.2,← ih.1]
     simp only [inject]
end Ant

/-  20. Missed  -/
namespace Ant

def original : Cam := ⟨(0,0),.n,marks⟩
theorem original_nd : original.l.Nodup := fifteen.2
theorem original_world (p : Pt) : original.world p = p := by
 simp [original,Cam.world,rot,plus]
theorem original_normal : original.normal = seed := by
 funext p
 simp only [Cam.normal,board,Cam.mem,original_world,seed]
 rfl
theorem original_pos (i : Nat) : (original.walk i).p = (run seed i).p := by
 have h := (original.model original_nd i).1
 rwa [original_world,original_normal,eq_comm] at h

theorem resume (t i : Nat) :
   (original.walk t).world (run (original.walk t).normal i).p = (run seed (t+i)).p := by
 rw [((original.walk t).model (Cam.nd original_nd t) i).1,← Cam.add,original_pos]

theorem skip_one (t : Nat) (q : Pt) :
   Future seed t q ↔ (run seed t).p = q ∨ Future seed (t+1) q := by
 constructor
 · rintro ⟨i,hi⟩
   cases i with
   | zero => exact .inl hi
   | succ i => exact .inr ⟨i,by rwa [show t+1+i = t+i.succ by omega]⟩
 · rintro (h|⟨i,hi⟩)
   · exact ⟨0,h⟩
   · exact ⟨i+1,by rwa [show t+(i+1) = t+1+i by omega]⟩

/-- Find the first last visit at or after time t. -/
theorem next_loss (t : Nat) : ∃ u,
    (∀ q, Future seed t q ↔ Future seed u q) ∧ ¬Future seed (u+1) (run seed u).p := by
 let p := (run seed t).p
 obtain ⟨T,hT⟩ := correctness.eventually p
 have stop : ¬ Future seed (t+T) p := by
   rw [later_iff,hT _ (by omega)]; omega
 have start : Future seed t p := ⟨0,rfl⟩
 suffices ∀ i, Future seed i p → ¬Future seed (i+T) p → ∃ u,
     (∀ q, Future seed i q ↔ Future seed u q) ∧ ¬Future seed (u+1) (run seed u).p from
   this t start stop
 clear hT stop
 induction T with
 | zero => exact fun i h g => False.elim (g h)
 | succ b ih =>
   intro i hi hstop
   by_cases last : Future seed (i+1) (run seed i).p
   · have same (q : Pt) : Future seed i q ↔ Future seed (i+1) q := by
       rw [skip_one]
       exact ⟨fun h => h.elim (fun e => e ▸ last) id,Or.inr⟩
     rw [show i+b.succ = i+1+b by omega] at hstop
     obtain ⟨u,h,g⟩ := ih (i+1) ((same p).mp hi) hstop
     exact ⟨u,fun q => (same q).trans (h q),g⟩
   · exact ⟨i,fun _ => Iff.rfl,last⟩

theorem missed_tail (k : Nat) : ∃ (t : Nat) (l : List Pt), l.Nodup ∧ l.length = k ∧
     ∀ q, q ∈ l ↔ ¬ Future seed t q := by
 induction k with
 | zero =>
   refine ⟨0,[],List.nodup_nil,rfl,?_⟩
   intro q
   have hit : Future seed 0 q := by
     obtain ⟨i,e⟩ := every_square q
     exact ⟨i,by simpa⟩
   simp [hit]
 | succ k ih =>
   obtain ⟨t,l,h,len,mem⟩ := ih
   obtain ⟨u,eq,lost⟩ := next_loss t
   have m (q : Pt) : q ∈ l ↔ ¬Future seed u q := by rw [mem,eq]
   have no : (run seed u).p ∉ l := fun e => (m _).mp e ⟨0,rfl⟩
   refine ⟨u+1,(run seed u).p :: l,List.nodup_cons.mpr ⟨no,h⟩,by simp [len],?_⟩
   intro q
   by_cases e : (run seed u).p = q
   · subst q; simp [lost]
   · rw [List.mem_cons,m,skip_one]
     simp [e,Ne.symm e]

/-- Arbitrary finite numbers of omitted squares, in standard starting coordinates. -/
theorem exactly_missed (k : Nat) :
    ∃ (black holes : List Pt), black.Nodup ∧ holes.Nodup ∧ holes.length = k ∧
       ∀ p, p ∈ holes ↔ ¬∃ t, (run (board black) t).p = p := by
 obtain ⟨t,l,h,len,mem⟩ := missed_tail k
 let c := original.walk t
 refine ⟨c.l.map c.localPt,l.map c.localPt,c.map_nd (Cam.nd original_nd t),
         c.map_nd h,by simp [len],?_⟩
 intro p
 rw [c.mem,mem]
 apply not_congr
 constructor
 · rintro ⟨i,e⟩
   exact ⟨i,(c.inject _ _).mp ((resume t i).trans e)⟩
 · rintro ⟨i,e⟩
   exact ⟨i,(resume t i).symm.trans (congrArg c.world e)⟩

theorem restart_count (t i : Nat) (q : Pt) :
    (run seed (t+i)).hits ((original.walk t).world q) =
    (run seed t).hits ((original.walk t).world q) + (run (original.walk t).normal i).hits q := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [Nat.add_succ,run,run]
   simp only [step,ih,← resume t i,Cam.inject,Nat.add_assoc]

theorem twelve : ∃ black : List Pt, black.Nodup ∧
    ∀ p : Pt, (∃ i, (run (board black) i).p = p) ∧ ∀ t, (run (board black) t).hits p ≤ 12 := by
 let c := original.walk 1
 refine ⟨c.l.map c.localPt,c.map_nd (Cam.nd original_nd 1),?_⟩
 intro p
 let q := c.world p
 obtain ⟨k,lo,bound,T,hT⟩ := exact_visits q
 have h (i : Nat) : (run seed (1+i)).hits q =
      (if (0,0) = q then 1 else 0) + (run c.normal i).hits p := by
   rw [show (run seed (1+i)).hits q = _ from restart_count 1 i p]
   change (0 + (if (0,0) = q then 1 else 0)) + _ = _
   rw [Nat.zero_add]
 constructor
 · have hi := h T
   rw [hT _ (by omega)] at hi
   have pos : 0 < (run c.normal T).hits p := by
     by_cases e : q = (0,0)
     · rw [if_pos e] at bound
       rw [if_pos e.symm] at hi; omega
     · rw [if_neg (Ne.symm e)] at hi; omega
   obtain ⟨i,_,e⟩ := hits_before _ _ _ pos
   exact ⟨i,e⟩
 · intro t
   have he := h (t+T)
   rw [hT _ (by omega)] at he
   have le := hits_mono c.normal p (show t ≤ t+T by omega)
   change (run c.normal t).hits p ≤ 12
   by_cases e : q = (0,0)
   · rw [if_pos e] at bound
     rw [if_pos e.symm] at he; omega
   · rw [if_neg e] at bound; omega

#print axioms exactly_missed
#print axioms twelve
end Ant

/-  21. Reverse  -/
namespace Ant

/-- Coincidence up to a translation v on the indicated part of the board. -/
structure Align (a b : Cam) (v : Pt) (mask : Pt → Prop) : Prop where
 pos : b.p = plus a.p v
 dir : b.d = a.d
 color : ∀ p, mask p → board b.l (plus p v) = board a.l p

theorem Align.step {a b v mask} (h : Align a b v mask) (ha : a.l.Nodup)
    (hb : b.l.Nodup) (hm : mask a.p) :
    Align a.tick b.tick v mask ∧
    b.tick.l.length + a.l.length = a.tick.l.length + b.l.length := by
 have bit : b.bit = a.bit := by unfold Cam.bit; rw [h.pos,h.color _ hm]
 constructor
 · constructor
   · simp only [Cam.tick,h.pos,h.dir,bit,commute]
   · simp only [Cam.tick,h.dir,bit]
   · intro p hp
     rw [Cam.col hb,Cam.col ha,h.pos,h.color p hp]
     simp only [cancel]
 · have e := a.delta
   have f := b.delta
   rw [bit] at f; omega

theorem Align.advance {a b v mask} (h : Align a b v mask)
    (ha : a.l.Nodup) (hb : b.l.Nodup) (i : Nat)
    (hm : ∀ j < i, mask (a.walk j).p) :
    Align (a.walk i) (b.walk i) v mask ∧
    (b.walk i).l.length + a.l.length = (a.walk i).l.length + b.l.length := by
 induction i with
 | zero => exact ⟨h,Nat.add_comm _ _⟩
 | succ i ih =>
   obtain ⟨g,e⟩ := ih fun j hj => hm j (by omega)
   obtain ⟨f,k⟩ := g.step (Cam.nd ha i) (Cam.nd hb i) (hm i (by omega))
   rw [Cam.walk,Cam.walk]
   exact ⟨f,by omega⟩

def Sweeps (a : Cam) := ∀ p, ∃ t, (a.walk t).p = p

theorem Sweeps.of_align {a b : Cam} (h : Sweeps a) (ha : a.l.Nodup) (hb : b.l.Nodup)
    (g : Align a b (0,0) (fun _ => True)) : Sweeps b := by
 intro p
 obtain ⟨i,e⟩ := h p
 have f := (g.advance ha hb i (fun _ _ => trivial)).1.pos
 exact ⟨i,by simpa [plus,e] using f⟩

def Cam.dual (c : Cam) : Cam := ⟨back c.p c.d,opp c.d,c.l⟩

theorem Cam.reverse {c : Cam} (h : c.l.Nodup) :
    Align c.dual c.tick.dual.tick (0,0) (fun _ => True) := by
 have pos : c.tick.dual.p = c.p := by simp [dual,tick,back,go]
 have bit : c.tick.dual.bit = !c.bit := by
   unfold Cam.bit
   rw [pos]
   change board c.tick.l c.p = _
   rw [col h,if_pos rfl]
 have d : turn c.tick.dual.d c.tick.dual.bit = opp c.d := by
   rw [bit]
   change turn (opp (turn c.d c.bit)) (!c.bit) = _
   cases c.d <;> cases c.bit <;> rfl
 constructor
 · change go c.tick.dual.p (turn c.tick.dual.d c.tick.dual.bit) = plus (back c.p c.d) (0,0)
   rw [pos,d]
   cases c.d <;> simp [go,opp,dx,dy,back,plus,Int.sub_eq_add_neg]
 · exact d
 · intro p _
   rw [col (show c.tick.dual.l.Nodup from toggle_ok h c.p),pos]
   change (if c.p = plus p (0,0) then !(board c.tick.l (plus p (0,0)))
     else board c.tick.l (plus p (0,0))) = board c.l p
   rw [col h]
   simp [plus]; split <;> simp_all

def backward : Cam := ⟨(0,-1),.s,marks⟩
theorem backward_nd : backward.l.Nodup := fifteen.2

theorem sweeps_from_past (t : Nat) : Sweeps (backward.walk t).dual := by
 induction t with
 | zero =>
   change Sweeps original
   intro p
   obtain ⟨i,e⟩ := every_square p
   exact ⟨i,(original_pos i).trans e⟩
 | succ t ih =>
   have nd := Cam.nd backward_nd t
   have nd' := Cam.nd backward_nd (t+1)
   have g := ih.of_align nd (show (backward.walk t).tick.dual.tick.l.Nodup from
     toggle_ok nd' _) (Cam.reverse nd)
   intro p
   obtain ⟨i,e⟩ := g p
   refine ⟨1+i,?_⟩
   rw [Cam.add]; exact e
end Ant

/-  22. Growth  -/
namespace Ant

/-! A repeatable reverse segment. Only the half-plane x ≤ -16 in the
reference frame is needed. Each successor copy is two columns farther west. -/
def block : Cam := backward.walk 4576
def drift : Pt := (-2,-2)
def west (p : Pt) : Prop := p.1 ≤ -16
def unshift (q : Pt) : Pt := (q.1+2,q.2+2)
def westTest (a b : Cam) :=
 decide (b.p = plus a.p drift ∧ b.d = a.d) &&
 (a.l.all fun p => decide (p.1 ≤ -16 → plus p drift ∈ b.l)) &&
 (b.l.all fun q => decide (q.1 ≤ -18 → unshift q ∈ a.l))

theorem westTest_ok {a b : Cam} (h : westTest a b) : Align a b drift west := by
 simp only [westTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨p,d⟩,f⟩,g⟩ := h
 refine ⟨p,d,?_⟩
 intro x hx
 unfold west at hx
 apply decide_eq_decide.mpr
 constructor
 · intro m
   have r := g _ m (by simp [plus,drift]; omega)
   rw [show unshift (plus x drift) = x by cases x; simp only [plus,drift,unshift,Prod.mk.injEq]; omega] at r
   exact r
 · exact fun m => f _ m hx

def growthTest (a : Cam) : Bool :=
 let b := a.walk 104
 westTest a b && decide (b.l.length = a.l.length + 12) &&
 ((List.range 104).all fun i => decide ((a.walk i).p.1 ≤ -16))

theorem growth_check : growthTest block = true := by native_decide

theorem growth_aux (a : Cam) (nd : a.l.Nodup) (h : growthTest a) (k : Nat) : ∃ v, Align a (a.walk (104*k)) v west ∧
       (a.walk (104*k)).l.length = a.l.length + 12*k := by
 simp only [growthTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
 obtain ⟨⟨m,e⟩,keep⟩ := h
 have f := westTest_ok m
 induction k with
 | zero =>
   simp only [Nat.mul_zero,Nat.add_zero,Cam.walk]
   refine ⟨(0,0),⟨?_,rfl,?_⟩,trivial⟩
   · simp [plus]
   · intro p _; simp [plus]
 | succ k ih =>
   obtain ⟨v,g,count⟩ := ih
   obtain ⟨r,c⟩ := g.advance nd (Cam.nd nd _) 104 keep
   rw [Nat.mul_succ,Nat.mul_succ,Cam.add]
   refine ⟨plus drift v,⟨?_,r.dir.trans f.dir,?_⟩,by omega⟩
   · rw [r.pos,f.pos]; simp [plus,Int.add_assoc]
   · intro p hp
     have w : west (plus p drift) := by
        simp [west,plus,drift] at hp ⊢; omega
     have eq : plus p (plus drift v) = plus (plus p drift) v := by simp [plus,Int.add_assoc]
     rw [eq,r.color _ w,f.color _ hp]

theorem count_between (m : Nat) (lo : 15 ≤ m) (u : Nat)
    (hi : m ≤ (backward.walk u).l.length) :
    ∃ t, (backward.walk t).l.length = m := by
 induction u with
 | zero =>
   have z : (backward.walk 0).l.length = 15 := fifteen.1
   exact ⟨0,by omega⟩
 | succ u ih =>
   by_cases a : m ≤ (backward.walk u).l.length
   · exact ih a
   · have e := (backward.walk u).delta
     rw [Cam.walk] at hi
     exact ⟨u+1,by rw [Cam.walk]; omega⟩

/-- Every initial black-cell count from 15 onwards permits full coverage. -/
theorem exactly_black (m : Nat) (hm : 15 ≤ m) :
    ∃ black : List Pt, black.Nodup ∧ black.length = m ∧
      ∀ p : Pt, ∃ i, (run (board black) i).p = p := by
 obtain ⟨_,_,he⟩ := growth_aux block (Cam.nd backward_nd _) growth_check m
 have bound : m ≤ (backward.walk (4576+104*m)).l.length := by
   rw [Cam.add]
   change m ≤ (block.walk (104*m)).l.length
   omega
 obtain ⟨t,ht⟩ := count_between m hm _ bound
 let c := (backward.walk t).dual
 have nd : c.l.Nodup := Cam.nd backward_nd t
 refine ⟨c.l.map c.localPt,c.map_nd nd,by rw [List.length_map]; exact ht,?_⟩
 intro p
 obtain ⟨i,e⟩ := sweeps_from_past t (c.world p)
 exact ⟨i,(c.inject _ _).mp ((c.model nd i).1.trans e)⟩

#print axioms exactly_black
end Ant

/-  23. Consequences  -/
namespace Ant

def Repeats (B : Board) (s u : Nat) := ∀ t ≥ s, readAt B (t+u) = readAt B t

variable {m v : Pt} {T : Nat}

/-- Every eventual period starts at or after the stated onset, and has length at least 104. -/
theorem Control.optimal (h : Control m v T) (s u : Nat) (pos : 0 < u)
   (rep : Repeats (addMark m) s u) : T+174 ≤ s ∧ 104 ≤ u := by
 have iter (t : Nat) (ht : T+174 ≤ t) (k : Nat) :
     readAt (addMark m) (t+104*k) = readAt (addMark m) t := by
   induction k with
   | zero => simp
   | succ k ih =>
     rw [Nat.mul_succ,← Nat.add_assoc,(h.highway _ (by omega)).2.2,ih]
 constructor
 · apply Classical.byContradiction
   intro hs
   apply h.sharp
   rw [← rep (T+173) (by omega),← rep (T+277) (by omega),
       show T+277+u = T+173+u+104 by omega,(h.highway _ (by omega)).2.2]
 · apply Classical.byContradiction
   intro hu
   obtain ⟨j,_,ne⟩ := h.least u pos (by omega)
   apply ne
   rw [← iter (T+174+j) (by omega) s,← iter (T+174+j+u) (by omega) s,
      show T+174+j+u+104*s = T+174+j+104*s+u by omega,rep _ (by omega)]

def InBox (r : Nat) (p : Pt) :=
  -(r:Int) ≤ p.1 ∧ p.1 ≤ r ∧ -(r:Int) ≤ p.2 ∧ p.2 ≤ r

/-- A formulation without real numbers. For every scale factor M, eventually
M times the number of distinct visited sites in the box is below its area. -/
def ZeroDensity (B : Board) :=
 ∀ M : Nat, ∃ R : Nat, ∀ r ≥ R, ∀ l : List Pt, l.Nodup →
    (∀ q ∈ l, InBox r q ∧ ∃ t, (run B t).p = q) →
    M*l.length < (2*r+1)*(2*r+1)

theorem list_bound {l w : List Pt} (h : l.Nodup) (incl : ∀ x ∈ l, x ∈ w) :
    l.length ≤ w.length := by
 induction l generalizing w with
 | nil => simp
 | cons a l ih =>
   obtain ⟨na,nd⟩ := List.nodup_cons.mp h
   have mem := incl a (List.mem_cons_self ..)
   have le := ih (w := w.erase a) nd (by
     intro x hx
     have ne : x ≠ a := fun e => na (e ▸ hx)
     rw [List.mem_erase_of_ne ne]
     exact incl x (List.mem_cons_of_mem _ hx))
   have := List.length_pos_of_mem mem
   rw [List.length_erase_of_mem mem] at le
   rw [List.length_cons]; omega

theorem xbound (B : Board) (t : Nat) : -(t:Int) ≤ (run B t).p.1 ∧ (run B t).p.1 ≤ t := by
 induction t with
 | zero => simp [run]
 | succ t ih =>
   simp only [run,step,go]
   cases turn (run B t).d ((run B t).read B) <;> simp [dx] <;> omega

theorem Control.last_box (h : Control m v T) (hv : v.1 = 2 ∨ v.1 = -2) (r t : Nat)
    (inside : InBox r (run (addMark m) t).p) :
    t < 104*(r+T+300) := by
 let start := T+174
 by_cases ht : t < start
 · unfold start at ht; omega
 let b := start + (t-start)%104
 let k := (t-start)/104
 have bh : T+174 ≤ b := by unfold b start; omega
 have bl : b < T+278 := by unfold b start; omega
 have te : t = b+104*k := by unfold b k; omega
 let X := fun i => (run (addMark m) i).p.1
 have slide (j : Nat) : X (b+104*j) = X b + (j:Int)*v.1 := by
   induction j with
   | zero => simp
   | succ j ih =>
     have eq : X (b+104*j+104) = X (b+104*j) + v.1 :=
       congrArg Prod.fst (h.highway (b+104*j) (by omega)).1
     rw [Nat.mul_succ,← Nat.add_assoc,eq,ih]
     simp [Int.add_mul,Int.add_assoc]
 have e := slide k
 rw [← te] at e
 have g := xbound (addMark m) b
 unfold X at e
 unfold InBox at inside
 rcases hv with a|a <;> rw [a] at e <;> omega

theorem Control.sparse (h : Control m v T) (hv : v.1 = 2 ∨ v.1 = -2) :
    ZeroDensity (addMark m) := by
 intro M
 refine ⟨T+300+104*M,?_⟩
 intro r hr l nd subset
 let n := 104*(r+T+300)
 let w := (List.range n).map fun t => (run (addMark m) t).p
 have le : l.length ≤ w.length := by
   apply list_bound nd
   intro p hp
   obtain ⟨inB,t,rfl⟩ := subset p hp
   exact List.mem_map.mpr ⟨t,List.mem_range.mpr (h.last_box hv r t inB),rfl⟩
 simp only [w,n,List.length_map,List.length_range] at le
 have f := Nat.mul_le_mul_left M (show l.length ≤ 104*(2*r+1) by omega)
 rw [← Nat.mul_assoc,Nat.mul_comm M 104] at f
 exact Nat.lt_of_le_of_lt f (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

/-- A single additional black square, beyond any prescribed distance and
with no effect on the trajectory through any prescribed time, can reduce
complete coverage to zero asymptotic density. -/
theorem one_more (N : Nat) :
    marks.Nodup ∧ marks.length = 15 ∧ (∀ p, ∃ t, (run (board marks) t).p = p) ∧
    ∃ q : Pt, (q :: marks).Nodup ∧ (q :: marks).length = 16 ∧
      ¬InBox N q ∧ (∀ t ≤ N, run (board (q :: marks)) t = run (board marks) t) ∧
      ZeroDensity (board (q :: marks)) := by
 let q : Pt := (8+(N:Int)*4,13+(N:Int)*4)
 have h : Control q (2,2) (256*N*N+1944*N+3283) := northeast N
 have hm : q ∉ marks := by simpa [seed] using h.white
 have b : board (q :: marks) = addMark q := by
    funext p
    by_cases e : p = q <;> simp [board,addMark,seed,e]
 refine ⟨fifteen.2,fifteen.1,every_square,q,List.nodup_cons.mpr ⟨hm,fifteen.2⟩,
      by rw [List.length_cons,fifteen.1],?_,?_,?_⟩
 · simp only [InBox,q]; omega
 · intro t ht
   rw [b]; exact h.agree _ (by omega)
 · rw [b]; exact h.sparse (.inl rfl)

#print axioms Control.optimal
#print axioms Control.sparse
#print axioms one_more
end Ant

/-  24. MoreData  -/
namespace Ant

def single0 : Detour := ⟨⟨(-2,-3),(0,0),.w, 0, 295, parsePath "0,0,3,1;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,1;0,-3,2,0;-1,-3,3,0;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,0;-1,-5,3,0;-1,-4,0,0;0,-4,1,1;0,-3,0,1;-1,-3,3,1;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,0;1,-6,2,0;0,-6,3,0;0,-5,0,0;1,-5,1,1;1,-4,0,0;2,-4,1,0;2,-5,2,1;3,-5,1,0;3,-6,2,0;2,-6,3,0;2,-5,0,0;3,-5,1,1;3,-4,0,0;4,-4,1,0;4,-5,2,0;3,-5,3,0;3,-4,0,1;2,-4,3,1;2,-5,2,1;3,-5,1,1;3,-4,0,0;4,-4,1,1;4,-3,0,0;5,-3,1,1;5,-2,0,1;4,-2,3,1;4,-3,2,1;5,-3,1,0;5,-4,2,0;4,-4,3,0;4,-3,0,0;5,-3,1,1;5,-2,0,0;6,-2,1,0;6,-3,2,1;7,-3,1,0;7,-4,2,0;6,-4,3,0;6,-3,0,0;7,-3,1,1;7,-2,0,1;6,-2,3,1;6,-3,2,1;7,-3,1,0;7,-4,2,1;8,-4,1,0;8,-5,2,0;7,-5,3,0;7,-4,0,0;8,-4,1,1;8,-3,0,0;9,-3,1,0;9,-4,2,0;8,-4,3,0;8,-3,0,1;7,-3,3,1;7,-4,2,1;8,-4,1,1;8,-3,0,0;9,-3,1,1;9,-2,0,0;10,-2,1,0;10,-3,2,0;9,-3,3,0;9,-2,0,1;8,-2,3,0;8,-1,0,1;7,-1,3,1;7,-2,2,0;6,-2,3,0;6,-1,0,1;5,-1,3,1;5,-2,2,1;6,-2,1,1;6,-1,0,0;7,-1,1,0;7,-2,2,1;8,-2,1,1;8,-1,0,0;9,-1,1,0;9,-2,2,0;8,-2,3,0;8,-1,0,1;7,-1,3,1;7,-2,2,0;6,-2,3,0;6,-1,0,1;5,-1,3,0;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,1;7,2,0,0;8,2,1,0;8,1,2,0;7,1,3,0;7,2,0,1;6,2,3,1;6,1,2,1;7,1,1,1;7,2,0,0;8,2,1,1;8,3,0,0;9,3,1,0;9,2,2,0;8,2,3,0;8,3,0,1;7,3,3,0;7,4,0,1;6,4,3,0;6,5,0,0;7,5,1,1;7,6,0,0;8,6,1,0;8,5,2,0;7,5,3,0;7,6,0,1;6,6,3,1;6,5,2,1;7,5,1,1;7,6,0,0;8,6,1,1;8,7,0,0;9,7,1,0;9,6,2,0;8,6,3,0;8,7,0,1;7,7,3,0;7,8,0,0;8,8,1,0;8,7,2,0;7,7,3,1;7,6,2,1;8,6,1,1;8,7,0,1;7,7,3,0;7,8,0,1;6,8,3,0;6,9,0,0;7,9,1,0;7,8,2,0;6,8,3,1;6,7,2,0;5,7,3,1;5,6,2,1;6,6,1,0;6,5,2,0;5,5,3,1;5,4,2,0;4,4,3,1;4,3,2,1;5,3,1,0;5,2,2,0;4,2,3,0;4,3,0,0;5,3,1,1;5,4,0,1;4,4,3,0;4,5,0,1;3,5,3,0;3,6,0,1;2,6,3,0;2,7,0,0;3,7,1,0;3,6,2,0;2,6,3,1;2,5,2,1;3,5,1,1;3,6,0,1;2,6,3,0;2,7,0,1;1,7,3,0;1,8,0,0;2,8,1,0;2,7,2,0;1,7,3,1;1,6,2,0;0,6,3,1;0,5,2,0;-1,5,3,0;-1,6,0,1;-2,6,3,0;-2,7,0,0;-1,7,1,0;-1,6,2,0;-2,6,3,1;-2,5,2,1;-1,5,1,1;-1,6,0,1;-2,6,3,0;-2,7,0,1;-3,7,3,0;-3,8,0,0;-2,8,1,0;-2,7,2,0;-3,7,3,1;-3,6,2,0;-4,6,3,0;-4,7,0,0;-3,7,1,0;-3,6,2,1;-2,6,1,1;-2,7,0,1;-3,7,3,1;-3,6,2,0;-4,6,3,1;-4,5,2,0;-5,5,3,0;-5,6,0,0;-4,6,1,0;-4,5,2,1;-3,5,1,0;-3,4,2,1;-2,4,1,1;-2,5,0,0;-1,5,1,0;-1,4,2,1;0,4,1,0;0,3,2,1;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,1;0,3,2,0;-1,3,3,1;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,0;-3,1,3,1;-3,0,2,0;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,1;-2,0,1,0;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,1;-2,1,0,1;-3,1,3,1;-3,0,2,1;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,0;-1,-3,3,0;-1,-2,0,0;0,-2,1,1;0,-1,0,0;1,-1,1,1;1,0,0,1;0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,1;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0"⟩,301,305,parsePath "0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,1;2,0,1,1;2,1,0,1;1,1,3,1;1,0,2,0;0,0,3,1;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,1;0,-3,2,0;-1,-3,3,0;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,0;-1,-5,3,0;-1,-4,0,0;0,-4,1,1;0,-3,0,1;-1,-3,3,1;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,0;1,-6,2,0;0,-6,3,0;0,-5,0,0;1,-5,1,1;1,-4,0,0;2,-4,1,0;2,-5,2,1;3,-5,1,0;3,-6,2,0;2,-6,3,0;2,-5,0,0;3,-5,1,1;3,-4,0,0;4,-4,1,0;4,-5,2,0;3,-5,3,0;3,-4,0,1;2,-4,3,1;2,-5,2,1;3,-5,1,1;3,-4,0,0;4,-4,1,1;4,-3,0,0;5,-3,1,1;5,-2,0,1;4,-2,3,1;4,-3,2,1;5,-3,1,0;5,-4,2,0;4,-4,3,0;4,-3,0,0;5,-3,1,1;5,-2,0,0;6,-2,1,0;6,-3,2,1;7,-3,1,0;7,-4,2,0;6,-4,3,0;6,-3,0,0;7,-3,1,1;7,-2,0,1;6,-2,3,1;6,-3,2,1;7,-3,1,0;7,-4,2,1;8,-4,1,0;8,-5,2,0;7,-5,3,0;7,-4,0,0;8,-4,1,1;8,-3,0,0;9,-3,1,0;9,-4,2,0;8,-4,3,0;8,-3,0,1;7,-3,3,1;7,-4,2,1;8,-4,1,1;8,-3,0,0;9,-3,1,1;9,-2,0,0;10,-2,1,0;10,-3,2,0;9,-3,3,0;9,-2,0,1;8,-2,3,0;8,-1,0,1;7,-1,3,1;7,-2,2,0;6,-2,3,0;6,-1,0,1;5,-1,3,1;5,-2,2,1;6,-2,1,1;6,-1,0,0;7,-1,1,0;7,-2,2,1;8,-2,1,1;8,-1,0,0;9,-1,1,0;9,-2,2,0;8,-2,3,0;8,-1,0,1;7,-1,3,1;7,-2,2,0;6,-2,3,0;6,-1,0,1;5,-1,3,0;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,1;7,2,0,0;8,2,1,0;8,1,2,0;7,1,3,0;7,2,0,1;6,2,3,1;6,1,2,1;7,1,1,1;7,2,0,0;8,2,1,1;8,3,0,0;9,3,1,0;9,2,2,0;8,2,3,0;8,3,0,1;7,3,3,0;7,4,0,1;6,4,3,0;6,5,0,0;7,5,1,1;7,6,0,0;8,6,1,0;8,5,2,0;7,5,3,0;7,6,0,1;6,6,3,1;6,5,2,1;7,5,1,1;7,6,0,0;8,6,1,1;8,7,0,0;9,7,1,0;9,6,2,0;8,6,3,0;8,7,0,1;7,7,3,0;7,8,0,0;8,8,1,0;8,7,2,0;7,7,3,1;7,6,2,1;8,6,1,1;8,7,0,1;7,7,3,0;7,8,0,1;6,8,3,0;6,9,0,0;7,9,1,0;7,8,2,0;6,8,3,1;6,7,2,0;5,7,3,1;5,6,2,1;6,6,1,0;6,5,2,0;5,5,3,1;5,4,2,0;4,4,3,1;4,3,2,1;5,3,1,0;5,2,2,0;4,2,3,0;4,3,0,0;5,3,1,1;5,4,0,1;4,4,3,0;4,5,0,1;3,5,3,0;3,6,0,1;2,6,3,0;2,7,0,0;3,7,1,0;3,6,2,0;2,6,3,1;2,5,2,1;3,5,1,1;3,6,0,1;2,6,3,0;2,7,0,1;1,7,3,0;1,8,0,0;2,8,1,0;2,7,2,0;1,7,3,1;1,6,2,0;0,6,3,1;0,5,2,0;-1,5,3,0;-1,6,0,1;-2,6,3,0;-2,7,0,0;-1,7,1,0;-1,6,2,0;-2,6,3,1;-2,5,2,1;-1,5,1,1;-1,6,0,1;-2,6,3,0;-2,7,0,1;-3,7,3,0;-3,8,0,0;-2,8,1,0;-2,7,2,0;-3,7,3,1;-3,6,2,0;-4,6,3,0;-4,7,0,0;-3,7,1,0;-3,6,2,1;-2,6,1,1;-2,7,0,1;-3,7,3,1;-3,6,2,0;-4,6,3,1;-4,5,2,0;-5,5,3,0;-5,6,0,0;-4,6,1,0;-4,5,2,1;-3,5,1,0;-3,4,2,1;-2,4,1,1;-2,5,0,0;-1,5,1,0;-1,4,2,1;0,4,1,0;0,3,2,1;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,1;0,3,2,0;-1,3,3,1;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,0;-3,1,3,1;-3,0,2,0;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,1;-2,0,1,0;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,1;-2,1,0,1;-3,1,3,1;-3,0,2,1;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,0;-1,-3,3,0;-1,-2,0,0;0,-2,1,1;0,-1,0,0"⟩
def single1 : Detour := ⟨⟨(7,1),(0,0),.n, 0, 802, parsePath "0,0,0,1;-1,0,3,0;-1,1,0,1;-2,1,3,0;-2,2,0,0;-1,2,1,0;-1,1,2,0;-2,1,3,1;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1;-2,0,0,1;-3,0,3,0;-3,1,0,1;-4,1,3,0;-4,2,0,0;-3,2,1,1;-3,3,0,1;-4,3,3,0;-4,4,0,0;-3,4,1,0;-3,3,2,0;-4,3,3,1;-4,2,2,1;-3,2,1,0;-3,1,2,0;-4,1,3,1;-4,0,2,0;-5,0,3,1;-5,-1,2,1;-4,-1,1,0;-4,-2,2,1;-3,-2,1,0;-3,-3,2,0;-4,-3,3,0;-4,-2,0,0;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,1;-1,-1,0,1;-2,-1,3,1;-2,-2,2,0;-3,-2,3,0;-3,-1,0,1;-4,-1,3,1;-4,-2,2,1;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,0;-1,-3,2,0;-2,-3,3,0;-2,-2,0,0;-1,-2,1,1;-1,-1,0,0;0,-1,1,0;0,-2,2,0;-1,-2,3,0;-1,-1,0,1;-2,-1,3,1;-2,-2,2,1;-1,-2,1,1;-1,-1,0,0;0,-1,1,1;0,0,0,0;1,0,1,0;1,-1,2,0;0,-1,3,0;0,0,0,1;-1,0,3,1;-1,-1,2,1;0,-1,1,1;0,0,0,0;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,0;0,2,0,1;-1,2,3,1;-1,1,2,1;0,1,1,1;0,2,0,0;1,2,1,0;1,1,2,0;0,1,3,0;0,2,0,1;-1,2,3,0;-1,3,0,0;0,3,1,1;0,4,0,0;1,4,1,0;1,3,2,0;0,3,3,0;0,4,0,1;-1,4,3,1;-1,3,2,1;0,3,1,1;0,4,0,0;1,4,1,1;1,5,0,0;2,5,1,0;2,4,2,0;1,4,3,0;1,5,0,1;0,5,3,0;0,6,0,0;1,6,1,0;1,5,2,0;0,5,3,1;0,4,2,1;1,4,1,1;1,5,0,1;0,5,3,0;0,6,0,1;-1,6,3,0;-1,7,0,0;0,7,1,0;0,6,2,0;-1,6,3,1;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,1;-1,2,1,1;-1,3,0,1;-2,3,3,0;-2,4,0,0;-1,4,1,1;-1,5,0,1;-2,5,3,0;-2,6,0,0;-1,6,1,0;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,0;-3,2,3,1;-3,1,2,1;-2,1,1,0;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,0;-2,-2,2,0;-3,-2,3,0;-3,-1,0,0;-2,-1,1,1"⟩,143,159,parsePath "0,0,0,0;1,0,1,0;1,-1,2,0;0,-1,3,0;0,0,0,1;-1,0,3,0;-1,1,0,1;-2,1,3,0;-2,2,0,0;-1,2,1,0;-1,1,2,0;-2,1,3,1;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1;-2,0,0,1;-3,0,3,0;-3,1,0,1;-4,1,3,0;-4,2,0,0;-3,2,1,1;-3,3,0,1;-4,3,3,0;-4,4,0,0;-3,4,1,0;-3,3,2,0;-4,3,3,1;-4,2,2,1;-3,2,1,0;-3,1,2,0;-4,1,3,1;-4,0,2,0;-5,0,3,1;-5,-1,2,1;-4,-1,1,0;-4,-2,2,1;-3,-2,1,0;-3,-3,2,0;-4,-3,3,0;-4,-2,0,0;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,1;-1,-1,0,1;-2,-1,3,1;-2,-2,2,0;-3,-2,3,0;-3,-1,0,1;-4,-1,3,1;-4,-2,2,1;-3,-2,1,1;-3,-1,0,0;-2,-1,1,0;-2,-2,2,1;-1,-2,1,0;-1,-3,2,0;-2,-3,3,0;-2,-2,0,0;-1,-2,1,1;-1,-1,0,0;0,-1,1,1;0,0,0,0;1,0,1,1;1,1,0,0;2,1,1,0;2,0,2,0;1,0,3,0;1,1,0,1;0,1,3,0;0,2,0,1;-1,2,3,1;-1,1,2,1;0,1,1,1;0,2,0,0;1,2,1,0;1,1,2,0;0,1,3,0;0,2,0,1;-1,2,3,0;-1,3,0,0;0,3,1,1;0,4,0,0;1,4,1,0;1,3,2,0;0,3,3,0;0,4,0,1;-1,4,3,1;-1,3,2,1;0,3,1,1;0,4,0,0;1,4,1,1;1,5,0,0;2,5,1,0;2,4,2,0;1,4,3,0;1,5,0,1;0,5,3,0;0,6,0,0;1,6,1,0;1,5,2,0;0,5,3,1;0,4,2,1;1,4,1,1;1,5,0,1;0,5,3,0;0,6,0,1;-1,6,3,0;-1,7,0,0;0,7,1,0;0,6,2,0;-1,6,3,1;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,1;-1,2,1,1;-1,3,0,1;-2,3,3,0;-2,4,0,0;-1,4,1,1;-1,5,0,1;-2,5,3,0;-2,6,0,0;-1,6,1,0;-1,5,2,0;-2,5,3,1;-2,4,2,1;-1,4,1,0;-1,3,2,0;-2,3,3,1;-2,2,2,0;-3,2,3,1;-3,1,2,1;-2,1,1,0;-2,0,2,0;-3,0,3,1;-3,-1,2,1;-2,-1,1,1"⟩
def single2 : Detour := ⟨⟨(-2,5),(0,0),.w, 0, 983, parsePath "0,0,3,1;0,-1,2,0;-1,-1,3,1;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,1;-3,-3,3,1;-3,-4,2,0;-4,-4,3,0;-4,-3,0,0;-3,-3,1,0;-3,-4,2,1;-2,-4,1,1;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,1;1,-4,0,0;2,-4,1,1;2,-3,0,0;3,-3,1,0;3,-4,2,0;2,-4,3,0;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,1;1,-1,3,1;1,-2,2,1;2,-2,1,0;2,-3,2,0;1,-3,3,1;1,-4,2,1;2,-4,1,1;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,0;3,-1,1,0;3,-2,2,0;2,-2,3,0;2,-1,0,1;1,-1,3,0;1,0,0,0;2,0,1,0;2,-1,2,0;1,-1,3,1;1,-2,2,1;2,-2,1,1;2,-1,0,1;1,-1,3,0;1,0,0,1;0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,1;0,-1,2,1;1,-1,1,1;1,0,0,1;0,0,3,0;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,1;-1,-1,1,1;-1,0,0,1;-2,0,3,0;-2,1,0,0;-1,1,1,0;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,1;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,0;-4,0,3,1;-4,-1,2,1;-3,-1,1,1;-3,0,0,1;-4,0,3,0;-4,1,0,1;-5,1,3,0;-5,2,0,0;-4,2,1,0;-4,1,2,0;-5,1,3,1;-5,0,2,0;-6,0,3,0;-6,1,0,0;-5,1,1,0;-5,0,2,1;-4,0,1,1;-4,1,0,1;-5,1,3,1;-5,0,2,0;-6,0,3,1;-6,-1,2,0;-7,-1,3,0;-7,0,0,0;-6,0,1,0;-6,-1,2,1;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,1;-2,-1,0,1;-3,-1,3,1;-3,-2,2,0;-4,-2,3,0;-4,-1,0,1;-5,-1,3,1;-5,-2,2,0;-6,-2,3,0;-6,-1,0,0;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,0;-2,-3,2,1;-1,-3,1,1;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,0;2,-2,1,0;2,-3,2,0;1,-3,3,0;1,-2,0,1"⟩,143,159,parsePath "0,0,3,0;0,1,0,0;1,1,1,0;1,0,2,0;0,0,3,1;0,-1,2,0;-1,-1,3,1;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,0;-1,-2,2,1;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1;0,-2,3,1;0,-3,2,0;-1,-3,3,1;-1,-4,2,0;-2,-4,3,0;-2,-3,0,1;-3,-3,3,1;-3,-4,2,0;-4,-4,3,0;-4,-3,0,0;-3,-3,1,0;-3,-4,2,1;-2,-4,1,1;-2,-3,0,0;-1,-3,1,0;-1,-4,2,1;0,-4,1,0;0,-5,2,1;1,-5,1,1;1,-4,0,0;2,-4,1,1;2,-3,0,0;3,-3,1,0;3,-4,2,0;2,-4,3,0;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,1;1,-1,3,1;1,-2,2,1;2,-2,1,0;2,-3,2,0;1,-3,3,1;1,-4,2,1;2,-4,1,1;2,-3,0,1;1,-3,3,0;1,-2,0,0;2,-2,1,1;2,-1,0,0;3,-1,1,0;3,-2,2,0;2,-2,3,0;2,-1,0,1;1,-1,3,0;1,0,0,1;0,0,3,0;0,1,0,1;-1,1,3,0;-1,2,0,0;0,2,1,0;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,1;-1,-1,1,1;-1,0,0,1;-2,0,3,0;-2,1,0,0;-1,1,1,0;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,1;-4,0,3,0;-4,1,0,0;-3,1,1,0;-3,0,2,0;-4,0,3,1;-4,-1,2,1;-3,-1,1,1;-3,0,0,1;-4,0,3,0;-4,1,0,1;-5,1,3,0;-5,2,0,0;-4,2,1,0;-4,1,2,0;-5,1,3,1;-5,0,2,0;-6,0,3,0;-6,1,0,0;-5,1,1,0;-5,0,2,1;-4,0,1,1;-4,1,0,1;-5,1,3,1;-5,0,2,0;-6,0,3,1;-6,-1,2,0;-7,-1,3,0;-7,0,0,0;-6,0,1,0;-6,-1,2,1;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,1;-2,-1,0,1;-3,-1,3,1;-3,-2,2,0;-4,-2,3,0;-4,-1,0,1;-5,-1,3,1;-5,-2,2,0;-6,-2,3,0;-6,-1,0,0;-5,-1,1,0;-5,-2,2,1;-4,-2,1,1;-4,-1,0,0;-3,-1,1,0;-3,-2,2,1;-2,-2,1,0;-2,-3,2,1;-1,-3,1,1;-1,-2,0,0;0,-2,1,0;0,-3,2,1;1,-3,1,1;1,-2,0,1"⟩
def single3 : Detour := ⟨⟨(5,-10),(0,0),.e, 0, 1297, parsePath "0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1;0,2,1,1;0,3,0,0;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,1;3,3,1,1;3,4,0,0;4,4,1,0;4,3,2,0;3,3,3,0;3,4,0,1;2,4,3,1;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,0;0,5,0,1;-1,5,3,1;-1,4,2,0;-2,4,3,1;-2,3,2,0;-3,3,3,0;-3,4,0,0;-2,4,1,0;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,1;-1,4,0,1;-2,4,3,1;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,0;-2,0,3,0;-2,1,0,0;-1,1,1,1;-1,2,0,1;-2,2,3,1;-2,1,2,1;-1,1,1,0;-1,0,2,1;0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,1;-1,1,3,1;-1,0,2,1;0,0,1,0;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,1;1,1,3,1;1,0,2,1;2,0,1,0;2,-1,2,0;1,-1,3,0;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,1;4,0,1,0;4,-1,2,0;3,-1,3,0;3,0,0,0;4,0,1,1;4,1,0,1;3,1,3,1;3,0,2,1;4,0,1,0;4,-1,2,1;5,-1,1,0;5,-2,2,0;4,-2,3,0;4,-1,0,0;5,-1,1,1;5,0,0,0;6,0,1,0;6,-1,2,0;5,-1,3,0;5,0,0,1;4,0,3,1;4,-1,2,1;5,-1,1,1;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,0;7,0,2,0;6,0,3,0;6,1,0,1;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,1;2,1,2,1;3,1,1,1;3,2,0,0;4,2,1,0;4,1,2,1;5,1,1,1;5,2,0,0;6,2,1,0;6,1,2,0;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,0;2,3,0,1;1,3,3,1;1,2,2,0;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,0;-2,2,3,0;-2,3,0,0;-1,3,1,0;-1,2,2,1"⟩,143,159,parsePath "0,0,1,0;0,-1,2,0;-1,-1,3,0;-1,0,0,0;0,0,1,1;0,1,0,0;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1;0,2,1,1;0,3,0,0;1,3,1,1;1,4,0,0;2,4,1,0;2,3,2,1;3,3,1,1;3,4,0,0;4,4,1,0;4,3,2,0;3,3,3,0;3,4,0,1;2,4,3,1;2,3,2,0;1,3,3,0;1,4,0,1;0,4,3,0;0,5,0,1;-1,5,3,1;-1,4,2,0;-2,4,3,1;-2,3,2,0;-3,3,3,0;-3,4,0,0;-2,4,1,0;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,1;-1,1,1,1;-1,2,0,1;-2,2,3,0;-2,3,0,0;-1,3,1,1;-1,4,0,1;-2,4,3,1;-2,3,2,1;-1,3,1,0;-1,2,2,0;-2,2,3,1;-2,1,2,0;-3,1,3,0;-3,2,0,0;-2,2,1,0;-2,1,2,1;-1,1,1,0;-1,0,2,1;0,0,1,0;0,-1,2,1;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,0;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,1;1,1,3,1;1,0,2,1;2,0,1,0;2,-1,2,0;1,-1,3,0;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,1;4,0,1,0;4,-1,2,0;3,-1,3,0;3,0,0,0;4,0,1,1;4,1,0,1;3,1,3,1;3,0,2,1;4,0,1,0;4,-1,2,1;5,-1,1,0;5,-2,2,0;4,-2,3,0;4,-1,0,0;5,-1,1,1;5,0,0,0;6,0,1,0;6,-1,2,0;5,-1,3,0;5,0,0,1;4,0,3,1;4,-1,2,1;5,-1,1,1;5,0,0,0;6,0,1,1;6,1,0,0;7,1,1,0;7,0,2,0;6,0,3,0;6,1,0,1;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,1;2,1,2,1;3,1,1,1;3,2,0,0;4,2,1,0;4,1,2,1;5,1,1,1;5,2,0,0;6,2,1,0;6,1,2,0;5,1,3,0;5,2,0,1;4,2,3,1;4,1,2,0;3,1,3,0;3,2,0,1;2,2,3,0;2,3,0,1;1,3,3,1;1,2,2,0;0,2,3,0;0,3,0,1;-1,3,3,1;-1,2,2,1"⟩
def single4 : Detour := ⟨⟨(-8,-2),(0,0),.s, 0, 1744, parsePath "0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,0;4,1,1,0;4,0,2,0;3,0,3,0;3,1,0,1;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,0;0,2,0,0;1,2,1,0;1,1,2,1;2,1,1,1;2,2,0,1;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,1;1,1,0,1;0,1,3,1"⟩,31,43,parsePath "0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,0;4,1,1,0;4,0,2,0;3,0,3,0;3,1,0,1;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,1"⟩
def single5 : Detour := ⟨⟨(-7,-2),(0,0),.e, 0, 1749, parsePath "0,0,1,1;0,1,0,1;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,1;-1,0,0,1;-2,0,3,1;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,1;0,-1,0,1"⟩,49,21,parsePath "0,0,1,0;0,-1,2,1;1,-1,1,1;1,0,0,0;2,0,1,1;2,1,0,0;3,1,1,0;3,0,2,0;2,0,3,0;2,1,0,1;1,1,3,0;1,2,0,1;0,2,3,1;0,1,2,1;1,1,1,1;1,2,0,0;2,2,1,0;2,1,2,0;1,1,3,0;1,2,0,1;0,2,3,0;0,3,0,0;1,3,1,0;1,2,2,0;0,2,3,1;0,1,2,0;-1,1,3,1;-1,0,2,0;-2,0,3,1;-2,-1,2,0;-3,-1,3,0;-3,0,0,0;-2,0,1,0;-2,-1,2,1;-1,-1,1,0;-1,-2,2,0;-2,-2,3,0;-2,-1,0,0;-1,-1,1,1;-1,0,0,1;-2,0,3,1;-2,-1,2,1;-1,-1,1,0;-1,-2,2,1;0,-2,1,1;0,-1,0,0;1,-1,1,0;1,-2,2,0;0,-2,3,0;0,-1,0,1"⟩
def single6 : Detour := ⟨⟨(-8,-8),(0,0),.s, 0, 1820, parsePath "0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,0;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1;2,0,2,1;3,0,1,0;3,-1,2,1;4,-1,1,0;4,-2,2,0;3,-2,3,1;3,-3,2,1;4,-3,1,0;4,-4,2,0;3,-4,3,0;3,-3,0,0;4,-3,1,1;4,-2,0,1;3,-2,3,0;3,-1,0,0;4,-1,1,1;4,0,0,0;5,0,1,1;5,1,0,1;4,1,3,0;4,2,0,1;3,2,3,0;3,3,0,0;4,3,1,0;4,2,2,0;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,1;4,1,1,1;4,2,0,1;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,0;0,2,0,0;1,2,1,0;1,1,2,1;2,1,1,1;2,2,0,1;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,1;1,1,0,1;0,1,3,1;0,0,2,0;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,1;1,-1,0,1;0,-1,3,1;0,-2,2,0;-1,-2,3,0;-1,-1,0,0;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,1;0,-4,2,0;-1,-4,3,0;-1,-3,0,0;0,-3,1,0;0,-4,2,1;1,-4,1,1;1,-3,0,1;0,-3,3,1;0,-4,2,0;-1,-4,3,1;-1,-5,2,0;-2,-5,3,0;-2,-4,0,0;-1,-4,1,0;-1,-5,2,1;0,-5,1,0;0,-6,2,0;-1,-6,3,0;-1,-5,0,0;0,-5,1,1;0,-4,0,1;-1,-4,3,1;-1,-5,2,1;0,-5,1,0;0,-6,2,1;1,-6,1,0;1,-7,2,0;0,-7,3,0;0,-6,0,0;1,-6,1,1;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,1;1,-2,3,1;1,-3,2,1;2,-3,1,0;2,-4,2,0;1,-4,3,1;1,-5,2,1;2,-5,1,0;2,-6,2,0;1,-6,3,0;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,0;3,-2,1,1;3,-1,0,1;2,-1,3,0;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,0;2,2,0,0;3,2,1,0;3,1,2,0;2,1,3,1"⟩,143,159,parsePath "0,0,2,0;-1,0,3,0;-1,1,0,0;0,1,1,0;0,0,2,1;1,0,1,0;1,-1,2,1;2,-1,1,0;2,-2,2,0;1,-2,3,0;1,-1,0,0;2,-1,1,1;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1;2,0,2,1;3,0,1,0;3,-1,2,1;4,-1,1,0;4,-2,2,0;3,-2,3,1;3,-3,2,1;4,-3,1,0;4,-4,2,0;3,-4,3,0;3,-3,0,0;4,-3,1,1;4,-2,0,1;3,-2,3,0;3,-1,0,0;4,-1,1,1;4,0,0,0;5,0,1,1;5,1,0,1;4,1,3,0;4,2,0,1;3,2,3,0;3,3,0,0;4,3,1,0;4,2,2,0;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,1;1,1,2,1;2,1,1,1;2,2,0,0;3,2,1,0;3,1,2,1;4,1,1,1;4,2,0,1;3,2,3,1;3,1,2,0;2,1,3,0;2,2,0,1;1,2,3,0;1,3,0,0;2,3,1,0;2,2,2,0;1,2,3,1;1,1,2,0;0,1,3,1;0,0,2,0;-1,0,3,1;-1,-1,2,0;-2,-1,3,0;-2,0,0,0;-1,0,1,0;-1,-1,2,1;0,-1,1,0;0,-2,2,1;1,-2,1,1;1,-1,0,1;0,-1,3,1;0,-2,2,0;-1,-2,3,0;-1,-1,0,0;0,-1,1,0;0,-2,2,1;1,-2,1,0;1,-3,2,0;0,-3,3,1;0,-4,2,0;-1,-4,3,0;-1,-3,0,0;0,-3,1,0;0,-4,2,1;1,-4,1,1;1,-3,0,1;0,-3,3,1;0,-4,2,0;-1,-4,3,1;-1,-5,2,0;-2,-5,3,0;-2,-4,0,0;-1,-4,1,0;-1,-5,2,1;0,-5,1,0;0,-6,2,0;-1,-6,3,0;-1,-5,0,0;0,-5,1,1;0,-4,0,1;-1,-4,3,1;-1,-5,2,1;0,-5,1,0;0,-6,2,1;1,-6,1,0;1,-7,2,0;0,-7,3,0;0,-6,0,0;1,-6,1,1;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,1;1,-2,3,1;1,-3,2,1;2,-3,1,0;2,-4,2,0;1,-4,3,1;1,-5,2,1;2,-5,1,0;2,-6,2,0;1,-6,3,0;1,-5,0,0;2,-5,1,1;2,-4,0,1;1,-4,3,0;1,-3,0,0;2,-3,1,1;2,-2,0,0;3,-2,1,1;3,-1,0,1;2,-1,3,0;2,0,0,0;3,0,1,1;3,1,0,1;2,1,3,1"⟩
def singles := [single0,single1,single2,single3,single4,single5,single6]
end Ant

/-  25. Selected  -/
namespace Ant

def nearNE : Ray := { NE with base := (4,9), A := 1432, B := 1595 }
theorem nearNE_ok : certificate nearNE = true := by native_decide
theorem extra_4_9 : Control (4,9) (2,2) 1595 := controls nearNE_ok 0

def constantLine (_ : Nat) := L.const 0
theorem singles_ok : singles.all (detourTestAt 1 constantLine) = true := by native_decide

def inside50 (p : Pt) : Bool :=
 decide (-50 ≤ p.1 ∧ p.1 ≤ 50 ∧ -50 ≤ p.2 ∧ p.2 ≤ 50)

def finiteCases : List (Detour × Nat) :=
  (singles.map fun d => (d,0)) ++
   (alternatives.flatMap fun d =>
     ((List.range 13).filter (fun k => inside50 (d.ray.mark k))).map fun k => (d,k))

def points88 := finiteCases.map (fun z => z.1.ray.mark z.2)
def shifts (d : Int) := finiteCases.countP fun z => decide ((z.1.len : Int) - z.1.old = d)

theorem table88 :
    points88.Nodup ∧ points88.length = 88 ∧ points88.all inside50 = true ∧
    shifts 16 = 45 ∧ shifts 12 = 21 ∧ shifts (-28) = 21 ∧ shifts 4 = 1 := by
 native_decide

theorem rejoins88 (D : Detour) (k : Nat) (h : (D,k) ∈ finiteCases) : Rejoin D k := by
 rcases List.mem_append.mp h with a|b
 · obtain ⟨E,e,eq⟩ := List.mem_map.mp a
   simp only [Prod.mk.injEq] at eq
   obtain ⟨rfl,rfl⟩ := eq
   exact detour_at E (List.all_eq_true.mp singles_ok E e) 0
      ⟨0,⟨0,0,by omega,by omega⟩,by omega,by simp [constantLine,L.const,L.atP]⟩
 · obtain ⟨E,e,g⟩ := List.mem_flatMap.mp b
   obtain ⟨j,_,eq⟩ := List.mem_map.mp g
   simp only [Prod.mk.injEq] at eq
   obtain ⟨rfl,rfl⟩ := eq
   exact detour_sound E (List.all_eq_true.mp all_eight E e) j

/-- This supplies 88 distinct witnesses. Exhaustiveness of the finite survey
would additionally require checking the other 10,098 cases. -/
theorem covered88 (p : Pt) (h : p ∈ points88) :
    InBox 50 p ∧ seed p = false ∧ ∀ q, ∃ i, (run (addMark p) i).p = q := by
 have hbox := List.all_eq_true.mp table88.2.2.1 p h
 obtain ⟨⟨d,k⟩,mem,rfl⟩ := List.mem_map.mp h
 have r := rejoins88 d k mem
 simp only [inside50,decide_eq_true_eq] at hbox
 exact ⟨hbox,r.route.first.1,r.joined.covers⟩

#print axioms extra_4_9
#print axioms table88
#print axioms covered88
end Ant

/-  26. Explicit  -/
namespace Ant

/-- An explicit statement of each detour. The arguments of Joined are the
modified board, the original time of rejoining and the modified time.
Apply Joined.covers for complete coverage and Joined.tailEq for the shift. -/
def Offset (m : Pt) (t a b : Nat) :=
    seed m = false ∧ Joined (addMark m) (t+a) (t+b)
theorem detour_1 (k : Nat) :
    Offset (11+(k:Int)*(4),5+(k:Int)*(4)) (256*k*k+1688*k+2210) 143 159 := by
 have h := detours alt0 (List.mem_cons_self ..) k
 exact ⟨h.1,h.2.1⟩

theorem detour_2 (k : Nat) :
    Offset (-6+(k:Int)*(-4),9+(k:Int)*(4)) (256*k*k+1752*k+2455) 143 159 := by
 have h := detours alt1 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) k
 exact ⟨h.1,h.2.1⟩

theorem detour_3 (k : Nat) :
    Offset (-12+(k:Int)*(-4),-12+(k:Int)*(-4)) (256*k*k+2072*k+3636) 143 159 := by
 have h := detours alt2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) k
 exact ⟨h.1,h.2.1⟩

theorem detour_4 (k : Nat) :
    Offset (9+(k:Int)*(4),-14+(k:Int)*(-4)) (256*k*k+1880*k+2921) 143 159 := by
 have h := detours alt3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) k
 exact ⟨h.1,h.2.1⟩

theorem detour_5 (k : Nat) :
    Offset (-12+(k:Int)*(-4),-2+(k:Int)*(0)) (256*k*k+2040*k+3528) 31 43 := by
 have h := detours alt4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) k
 exact ⟨h.1,h.2.1⟩

theorem detour_6 (k : Nat) :
    Offset (-11+(k:Int)*(-4),-2+(k:Int)*(0)) (256*k*k+2040*k+3533) 49 21 := by
 have h := detours alt5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) k
 exact ⟨h.1,h.2.1⟩

theorem detour_7 (k : Nat) :
    Offset (-1+(k:Int)*(0),-14+(k:Int)*(-4)) (256*k*k+1848*k+2813) 31 43 := by
 have h := detours alt6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))) k
 exact ⟨h.1,h.2.1⟩

theorem detour_8 (k : Nat) :
    Offset (-1+(k:Int)*(0),-13+(k:Int)*(-4)) (256*k*k+1848*k+2818) 49 21 := by
 have h := detours alt7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) k
 exact ⟨h.1,h.2.1⟩

#print axioms detour_1
#print axioms detour_8
#print axioms fifteen
#print axioms correctness
#print axioms example_12_17
end Ant
