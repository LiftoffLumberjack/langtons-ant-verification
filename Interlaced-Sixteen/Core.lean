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

/- A three-parameter visit atlas for the 16-square family.
   Based on the 13 and 16 square proofs by OpenAI Codex for Payden Miller.
   The only imported library is Std. -/
set_option maxHeartbeats 3000000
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

namespace Ant
structure L where
 c : Int
 i : Int := 0
 j : Int := 0
 l : Int := 0
 deriving Repr, DecidableEq, Inhabited
structure Q where
 c : Int
 i : Int := 0
 j : Int := 0
 l : Int := 0
 ii : Int := 0
 ij : Int := 0
 jj : Int := 0
 il : Int := 0
 jl : Int := 0
 ll : Int := 0
 deriving Repr, DecidableEq, Inhabited

structure Args where
 u : Int
 v : Int
 hu : 0 ≤ u
 hv : 0 ≤ v
 w : Int
 hw : 0 ≤ w

def L.atP (a : L) (r : Args) := a.c + a.i*r.u + a.j*r.v + a.l*r.w
def Q.atP (a : Q) (r : Args) :=
  a.c + a.i*r.u + a.j*r.v + a.l*r.w + a.ii*(r.u*r.u) + a.ij*(r.u*r.v) + a.jj*(r.v*r.v) + a.il*(r.u*r.w) + a.jl*(r.v*r.w) + a.ll*(r.w*r.w)
def L.const (a : Int) : L := ⟨a,0,0,0⟩
def L.shift (a : L) (k : Int) : L := ⟨a.c+k,a.i,a.j,a.l⟩
def L.plus (a b : L) : L := ⟨a.c+b.c,a.i+b.i,a.j+b.j,a.l+b.l⟩
def L.minus (a b : L) : L := ⟨a.c-b.c,a.i-b.i,a.j-b.j,a.l-b.l⟩
def L.times (k : Int) (a : L) : L := ⟨k*a.c,k*a.i,k*a.j,k*a.l⟩
def L.quad (a : L) : Q := ⟨a.c,a.i,a.j,a.l,0,0,0,0,0,0⟩
def L.prod (a b : L) : Q :=
 ⟨a.c*b.c,a.i*b.c+a.c*b.i,a.j*b.c+a.c*b.j,a.l*b.c+a.c*b.l,a.i*b.i,
   a.i*b.j+a.j*b.i,a.j*b.j,a.i*b.l+a.l*b.i,a.j*b.l+a.l*b.j,a.l*b.l⟩
def Q.shift (a : Q) (k : Int) := {a with c := a.c+k}
def Q.plus (a b : Q) : Q := ⟨a.c+b.c,a.i+b.i,a.j+b.j,a.l+b.l,a.ii+b.ii,a.ij+b.ij,a.jj+b.jj,a.il+b.il,a.jl+b.jl,a.ll+b.ll⟩
def Q.le (a b : Q) := decide (a.c ≤ b.c ∧ a.i ≤ b.i ∧ a.j ≤ b.j ∧
    a.ii ≤ b.ii ∧ a.ij ≤ b.ij ∧ a.jj ≤ b.jj ∧ a.l ≤ b.l ∧ a.il ≤ b.il ∧ a.jl ≤ b.jl ∧ a.ll ≤ b.ll)
def Q.const (k : Int) : Q := ⟨k,0,0,0,0,0,0,0,0,0⟩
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
 obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
 have i := Int.mul_le_mul_of_nonneg_right h2 r.hu
 have j := Int.mul_le_mul_of_nonneg_right h3 r.hv
 have ii := Int.mul_le_mul_of_nonneg_right h4 (Int.mul_nonneg r.hu r.hu)
 have ij := Int.mul_le_mul_of_nonneg_right h5 (Int.mul_nonneg r.hu r.hv)
 have jj := Int.mul_le_mul_of_nonneg_right h6 (Int.mul_nonneg r.hv r.hv)
 have l := Int.mul_le_mul_of_nonneg_right h7 r.hw
 have il := Int.mul_le_mul_of_nonneg_right h8 (Int.mul_nonneg r.hu r.hw)
 have jl := Int.mul_le_mul_of_nonneg_right h9 (Int.mul_nonneg r.hv r.hw)
 have ll := Int.mul_le_mul_of_nonneg_right h10 (Int.mul_nonneg r.hw r.hw)
 unfold atP
 omega

def L.constant (x : L) := decide (x.i = 0 ∧ x.j = 0 ∧ x.l = 0)
def L.above (x : L) (n : Int) := decide (x.c ≥ n ∧ x.i ≥ 0 ∧ x.j ≥ 0 ∧ x.l ≥ 0)
def L.below (x : L) (n : Int) := decide (x.c ≤ n ∧ x.i ≤ 0 ∧ x.j ≤ 0 ∧ x.l ≤ 0)
theorem L.above_ev (h : a.above k) : k ≤ a.atP r := by
 simp only [above,decide_eq_true_eq] at h
 have hi := Int.mul_nonneg h.2.1 r.hu
 have hj := Int.mul_nonneg h.2.2.1 r.hv
 have hl := Int.mul_nonneg h.2.2.2 r.hw
 unfold atP; omega
theorem L.below_ev (h : a.below k) : a.atP r ≤ k := by
 simp only [below,decide_eq_true_eq] at h
 have hi := Int.mul_le_mul_of_nonneg_right h.2.1 r.hu
 have hj := Int.mul_le_mul_of_nonneg_right h.2.2.1 r.hv
 have hl := Int.mul_le_mul_of_nonneg_right h.2.2.2 r.hw
 simp only [Int.zero_mul] at hi hj hl
 unfold atP; omega
theorem L.constant_ev (h : a.constant) : a.atP r = a.c := by
 simp only [constant,decide_eq_true_eq] at h
 simp [atP,h.1,h.2.1,h.2.2]

def L.by4 (x : L) : L := ⟨x.c/4,x.i/4,x.j/4,x.l/4⟩
def L.divOK (x : L) := decide (x.i%4 = 0 ∧ x.j%4 = 0 ∧ x.l%4 = 0)
theorem L.div_ev (h : a.divOK) :
    a.atP r / 4 = a.by4.atP r ∧ a.atP r % 4 = a.c % 4 := by
 simp only [divOK,decide_eq_true_eq] at h
 have hi : a.i = a.i/4 * 4 := by omega
 have hj : a.j = a.j/4 * 4 := by omega
 have hl : a.l = a.l/4 * 4 := by omega
 have hz : a.atP r = a.c + (a.i/4*r.u+a.j/4*r.v+a.l/4*r.w)*4 := by
    unfold atP
    conv => lhs; rw [hi,hj,hl]
    rw [Int.mul_right_comm (a.i/4) 4 r.u, Int.mul_right_comm (a.j/4) 4 r.v, Int.mul_right_comm (a.l/4) 4 r.w]
    simp only [Int.add_mul, Int.add_assoc]
 rw [hz,Int.add_mul_ediv_right _ _ (by decide),Int.add_mul_emod_self]
 simp [by4,atP,Int.add_assoc]
end Ant

