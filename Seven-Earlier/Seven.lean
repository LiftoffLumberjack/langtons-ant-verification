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
# Seven earlier interlaced boards
Initiated by Payden Miller. Proof and code by OpenAI Codex.
Candidates suggested by Bartosz Naskręcki's agent Claude Code in
https://github.com/nasqret/langton/issues/1#issuecomment-8165705516
Adapted from ThirteenCover.lean. The base descends from offroad-ant's Langton11_15.
Finite checks use native_decide.
-/

/-!
Langton's ant on the infinite integer lattice. Time t is just before read t.
A chart gives a finite list of proposed visits at each lattice point.
All links are checked both ways. The reverse links rule out spurious visits.
-/
namespace Earlier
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
end Earlier

namespace Earlier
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
end Earlier

namespace Earlier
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

def cap (x : Int) : Int := min 21 (max (-21) x)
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

def frozen (x : L) := x.constant || x.above 21 || x.below (-21)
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

def base : List Pt := [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6), (4, 1), (-4, 8), (2, 9), (-2, 8)]

def marks (n : Int) : List Pt :=
 [(12+2*n,66+2*n),(13+2*n,68+2*n),(17+2*n,71+2*n)] ++ base
def seed (n : Int) (p : Pt) := decide (p ∈ marks n)
def Bounded (n : Int) : Prop :=
 ∀ p ∈ marks n, -63 ≤ p.1 ∧ p.1 ≤ 63 ∧ -63 ≤ p.2 ∧ p.2 ≤ 63

theorem bounded {n : Int} (h : -18 ≤ n ∧ n ≤ -4) : Bounded n := by
 intro p hp
 simp only [marks,base,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp <;> omega

def avoid (x : L) := x.below (-64) || x.above 64
def fixedSite (x y : L) := (x.constant && y.constant) || avoid x || avoid y
def orig (x y : L) := x.constant && y.constant && decide (x.c = 0 ∧ y.c = 0)
theorem orig_ok {x y : L} (r : Args) (h : orig x y) :
    (x.atP r,y.atP r) = ((0,0) : Pt) := by
 simp only [orig,Bool.and_eq_true,decide_eq_true_eq] at h
 rw [x.constant_ev r h.1.1,y.constant_ev r h.1.2,h.2.1,h.2.2]

theorem outside {x : L} (h : avoid x) (r : Args) :
    (x.atP r < -63 ∨ x.atP r > 63) ∧ (x.c < -63 ∨ x.c > 63) := by
 simp only [avoid,Bool.or_eq_true] at h
 rcases h with h|h
 · have := x.below_ev r _ h
   simp only [L.below,decide_eq_true_eq] at h
   omega
 · have := x.above_ev r _ h
   simp only [L.above,decide_eq_true_eq] at h
   omega

theorem clear {n : Int} (hb : Bounded n) {x y : Int} (h : x < -63 ∨ x > 63 ∨ y < -63 ∨ y > 63) :
    seed n (x,y) = false ∧ (x,y) ≠ ((0,0) : Pt) := by
 have hx : (x,y) ∉ marks n := fun he => by
   have := hb (x,y) he
   simp only at this
   omega
 simp [seed,hx]
 <;> omega

theorem fixed_ok {n : Int} (hb : Bounded n) {x y : L} (r : Args) (h : fixedSite x y) :
    seed n (x.atP r,y.atP r) = seed n (x.c,y.c) ∧
    ((x.atP r,y.atP r) = ((0,0) : Pt) ↔ x.c = 0 ∧ y.c = 0) := by
 simp only [fixedSite,Bool.and_eq_true,Bool.or_eq_true] at h
 rcases h with (⟨f,g⟩ | h) | h
 · rw [x.constant_ev r f,y.constant_ev r g]; simp
 · have := outside h r
   obtain ⟨a,b⟩ := clear hb (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear hb (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
 · have := outside h r
   obtain ⟨a,b⟩ := clear hb (x:=x.atP r) (y:=y.atP r) (by omega)
   obtain ⟨c,d⟩ := clear hb (x:=x.c) (y:=y.c) (by omega)
   simp only [a,c,b,Prod.mk.injEq] at *
   exact ⟨trivial,iff_of_false id (by omega)⟩
end Earlier
namespace Earlier
/-!
Partition the two coarse coordinates by sign and which is larger in
magnitude. The lesser magnitude and the gap are each either a singleton
below 23, or 23 plus an arbitrary natural number. Residues are modulo 4.
-/
def axis (a : Nat) (u : Bool) : L :=
 if a < 23 then .const a else if u then ⟨23,1,0⟩ else ⟨23,0,1⟩
def grid (a b : Nat) (sx sy swap : Bool) (i j : Nat) : L × L :=
 let lo := axis a true
 let hi := lo.plus (axis b false)
 let x := if swap then hi else lo
 let y := if swap then lo else hi
 ((L.times (if sx then -4 else 4) x).shift i,
  (L.times (if sy then -4 else 4) y).shift j)
def checks (f : L → L → Bool) :=
 (List.range 24).all fun a => (List.range 24).all fun b =>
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
 let r : Args := ⟨max 0 (m-23), max 0 (d-23), by omega, by omega⟩
 let a := min 23 m.toNat
 let b := min 23 d.toNat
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
end Earlier
namespace Earlier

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

def siteTest (n : Int) (A : Atlas) (x y : L) :=
 let l := forms A x y
 stable x y && fixedSite x y &&
    (decide (0 < l.length ∧ l.length = (if x.c = 0 ∧ y.c = 0 then 8 else l.length) ∧
      l.length ≤ (if x.c = 0 ∧ y.c = 0 then 8 else 12))) &&
    chains l (Q.const 0) (seed n (x.c,y.c)) &&
    l.all (fun a => comesFrom A x y a && goesTo A x y a)

structure Local (n : Int) (F : Chart) (p : Pt) : Prop where
 size : 0 < (F p).length ∧ (if p = (0,0) then (F p).length = 8 else (F p).length ≤ 12)
 chain : Chain (F p) 0 (seed n p)
 prev : ∀ a ∈ F p, (a.t = 0 ∧ p = (0,0) ∧ a.d = Dir.n) ∨
   ∃ v ∈ F (back p a.d), v.t+1 = a.t ∧ v.out = a.d
 next : ∀ a ∈ F p, ∃ v ∈ F (go p a.out), v.t = a.t+1 ∧ v.d = a.out

theorem site_sound {n : Int} (hb : Bounded n) {A : Atlas} {x y : L} (r : Args) (h : siteTest n A x y) :
    Local n (chart A) (x.atP r,y.atP r) := by
 simp only [siteTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨hs,hf⟩,len⟩,hc⟩,ht⟩ := h
 have he := forms_ok A hs r
 obtain ⟨hp,ho⟩ := fixed_ok hb r hf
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

theorem global_sound {n : Int} (hb : Bounded n) {A : Atlas} (h : checks (siteTest n A)) :
    ∀ p, Local n (chart A) p := by
 intro p
 obtain ⟨x,y,r,hx,hp⟩ := exhaustive h p
 rw [← hp]
 exact site_sound hb r hx

theorem valid_of {n : Int} (hb : Bounded n) {A : Atlas} (i : initial A) (h : checks (siteTest n A)) : Valid (seed n) (chart A) := by
 refine ⟨?_,fun p => (global_sound hb h p).chain,fun p => (global_sound hb h p).prev,
    fun p => (global_sound hb h p).next⟩
 simpa [initial,List.any_eq_true] using i

end Earlier

namespace Earlier
def Covers (n : Int) : Prop :=
 (marks n).length = 16 ∧ (marks n).Nodup ∧
 (∀ p : Pt, (∃ t : Nat, (run (seed n) t).p = p) ∧
  ∃ k : Nat, 1 ≤ k ∧ k ≤ 12 ∧
    ∃ T : Nat, ∀ t ≥ T, (run (seed n) t).hits p = k) ∧
 (∃ T : Nat, ∀ t ≥ T, (run (seed n) t).hits (-2,2) = 1) ∧
 (∃ T : Nat, ∀ t ≥ T, (run (seed n) t).hits (-1,-4) = 12)

def verify (n : Int) (A : Atlas) :=
 decide ((marks n).length = 16 ∧ (marks n).Nodup) &&
 initial A && checks (siteTest n A) &&
 decide ((chart A (-2,2)).length = 1 ∧ (chart A (-1,-4)).length = 12)

theorem sound {n : Int} {A : Atlas} (hn : -18 ≤ n ∧ n ≤ -4)
   (h : verify n A) : Covers n := by
 simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨cnt,nd⟩,i⟩,reg⟩,one,twelve⟩ := h
 have v := valid_of (bounded hn) i reg
 refine ⟨cnt,nd,?_,?_,?_⟩
 · intro p
   have len := (global_sound (bounded hn) reg p).size
   have ex : ∃ e, e ∈ chart A p := by
     cases hh : chart A p with
     | nil => simp [hh] at len
     | cons a l => exact ⟨a,by simp⟩
   obtain ⟨e,he⟩ := ex
   refine ⟨⟨e.t.toNat,v.locate he⟩,_,len.1,?_,v.eventually p⟩
   have := len.2
   split at this <;> omega
 · simpa only [one] using v.eventually (-2,2)
 · simpa only [twelve] using v.eventually (-1,-4)
end Earlier
