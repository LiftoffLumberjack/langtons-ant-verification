import Seven

/-!
Address folding for affine families of finite patches. On the diagonal
band the two axes use the same displacement index. The tests in locate
ensure that the same branches apply at every nonnegative parameter pair.
-/
namespace Earlier.Patch
set_option maxHeartbeats 3000000
structure Cut where
 s : Int
 c : Int
 lo : Int
 hi : Int
 deriving Repr, Inhabited
abbrev Label := Int × Int × Bool

def sign (x : Int) : Int := if 0 ≤ x then 1 else -1

def diag (f : Cut) (h a b : Int) : Prop :=
 f.lo ≤ a ∧ a ≤ f.hi+f.s*h ∧ f.lo ≤ b ∧ b ≤ f.hi+f.s*h
instance (f : Cut) (h a b : Int) : Decidable (diag f h a b) := by unfold diag; infer_instance

def piece (f : Cut) (h a : Int) : Bool × Int :=
 if f.c+f.s*h ≤ a then (false,h)
 else if f.c ≤ a then (true,(a-f.c)/f.s)
 else (false,0)

def addr (f : Cut) (h x y : Int) : Label × Int :=
 let a := sign x*x
 let b := sign y*y
 let u := piece f h a
 let v := piece f h (if diag f h a b then a else b)
 ((x-(sign x*f.s)*u.2,y-(sign y*f.s)*v.2,u.1 || v.1),
  if u.1 then u.2 else if v.1 then v.2 else 0)

def signedOK (x : L) := x.above 0 || x.below (-1)
def mag (x : L) := L.times (sign x.c) x

def diagOK (f : Cut) (h a b : L) :=
 let u := a.minus (L.times f.s h)
 let v := b.minus (L.times f.s h)
 (a.above f.lo && u.below f.hi && b.above f.lo && v.below f.hi) ||
 (a.below (f.lo-1) || u.above (f.hi+1) || b.below (f.lo-1) || v.above (f.hi+1))

structure Folded where
 ok : Bool
 m : Bool
 z : L

def foldL (f : Cut) (h a : L) : Folded :=
 let u := a.minus (L.times f.s h)
 if u.above f.c then ⟨true,false,h⟩
 else if a.below (f.c-1) then ⟨u.below (f.c-1),false,.const 0⟩
 else
   let t := a.shift (-f.c)
   ⟨u.below (f.c-1) && a.above f.c &&
     (decide (f.s = 4 ∨ f.s = 8) && decide (t.i%f.s = 0 ∧ t.j%f.s = 0)),
     true,⟨t.c/f.s,t.i/f.s,t.j/f.s⟩⟩

def locate (f : Cut) (h x y : L) : Option (Label × L) :=
 let a := mag x
 let b := mag y
 let u := foldL f h a
 let v := foldL f h (if diag f h.c a.c b.c then a else b)
 let X := x.minus (L.times (sign x.c*f.s) u.z)
 let Y := y.minus (L.times (sign y.c*f.s) v.z)
 if signedOK x && signedOK y && diagOK f h a b && u.ok && v.ok && X.constant && Y.constant then
   some ((X.c,Y.c,u.m || v.m),if u.m then u.z else if v.m then v.z else .const 0)
 else none

def zeroArgs : Args := ⟨0,0,by decide,by decide⟩
@[simp] theorem eval_zero (x : L) : x.atP zeroArgs = x.c := by simp [L.atP,zeroArgs]

theorem sign_ev {x : L} (r : Args) (ok : signedOK x) :
    sign (x.atP r) = sign x.c := by
 rcases Bool.or_eq_true_iff.mp ok with e|e
 · have a := x.above_ev r _ e
   have b := x.above_ev zeroArgs _ e
   rw [eval_zero] at b
   simp [sign,a,b]
 · have a := x.below_ev r _ e
   have b := x.below_ev zeroArgs _ e
   rw [eval_zero] at b
   simp only [sign]; split <;> split <;> omega

theorem diag_ev {f : Cut} {h a b : L} (r : Args) (ok : diagOK f h a b) :
    diag f (h.atP r) (a.atP r) (b.atP r) ↔ diag f h.c a.c b.c := by
 let u := a.minus (L.times f.s h)
 let v := b.minus (L.times f.s h)
 simp only [diagOK,Bool.and_eq_true,Bool.or_eq_true] at ok
 rcases ok with ⟨⟨⟨e,g⟩,k⟩,l⟩|(((e|e)|e)|e)
 · have eq (t : Args) : diag f (h.atP t) (a.atP t) (b.atP t) := by
     have hu := u.below_ev t _ g
     have hv := v.below_ev t _ l
     simp only [u,v,L.minus_ev,L.times_ev] at hu hv
     exact ⟨a.above_ev t _ e,by omega,b.above_ev t _ k,by omega⟩
   exact iff_of_true (eq r) (by simpa using eq zeroArgs)
 · have n (t : Args) : ¬diag f (h.atP t) (a.atP t) (b.atP t) := by
     have := a.below_ev t _ e
     unfold diag
     omega
   exact iff_of_false (n r) (by simpa using n zeroArgs)
 · have n (t : Args) : ¬diag f (h.atP t) (a.atP t) (b.atP t) := by
     have hu := u.above_ev t _ e
     simp only [u,L.minus_ev,L.times_ev] at hu
     unfold diag
     omega
   exact iff_of_false (n r) (by simpa using n zeroArgs)
 · have n (t : Args) : ¬diag f (h.atP t) (a.atP t) (b.atP t) := by
     have := b.below_ev t _ e
     unfold diag
     omega
   exact iff_of_false (n r) (by simpa using n zeroArgs)
 · have n (t : Args) : ¬diag f (h.atP t) (a.atP t) (b.atP t) := by
     have hv := v.above_ev t _ e
     simp only [v,L.minus_ev,L.times_ev] at hv
     unfold diag
     omega
   exact iff_of_false (n r) (by simpa using n zeroArgs)

theorem div_ev (t : L) (r : Args) (s : Int) (hs : s = 4 ∨ s = 8)
    (ok : t.i%s = 0 ∧ t.j%s = 0) :
    t.atP r / s = t.c/s + t.i/s*r.u + t.j/s*r.v := by
 have hi : t.i = t.i/s * s := by rcases hs with rfl|rfl <;> omega
 have hj : t.j = t.j/s * s := by rcases hs with rfl|rfl <;> omega
 have hz : t.atP r = t.c + (t.i/s*r.u+t.j/s*r.v)*s := by
    unfold L.atP
    conv => lhs; rw [hi,hj]
    rw [Int.mul_right_comm (t.i/s) s r.u,Int.mul_right_comm (t.j/s) s r.v,Int.add_mul,Int.add_assoc]
 rw [hz,Int.add_mul_ediv_right _ _ (show s ≠ 0 by omega),Int.add_assoc]

theorem piece_ev {f : Cut} {h a : L} (r : Args) (ok : (foldL f h a).ok) :
    piece f (h.atP r) (a.atP r) =
    ((foldL f h a).m,(foldL f h a).z.atP r) := by
 let u := a.minus (L.times f.s h)
 simp only [foldL] at ok ⊢
 split
 · next g =>
   have hv := u.above_ev r _ g
   simp only [u,L.minus_ev,L.times_ev] at hv
   rw [piece, if_pos (by omega)]
 rename_i g0
 rw [if_neg g0] at ok
 split
 · next g =>
   rw [if_pos g] at ok
   have hv := u.below_ev r _ ok
   have l := a.below_ev r _ g
   simp only [u,L.minus_ev,L.times_ev] at hv
   rw [piece,if_neg (by omega),if_neg (by omega)]
   simp
 · rename_i g
   rw [if_neg g] at ok
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   have hv := u.below_ev r _ ok.1.1
   have l := a.above_ev r _ ok.1.2
   simp only [u,L.minus_ev,L.times_ev] at hv
   rw [piece,if_neg (by omega),if_pos l]
   have hd := div_ev (a.shift (-f.c)) r f.s ok.2.1 ok.2.2
   rw [L.shift_ev,← Int.sub_eq_add_neg] at hd
   rw [hd]
   rfl

theorem locate_ok {f : Cut} {h x y z : L} {k : Label} (r : Args)
    (a : locate f h x y = some (k,z)) :
    addr f (h.atP r) (x.atP r) (y.atP r) = (k,z.atP r) := by
 let p := mag x
 let q := mag y
 let q' := if diag f h.c p.c q.c then p else q
 let u := foldL f h p
 let v := foldL f h q'
 let X := x.minus (L.times (sign x.c*f.s) u.z)
 let Y := y.minus (L.times (sign y.c*f.s) v.z)
 let check := signedOK x && signedOK y && diagOK f h p q && u.ok && v.ok && X.constant && Y.constant
 change (if check then some ((X.c,Y.c,u.m || v.m),if u.m then u.z else if v.m then v.z else L.const 0) else none) = some (k,z) at a
 by_cases ok : check = true
 · rw [if_pos ok] at a
   unfold check at ok
   simp only [Bool.and_eq_true] at ok
   obtain ⟨⟨⟨⟨⟨⟨hx,hy⟩,gd⟩,hu⟩,hv⟩,Xc⟩,Yc⟩ := ok
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
   have px : p.atP r = sign x.c*x.atP r := by simp [p,mag]
   have qy : q.atP r = sign y.c*y.atP r := by simp [q,mag]
   have ed : (if diag f (h.atP r) (p.atP r) (q.atP r) then p.atP r else q.atP r) = q'.atP r := by
     simp only [diag_ev r gd,q']
     split <;> rfl
   have xu := piece_ev (h:=h) (a:=p) r hu
   have yv := piece_ev (h:=h) (a:=q') r hv
   have xx := X.constant_ev r Xc
   have yy := Y.constant_ev r Yc
   simp only [X,Y,L.minus_ev,L.times_ev] at xx yy
   simp only [addr,sign_ev r hx,sign_ev r hy,← px,← qy,ed,xu,yv]
   change ((x.atP r- (sign x.c*f.s)*u.z.atP r,y.atP r-(sign y.c*f.s)*v.z.atP r,u.m || v.m),
    if u.m then u.z.atP r else if v.m then v.z.atP r else 0) =
     ((X.c,Y.c,u.m || v.m), (if u.m then u.z else if v.m then v.z else L.const 0).atP r)
   rw [xx,yy]
   split
   · rfl
   · split
     · rfl
     · simp [X,Y]
 · rw [if_neg ok] at a
   contradiction
end Earlier.Patch
#print axioms Earlier.Patch.locate_ok
