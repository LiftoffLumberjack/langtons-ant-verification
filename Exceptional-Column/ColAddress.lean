import ColFold
namespace Earlier.Column
open Patch
set_option maxHeartbeats 3000000

theorem colMap {α β : Type} {f : α → β} {u : Option α} {v : β} :
    u.map f = some v ↔ ∃ a, u = some a ∧ f a = v := by
 cases u <;> simp
theorem colBind {α β : Type} {f : α → Option β} {u : Option α} {v : β} :
    (u >>= f) = some v ↔ ∃ a, u = some a ∧ f a = some v := by
 cases u <;> simp

def Move.read (r : Args) (v : Move L) : Move Int := ⟨v.m,v.z.atP r,v.u.atP r⟩

theorem zone_ev {f : Layout} {h a : L} {i : Nat} (r : Args)
    (ok : zoneL f h a = some i) : zone f (h.atP r) (a.atP r) = i := by
 let p := a.minus (L.times f.d h)
 let q := a.minus (L.times 2 (L.times f.d h))
 have ep : p.atP r = a.atP r-f.d*h.atP r := by simp [p]
 have eq : q.atP r = a.atP r-2*(f.d*h.atP r) := by simp [q]
 unfold zone
 rw [←ep,←eq]
 simp only [zoneL,Bool.not_eq_true] at ok
 split at ok
 · next b => have := a.below_ev r _ b; rw [if_pos (by omega)]; exact Option.some.inj ok
 split at ok
 · contradiction
 next b =>
   have := a.above_ev r 40 (by simpa using b)
   rw [if_neg (by omega)]
   split at ok
   · next b => have := p.below_ev r _ b; rw [if_pos (by omega)]; exact Option.some.inj ok
   split at ok
   · contradiction
   next b =>
     have := p.above_ev r f.hi (by simpa using b)
     rw [if_neg (by omega)]
     split at ok
     · next b => have := p.below_ev r _ b; rw [if_pos (by omega)]; exact Option.some.inj ok
     split at ok
     · contradiction
     next b =>
       have := p.above_ev r (f.B-f.hi) (by simpa using b)
       rw [if_neg (by omega)]
       split at ok
       · next b => have := q.below_ev r _ b; rw [if_pos (by omega)]; exact Option.some.inj ok
       split at ok
       · next b => have := q.above_ev r _ b; rw [if_neg (by omega)]; exact Option.some.inj ok
       contradiction

theorem quotient_ev {t z : L} {d : Int} (r : Args) (ok : quotient d t = some z) :
    t.atP r / d = z.atP r := by
 unfold quotient at ok
 split at ok
 · next h =>
   obtain rfl := (Option.some.inj ok).symm
   obtain ⟨hs,hu,hv⟩ := h
   have hi : t.i = t.i/d * d := by rcases hs with rfl|rfl <;> omega
   have hj : t.j = t.j/d * d := by rcases hs with rfl|rfl <;> omega
   have hz : t.atP r = t.c + (t.i/d*r.u+t.j/d*r.v)*d := by
      unfold L.atP
      conv => lhs; rw [hi,hj]
      rw [Int.mul_right_comm (t.i/d) d r.u,Int.mul_right_comm (t.j/d) d r.v,Int.add_mul,Int.add_assoc]
   rw [hz,Int.add_mul_ediv_right _ _ (show d ≠ 0 by omega),←Int.add_assoc]
   rfl
 contradiction

theorem lane_ev {f : Layout} {h a : L} {v : Move L} (r : Args)
    (ok : laneL f h a = some v) : lane f (h.atP r) (a.atP r) = v.read r := by
 let p := a.minus (L.times f.d h)
 let q := a.minus (L.times 2 (L.times f.d h))
 have ep : p.atP r = a.atP r-f.d*h.atP r := by simp [p]
 have eq : q.atP r = a.atP r-2*(f.d*h.atP r) := by simp [q]
 unfold lane
 rw [←ep,←eq]
 simp only [laneL,Bool.not_eq_true] at ok
 split at ok
 · next b =>
    have := a.below_ev r _ b
    rw [if_pos (by omega),←Option.some.inj ok]
    simp [Move.read]
 split at ok
 · contradiction
 next b =>
   have := a.above_ev r f.c (by simpa using b)
   rw [if_neg (by omega)]
   split at ok
   · next b =>
     have := p.below_ev r _ b
     rw [if_pos (by omega)]
     obtain ⟨z,hz,rfl⟩ := colMap.mp ok
     have hh := quotient_ev r hz
     rw [L.shift_ev,←Int.sub_eq_add_neg] at hh
     simp only [hh,Move.read]
   split at ok
   · contradiction
   next b =>
     have := p.above_ev r f.c (by simpa using b)
     rw [if_neg (by omega)]
     split at ok
     · next b =>
       have := p.below_ev r _ b
       rw [if_pos (by omega),←Option.some.inj ok]
       simp [Move.read]
     split at ok
     · contradiction
     next b =>
       have := p.above_ev r (f.B-f.c) (by simpa using b)
       rw [if_neg (by omega)]
       split at ok
       · next b =>
         have := q.below_ev r _ b
         rw [if_pos (by omega)]
         obtain ⟨z,hz,rfl⟩ := colMap.mp ok
         have hh := quotient_ev r hz
         rw [L.shift_ev,←Int.sub_eq_add_neg] at hh
         change (p.atP r - (f.B - f.c)) / f.d = _ at hh
         simp only [Move.read,L.plus_ev,hh]
       split at ok
       · next b =>
          have := q.above_ev r _ b
          rw [if_neg (by omega),←Option.some.inj ok]
          simp [Move.read]
       contradiction

theorem other_ev {f : Layout} {h b : L} {i j : Nat} {v w : Move L} (r : Args)
    (ok : otherL f h b i j v = some w) :
    other f (h.atP r) (b.atP r) i j (v.read r) = w.read r := by
 unfold otherL at ok
 unfold other
 split
 · next e => rw [if_pos e] at ok; exact lane_ev r ok
 next e =>
   rw [if_neg e] at ok
   split
   · next k => rw [if_pos k] at ok; rw [←Option.some.inj ok]
   next k =>
     rw [if_neg k] at ok
     rw [←Option.some.inj ok]
     simp [Move.read]

theorem locate_ok {f : Layout} {h x y z : L} {k : Label} (r : Args)
    (ok : locate f h x y = some (k,z)) :
    addr f (h.atP r) (x.atP r) (y.atP r) = (k,z.atP r) := by
 simp only [locate,colBind] at ok
 obtain ⟨i,hi,j,hj,u,hu,v,hv,g⟩ := ok
 split at g
 · next a =>
   simp only [Bool.and_eq_true] at a
   obtain ⟨⟨⟨sx,sy⟩,cx⟩,cy⟩ := a
   obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
   have px : (mag x).atP r = sign x.c*x.atP r := by simp [mag]
   have qy : (mag y).atP r = sign y.c*y.atP r := by simp [mag]
   have xx := L.constant_ev _ r cx
   have yy := L.constant_ev _ r cy
   simp only [L.minus_ev,L.times_ev] at xx yy
   simp only [addr,sign_ev r sx,sign_ev r sy,← px,← qy,zone_ev r hi,zone_ev r hj,
              lane_ev r hu,other_ev r hv]
   simp only [Move.read,xx,yy]
   split <;> rfl
 contradiction
end Earlier.Column
