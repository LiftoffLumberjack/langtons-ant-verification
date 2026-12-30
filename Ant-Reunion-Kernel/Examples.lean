import Bridge
import AntSurgery.Grid

/-! A verifier for examples. A compact seed record contains proposed
coordinates at a proposed highway entry. Each field is checked against
the dynamics. No simulation log or predicted frequency is trusted. -/

namespace Reunion
open AntSurgery AntSurgery.Grid ReunionGeometry
set_option autoImplicit false

structure Example where
  recd : Grid.Record
  bx : Nat
  byy : Nat
  ex : Nat
  ey : Nat

namespace Example

def site (s : Example) := Grid.placed s.recd s.bx s.byy
def entry (s : Example) := Grid.placed s.recd s.ex s.ey
def key (s : Example) : Key :=
  let f := s.recd.finish
  keyAt f.heading f.phase f.time s.entry

def test (s : Example) : Bool :=
  let r := s.recd
  Grid.one r s.bx s.byy &&
    Grid.far (fun _ _ => true) r.finish.time
      (fun x y _ _ => (x == s.ex) && (y == s.ey))
      r.x0 r.y0 0 (Grid.flipped 0 (Grid.digit s.bx s.byy))

theorem sound (s : Example) (ok : s.test = true) (t : Int) (ht : t ≥ s.recd.finish.time) :
    route (start [s.site]) t = s.key.path t := by
  unfold test at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨grid, loc⟩ := ok
  have cert := Grid.one_sound s.recd s.bx s.byy grid
  have xok : s.bx < 192 := by
    simp only [Grid.one,Bool.and_eq_true,decide_eq_true_eq] at grid
    exact grid.1.1
  have init := Grid.one_mark s.recd s.bx s.byy xok
  obtain ⟨_,x,y,_,_,sh,hit⟩ := Grid.far_walk (fun _ _ => true) (fun _ => True)
    (fun _ _ _ => trivial) (fun x y _ _ => (x == s.ex) && (y == s.ey))
    s.recd.finish.time _ _ _ _ _ init loc
  have ep : (run s.recd.finish.time (start [s.site])).pos = s.entry := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hit
    exact Prod.ext (sh.posx.trans (by rw [hit.1]; rfl)) (sh.posy.trans (by rw [hit.2]; rfl))
  have e := from_colours (start [s.site]) s.recd.finish.heading s.recd.finish.phase
    s.recd.finish.time cert.1 (s.recd.finish.forever [s.site] cert) t ht
  rw [ep] at e
  exact e

end Example

def jointCount (a b : Key) : Nat :=
  if a.d = b.d then count a.d (b.x-a.x) (b.y-a.y) (b.G-a.G) else 0

theorem key_count (a b : Key) :
    ∃ T : Int, ∀ t ≥ T, meetings104 a.path b.path t = jointCount a b := by
  rcases a with ⟨d,x,y,G⟩
  rcases b with ⟨e,z,w,F⟩
  by_cases h : d = e
  · subst e
    simp only [jointCount, ite_true, Key.path]
    exact ⟨0,fun t _ => (count_block d x y G z w F t).symm⟩
  · obtain ⟨T,he⟩ := different_drifts h x y G z w F
    refine ⟨T,fun t ht => ?_⟩
    have hn (i : Nat) := he (t+i) (by omega)
    simp [meetings104,jointCount,Key.path,h,hn]

theorem examples_count (a b : Example) (ha : a.test = true) (hb : b.test = true) :
    Frequency (start [a.site]) (start [b.site]) (jointCount a.key b.key) := by
  obtain ⟨T,H⟩ := key_count a.key b.key
  refine ⟨max T.toNat (max a.recd.finish.time b.recd.finish.time),fun t ht => ?_⟩
  rw [same_count, ← H t (by omega)]
  apply List.countP_congr
  intro i _
  rw [a.sound ha _ (by omega),b.sound hb _ (by omega)]

def Attained (n : Nat) : Prop :=
  ∃ z w : Square, z ≠ w ∧ Frequency (start [z]) (start [w]) n

theorem attain (a b : Example) (n : Nat) (ha : a.test = true) (hb : b.test = true)
    (hne : a.site ≠ b.site) (he : jointCount a.key b.key = n) : Attained n :=
  ⟨a.site,b.site,hne,he ▸ examples_count a b ha hb⟩

end Reunion

#print axioms Reunion.attain
