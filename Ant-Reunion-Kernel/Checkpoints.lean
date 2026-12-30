import Examples

/-! Save the entire finite grid at checkpoints for long proofs. Each
segment is re-evaluated by the kernel, including all four state fields. -/
namespace Reunion
open AntSurgery AntSurgery.Grid AntSurgery.Walk AntSurgery.Trail
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Frame where
  x : Nat
  y : Nat
  d : Nat
  g : Nat

def Frame.matches (v : Frame) (x y d g : Nat) :=
  Nat.beq x v.x && Nat.beq y v.y && Nat.beq d v.d && Nat.beq g v.g

def ceiling (s : Example) := low s.recd.finish.heading s.recd.x0 s.recd.y0 s.recd.bound

def segment (s : Example) (m : Nat) (p q : Frame) : Bool :=
  far (ceiling s) m q.matches p.x p.y p.d p.g

private theorem compose {c c' : Nat → Nat → Bool} {q : Frame}
    (inc : ∀ x y, c x y = true → c' x y = true)
    (n : Nat) (k : Nat → Nat → Nat → Nat → Bool)
    (ok : far c' n k q.x q.y q.d q.g = true)
    (m x y d g : Nat) (h : far c m q.matches x y d g = true) :
    far c' (n+m) k x y d g = true := by
  induction m generalizing x y d g with
  | zero =>
    change q.matches x y d g = true at h
    simp only [Frame.matches,Bool.and_eq_true,Nat.beq_eq] at h
    rw [h.1.1.1,h.1.1.2,h.1.2,h.2]
    exact ok
  | succ m ih =>
    have hw : within c x y = true := by
      cases a : within c x y
      · simp [far,a] at h
      · rfl
    have hw' : within c' x y = true := by
      unfold within at *
      cases a : inside x y
      · simp [a] at hw
      · exact inc x y (by simpa [a] using hw)
    rw [Nat.add_succ]
    cases e : dark g (digit x y) <;>
      simp only [far,hw,hw',Bool.cond_true,e,Bool.cond_false] at h ⊢ <;>
      exact ih _ _ _ _ h

def beginFrame (s : Example) : Frame :=
  ⟨s.recd.x0,s.recd.y0,0,flipped 0 (digit s.bx s.byy)⟩

def lastTest (s : Example) (x y d g : Nat) :=
  let r := s.recd
  let f := r.finish
  cond (Nat.beq d (Trail.trail f.heading f.phase).2.val)
    (near 312 (fun a b _ _ => !(low f.heading r.x0 r.y0 (r.bound+9) a b)) f.phase x y d g) false

def pass (s : Example) (n : Nat) (p : Frame) : Prop :=
  far (ceiling s) n (lastTest s) p.x p.y p.d p.g = true ∧
  far (fun _ _ => true) n (fun x y _ _ => (x == s.ex) && (y == s.ey)) p.x p.y p.d p.g = true

theorem combine (s : Example) (m n : Nat) (p q : Frame)
    (h : segment s m p q = true) (rest : pass s n q) :
    pass s (n+m) p :=
  ⟨compose (q:=q) (c:=ceiling s) (fun _ _ e => e) n _ rest.1 m _ _ _ _ h,
   compose (q:=q) (c:=ceiling s) (fun _ _ _ => rfl) n _ rest.2 m _ _ _ _ h⟩

theorem checked_example (s : Example)
    (small : s.bx < 192 ∧ level s.recd.finish.heading s.site ≤ 2 * s.recd.bound)
    (ok : pass s s.recd.finish.time (beginFrame s)) : s.test = true := by
  simp only [Example.test, one, Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨small,ok.1⟩,ok.2⟩

end Reunion
