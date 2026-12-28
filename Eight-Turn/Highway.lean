import Std

/-!
# A forward-ray criterion for Langton's ant

We take a state immediately before a read. The board may be infinite.
For a block of length n, the rays start at the n read sites, including the
first and excluding the endpoint. Agreement is needed only on these rays.

The key induction compares the true states at times t and t+n. As well as
agreement it proves that the current site belongs to the original rays.
This second fact lets us continue even once t goes beyond the first block.
-/

namespace Density.Highway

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

theorem run_add (s : State) (a b : Nat) :
    run s (a+b) = run (run s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, run, ih, run]

def ray (z d : Pt) (k : Nat) : Pt :=
  (z.1 + (k : Int) * d.1, z.2 + (k : Int) * d.2)

@[simp] theorem ray_zero (z d : Pt) : ray z d 0 = z := by
  simp [ray]

theorem ray_succ (z d : Pt) (k : Nat) :
    ray z d (k+1) = shift (ray z d k) d := by
  simp [ray, shift, Int.add_mul, Int.add_assoc]

theorem swap_shifts (p a b : Pt) :
    shift (shift p a) b = shift (shift p b) a := by
  apply Prod.ext <;> simp only [shift] <;> omega

theorem shift_injective (p q d : Pt) :
    shift p d = shift q d ↔ p = q := by
  simp [shift, Prod.ext_iff]

/-- The second state looks like the first translated by d, on D. -/
structure Matches (D : Pt → Prop) (d : Pt) (s u : State) : Prop where
  pos : u.pos = shift s.pos d
  heading : u.heading = s.heading
  colors : ∀ z, D z → u.board (shift z d) = s.board z

theorem Matches.read {D d s u} (h : Matches D d s u) (hp : D s.pos) :
    u.read = s.read := by
  rw [State.read, State.read, h.pos, h.colors _ hp]

/-- A flip changes the two boards at corresponding sites, including on revisits. -/
theorem Matches.step {D d s u} (h : Matches D d s u) (hp : D s.pos) :
    Matches D d (step s) (step u) := by
  have hc := h.read hp
  constructor
  · simp only [Highway.step, h.heading, hc, h.pos]
    exact swap_shifts _ _ _
  · simp only [Highway.step, h.heading, hc]
  · intro z hz
    simp only [Highway.step, h.pos, shift_injective, hc, h.colors z hz]

def Rays (s : State) (n : Nat) (d : Pt) (z : Pt) : Prop :=
  ∃ i, i < n ∧ ∃ k, z = ray (run s i).pos d k

theorem Rays.base {s : State} {n : Nat} {d : Pt} {i : Nat} (hi : i < n) :
    Rays s n d (run s i).pos := ⟨i, hi, 0, (ray_zero _ _).symm⟩

theorem Rays.next {s n d z} (hz : Rays s n d z) : Rays s n d (shift z d) := by
  obtain ⟨i, hi, k, rfl⟩ := hz
  exact ⟨i, hi, k+1, (ray_succ _ _ _).symm⟩

/-- The input conditions of §5.3 for an arbitrary nonempty block. -/
structure Certificate (s : State) (n : Nat) (d : Pt) : Prop where
  positive : 0 < n
  drift : (run s n).pos = shift s.pos d
  restored : (run s n).heading = s.heading
  forward : ∀ i, i < n → ∀ k,
    s.board (ray (run s i).pos d k) = (run s n).board (ray (run s i).pos d (k+1))

theorem Certificate.initial {s n d} (c : Certificate s n d) :
    Matches (Rays s n d) d s (run s n) := by
  refine ⟨c.drift, c.restored, ?_⟩
  rintro _ ⟨i, hi, k, rfl⟩
  rw [← ray_succ]
  exact (c.forward i hi k).symm

/-- Alignment and confinement hold simultaneously, at every future time. -/
theorem Certificate.induction {s n d} (c : Certificate s n d) (t : Nat) :
    Matches (Rays s n d) d (run s t) (run s (t+n)) ∧
    Rays s n d (run s t).pos := by
  have hn := c.positive
  induction t using Nat.strongRecOn with
  | ind t ih =>
    constructor
    · cases t with
      | zero => rw [Nat.zero_add, run]; exact c.initial
      | succ t =>
        have prev := ih t (Nat.lt_succ_self _)
        rw [Nat.succ_add, run, run]
        exact prev.1.step prev.2
    · by_cases ht : t < n
      · exact Rays.base ht
      · have prev := ih (t-n) (by omega)
        have hpos := prev.1.pos
        rw [Nat.sub_add_cancel (by omega : n ≤ t)] at hpos
        rw [hpos]
        exact prev.2.next

/-- Read at time t+n compared with the read at time t. -/
structure Echo (d : Pt) (s u : State) : Prop where
  pos : u.pos = shift s.pos d
  heading : u.heading = s.heading
  color : u.read = s.read

theorem Certificate.repeats {s n d} (c : Certificate s n d) (t : Nat) :
    Echo d (run s t) (run s (t+n)) := by
  obtain ⟨h, hp⟩ := c.induction t
  exact ⟨h.pos, h.heading, h.read hp⟩

/-- Compare the same phase across arbitrarily many blocks. -/
theorem Certificate.blocks {s n d} (c : Certificate s n d) (i k : Nat) :
    (run s (i+k*n)).pos = ray (run s i).pos d k ∧
    (run s (i+k*n)).heading = (run s i).heading ∧
    (run s (i+k*n)).read = (run s i).read := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := c.repeats (i+k*n)
    rw [Nat.succ_mul, ← Nat.add_assoc, h.pos, h.heading, h.color, ih.1,
      ih.2.1, ih.2.2, ray_succ]
    exact ⟨rfl, rfl, rfl⟩

/-! ## Finite verification

If the input state fits between x = -R and x = R, every state up to time n
fits between x = -(R+n) and x = R+n. A step along a diagonal ray changes x
by two. Thus k > R+n puts the ray outside both boards' black supports.
-/

def Diagonal (d : Pt) : Prop :=
  (d.1 = 2 ∨ d.1 = -2) ∧ (d.2 = 2 ∨ d.2 = -2)

def InStrip (R : Nat) (z : Pt) : Prop := -(R : Int) ≤ z.1 ∧ z.1 ≤ (R : Int)

structure Bounded (s : State) (R : Nat) : Prop where
  here : InStrip R s.pos
  black : ∀ z, s.board z = true → InStrip R z

theorem Bounded.step {s R} (h : Bounded s R) : Bounded (step s) (R+1) := by
  have hp := h.here
  unfold InStrip at hp
  constructor
  · change InStrip (R+1) (shift s.pos (unitVec (turn s.heading s.read)))
    cases turn s.heading s.read <;> simp only [InStrip, shift, unitVec] <;> constructor <;> omega
  · intro z hz
    by_cases e : z = s.pos
    · subst z
      unfold InStrip
      constructor <;> omega
    · simp only [Highway.step, if_neg e] at hz
      have hold := h.black z hz
      unfold InStrip at hold ⊢
      constructor <;> omega

theorem Bounded.run {s R} (h : Bounded s R) (t : Nat) :
    Bounded (run s t) (R+t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem Bounded.white {s R d z k} (h : Bounded s R) (hd : Diagonal d)
    (hz : InStrip k z) (hR : R ≤ k) {m : Nat} (hm : k < m) :
    s.board (ray z d m) = false := by
  cases hbool : s.board (ray z d m) with
  | false => rfl
  | true =>
    have hx := h.black _ hbool
    unfold InStrip at hz hx
    rcases hd.1 with e | e <;> simp only [ray, e] at hx <;> omega

/-- Executable test for n steps. The support bound R and the diagonal
    condition on d are separate hypotheses of the soundness theorem. -/
def check (s : State) (n : Nat) (d : Pt) (R : Nat) : Bool :=
  let u := run s n
  decide (0 < n) && decide (u.pos = shift s.pos d) &&
    decide (u.heading = s.heading) &&
    (List.range n).all fun i =>
      let z := (run s i).pos
      (List.range (R+n+1)).all fun k =>
        s.board (ray z d k) == u.board (ray z d (k+1))

theorem check_sound {s n d R} (h : Bounded s R) (hd : Diagonal d)
    (pass : check s n d R = true) : Certificate s n d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at pass
  refine ⟨pass.1.1.1, pass.1.1.2, pass.1.2, ?_⟩
  intro i hi k
  by_cases hm : k < R+n+1
  · exact pass.2 i hi k hm
  · have hp := (h.run i).here
    have hz : InStrip (R+n) (run s i).pos := by
      unfold InStrip at hp ⊢
      constructor <;> omega
    rw [h.white hd hz (by omega) (by omega : R+n < k),
        (h.run n).white hd hz (Nat.le_refl _) (by omega : R+n < k+1)]

/-! ## Translation to another walk

The second state can have unrelated colors away from the translated rays.
A geometric certificate may establish the initial agreement separately.
-/

theorem ray_shift (z a d : Pt) (k : Nat) :
    ray (shift z a) d k = shift (ray z d k) a := by
  apply Prod.ext <;> simp only [ray, shift] <;> omega

theorem Certificate.compare {s n d a u} (c : Certificate s n d)
    (h : Matches (Rays s n d) a s u) (t : Nat) :
    Matches (Rays s n d) a (run s t) (run u t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step (c.induction t).2

theorem Certificate.transport {s n d a u} (c : Certificate s n d)
    (h : Matches (Rays s n d) a s u) : Certificate u n d := by
  have hu := c.compare h n
  refine ⟨c.positive, ?_, ?_, ?_⟩
  · rw [hu.pos, c.drift, h.pos, swap_shifts]
  · rw [hu.heading, c.restored, h.heading]
  · intro i hi k
    have hz (j : Nat) : Rays s n d (ray (run s i).pos d j) :=
      ⟨i, hi, j, rfl⟩
    rw [(c.compare h i).pos, ray_shift, ray_shift, h.colors _ (hz k),
      hu.colors _ (hz (k+1))]
    exact c.forward i hi k

/-! ## Moving the certificate into the upper region

One may first wait for any number of steps, for example fifty periods.
Write h for an additive advancing coordinate, b for the threshold, and a
for the common translation above it. Lower images may move by v with
h v ≤ h a. They cannot reach a translated ray above the threshold.
-/

theorem Rays.advance {s n d z} (hz : Rays s n d z) (k : Nat) :
    Rays s n d (ray z d k) := by
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [ray_succ]; exact ih.next

theorem Certificate.suffix {s n d} (c : Certificate s n d) (t : Nat) :
    Certificate (run s t) n d := by
  have h := (c.induction t).1
  rw [run_add s t n] at h
  refine ⟨c.positive, h.pos, h.heading, ?_⟩
  intro i _ k
  rw [← run_add s t i, ray_succ]
  exact (h.colors _ ((c.induction (t+i)).2.advance k)).symm

/-- Conditions on the pose and black sites at the beginning of the delayed
    block. Extra black sites strictly below the translated threshold are allowed. -/
structure UpperTranslation (h : Pt → Int) (b : Int) (a : Pt) (s u : State) : Prop where
  additive : ∀ z v, h (shift z v) = h z + h v
  pos : u.pos = shift s.pos a
  heading : u.heading = s.heading
  send : ∀ z, b ≤ h z → s.board z = true → u.board (shift z a) = true
  sources : ∀ w, u.board w = true →
    h w < b + h a ∨ ∃ z v, s.board z = true ∧ w = shift z v ∧
      h v ≤ h a ∧ (b ≤ h z → v = a)

theorem UpperTranslation.agree {h b a s u} (tr : UpperTranslation h b a s u)
    {z : Pt} (high : b ≤ h z) : u.board (shift z a) = s.board z := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hblack
    rcases tr.sources _ hblack with low | ⟨p, v, hp, he, hv, top⟩
    · rw [tr.additive] at low
      omega
    · have eq := congrArg h he
      rw [tr.additive, tr.additive] at eq
      have ev := top (by omega)
      subst v
      rw [(shift_injective _ _ _).mp he]
      exact hp
  · exact tr.send z high

theorem UpperTranslation.matches {h b a s u d n} (tr : UpperTranslation h b a s u)
    (forward : 0 ≤ h d) (high : ∀ i, i < n → b ≤ h (run s i).pos) :
    Matches (Rays s n d) a s u := by
  refine ⟨tr.pos, tr.heading, ?_⟩
  rintro _ ⟨i, hi, k, rfl⟩
  apply tr.agree
  induction k with
  | zero => rw [ray_zero]; exact high i hi
  | succ k ih => rw [ray_succ, tr.additive]; omega

theorem Certificate.upper_transport {h b a s u d n} (c : Certificate s n d) (t : Nat)
    (tr : UpperTranslation h b a (run s t) u)
    (forward : 0 ≤ h d) (high : ∀ i, i < n → b ≤ h (run s (t+i)).pos) :
    Certificate u n d := by
  apply (c.suffix t).transport (a := a)
  apply tr.matches forward
  intro i hi
  rw [← run_add]
  exact high i hi

/-! ## The specified highway and its consequence for coverage -/

def HighwayFrom (s : State) (T : Nat) : Prop :=
  ∃ d, Diagonal d ∧ ∀ t, T ≤ t → Echo d (run s t) (run s (t+104))

def Covers (s : State) : Prop := ∀ z, ∃ t, (run s t).pos = z

theorem highway_of_certificate {s T d} (hd : Diagonal d)
    (c : Certificate (run s T) 104 d) : HighwayFrom s T := by
  refine ⟨d, hd, ?_⟩
  intro t ht
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_assoc, run_add s T u, run_add s T (u+104)]
  exact c.repeats u

/-- A coordinate constant along every line parallel to a diagonal drift. -/
def transverse (d z : Pt) : Int :=
  if d.1 = d.2 then z.1 - z.2 else z.1 + z.2

theorem transverse_shift {d} (hd : Diagonal d) (z : Pt) :
    transverse d (shift z d) = transverse d z := by
  rcases hd with ⟨a | a, b | b⟩ <;> simp [transverse, shift, a, b] <;> omega

private theorem bounded_prefix (f : Nat → Int) (N : Nat) :
    ∃ W : Nat, ∀ t, t < N → -(W : Int) ≤ f t ∧ f t ≤ (W : Int) := by
  induction N with
  | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨max w (f n).natAbs, ?_⟩
    intro t ht
    by_cases e : t = n
    · subst t
      constructor <;> omega
    · have hf := hw t (by omega)
      constructor <;> omega

/-- The strip can be widened to include the finite initial segment. -/
theorem HighwayFrom.strip {s T} (h : HighwayFrom s T) :
    ∃ (d : Pt) (W : Nat), Diagonal d ∧ ∀ t,
      -(W : Int) ≤ transverse d (run s t).pos ∧ transverse d (run s t).pos ≤ (W : Int) := by
  obtain ⟨d, hd, he⟩ := h
  obtain ⟨W, hw⟩ := bounded_prefix (fun t => transverse d (run s t).pos) (T+104)
  refine ⟨d, W, hd, ?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < T+104
    · exact hw t ht
    · have hpos := (he (t-104) (by omega)).pos
      rw [Nat.sub_add_cancel (by omega : 104 ≤ t)] at hpos
      rw [hpos, transverse_shift hd]
      exact ih (t-104) (by omega)

theorem HighwayFrom.not_cover {s T} (h : HighwayFrom s T) : ¬ Covers s := by
  obtain ⟨d, W, _, hw⟩ := h.strip
  intro hc
  obtain ⟨t, ht⟩ := hc ((W : Int)+1, 0)
  have upper := (hw t).2
  rw [ht] at upper
  simp [transverse] at upper
  omega

/-! ## Starting from a finite list of black squares -/

def fromList (marks : List Pt) : State :=
  start fun z => decide (z ∈ marks)

def radius : List Pt → Nat
  | [] => 0
  | z :: zs => max z.1.natAbs (radius zs)

theorem fromList_bounded (marks : List Pt) : Bounded (fromList marks) (radius marks) := by
  constructor
  · simp [InStrip, fromList, start]
  · intro z hz
    simp only [fromList, start, decide_eq_true_eq] at hz
    induction marks with
    | nil => simp at hz
    | cons p ps ih =>
      rw [radius]
      rcases List.mem_cons.mp hz with e | e
      · subst p
        unfold InStrip
        constructor <;> omega
      · have old := ih e
        unfold InStrip at old ⊢
        constructor <;> omega

instance (d : Pt) : Decidable (Diagonal d) := by
  unfold Diagonal
  infer_instance

/-- A reference test from time zero. For a large T, a tighter bound on
    the state at T can instead be supplied directly to check_sound. -/
def verify (marks : List Pt) (T : Nat) (d : Pt) : Bool :=
  decide (Diagonal d) && check (run (fromList marks) T) 104 d (radius marks + T)

/-- The test includes the direction and finite support checks. -/
theorem verify_sound {marks T d} (pass : verify marks T d = true) :
    HighwayFrom (fromList marks) T ∧ ¬ Covers (fromList marks) := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at pass
  have c := check_sound ((fromList_bounded marks).run T) pass.1 pass.2
  have h := highway_of_certificate pass.1 c
  exact ⟨h, h.not_cover⟩

end Density.Highway

#print axioms Density.Highway.Certificate.blocks
#print axioms Density.Highway.check_sound
#print axioms Density.Highway.Certificate.transport
#print axioms Density.Highway.Certificate.upper_transport
#print axioms Density.Highway.highway_of_certificate
#print axioms Density.Highway.HighwayFrom.not_cover
#print axioms Density.Highway.verify_sound
