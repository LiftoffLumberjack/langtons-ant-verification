import Scanner
import ScheduleLink
/-!
Batch six consecutive word starts. The last gap goes to the first
start of the next batch. The scanner is indifferent to phase.
-/
namespace Earlier.Readout
set_option maxHeartbeats 4000000

structure Six where
 a : Int
 b : Int
 c : Int
 d : Int
 e : Int
 f : Int

def Six.nth (s : Six) : Nat → Int
 | 0 => s.a
 | 1 => s.b
 | 2 => s.c
 | 3 => s.d
 | 4 => s.e
 | _ => s.f

def Six.mem (s : Six) (t : Int) :=
 t = s.a ∨ t = s.b ∨ t = s.c ∨ t = s.d ∨ t = s.e ∨ t = s.f

theorem Six.has (s : Six) (t : Int) : s.mem t ↔ ∃ r, r < 6 ∧ s.nth r = t := by
 constructor
 · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
   · exact ⟨0,by decide,rfl⟩
   · exact ⟨1,by decide,rfl⟩
   · exact ⟨2,by decide,rfl⟩
   · exact ⟨3,by decide,rfl⟩
   · exact ⟨4,by decide,rfl⟩
   · exact ⟨5,by decide,rfl⟩
 · rintro ⟨r,h,rfl⟩
   have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
   rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Six.mem,Six.nth]

def intervals (F : Int → Six) (k : Int) : Six :=
 let s := F k
 ⟨s.b-s.a,s.c-s.b,s.d-s.c,s.e-s.d,s.f-s.e,(F (k+1)).a-s.f⟩

def series (F : Int → Six) (K : Int) (i : Nat) :=
 (F (K+((i/6:Nat):Int))).nth (i%6)

def Six.positive (s : Six) :=
 0<s.a ∧ 0<s.b ∧ 0<s.c ∧ 0<s.d ∧ 0<s.e ∧ 0<s.f

/-- Trials meeting the six phases, including the three which cross a boundary. -/
def checks (x y : Six) (n : Int) (r : Nat) : Prop :=
 trial x.a x.b x.c x.d = none ∧
 trial x.b x.c x.d x.e = none ∧
 trial x.c x.d x.e x.f = (if 2=r then some n else none) ∧
 trial x.d x.e x.f y.a = none ∧
 trial x.e x.f y.a y.b = none ∧
 trial x.f y.a y.b y.c = (if 5=r then some n else none)

variable {F : Int → Six} {K n : Int} {r : Nat}

theorem intervals_eq (i : Nat) :
    gap (series F K) i = series (intervals F) K i := by
 simp only [gap, series]
 by_cases h : i%6 = 5
 · rw [show ((i+1)/6:Nat) = i/6+1 by omega,show (i+1)%6 = 0 by omega,h]
   simp only [Int.natCast_add,Int.natCast_one,← Int.add_assoc]; rfl
 · rw [show ((i+1)/6:Nat) = i/6 by omega,show (i+1)%6 = i%6+1 by omega]
   have v : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 := by omega
   rcases v with e|e|e|e|e <;> rw [e] <;> rfl

theorem enumerate {ts : Int → List Int}
    (late : Late n ts K)
    (eq : ∀ k t, t ∈ ts k ↔ (F k).mem t)
    (pos : ∀ k, K ≤ k → (intervals F k).positive) :
    Enumerates n (series F K) := by
 obtain ⟨N,h⟩ := late
 refine ⟨?_,N,?_⟩
 · intro i
   suffices 0 < gap (series F K) i by unfold gap at this; omega
   rw [intervals_eq]
   have e := pos (K+((i/6:Nat):Int)) (by omega)
   have v : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
   unfold series
   unfold Six.positive at e
   rcases v with a|a|a|a|a|a <;> rw [a] <;> simp only [Six.nth] <;> omega
 · intro t ht
   rw [h t ht]
   constructor
   · rintro ⟨k,hk,m⟩
     obtain ⟨j,hj,e⟩ := (Six.has _ _).mp ((eq k t).mp m)
     let i := 6*(k-K).toNat + j
     refine ⟨i,?_⟩
     unfold series
     rw [show K+((i/6:Nat):Int)=k by unfold i;omega,show i%6=j by unfold i;omega]
     exact e
   · rintro ⟨i,e⟩
     exact ⟨K+((i/6:Nat):Int),by omega,(eq _ _).mpr ((Six.has _ _).mpr ⟨i%6,by omega,e⟩)⟩

theorem six_scan (phase : r=2 ∨ r=5)
    (pass : ∀ k, K ≤ k → checks (F k) (F (k+1)) n r)
    (i : Nat) : tryAt (series F K) i = if i%6=r then some n else none := by
 let k := K+((i/6:Nat):Int)
 obtain ⟨a,b,c,d,e,f⟩ := pass k (by unfold k;omega)
 have v : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
 have localAt (j u : Nat) (mj : j%6=u) (base : j/6=i/6) :
     series F K j = (F k).nth u := by unfold series;rw [mj,base]
 have nextAt (j u : Nat) (mj : j%6=u) (base : j/6=i/6+1) :
     series F K j = (F (k+1)).nth u := by
   unfold series
   rw [mj,show K+((j/6:Nat):Int)=k+1 by unfold k;omega]
 unfold tryAt
 rcases v with h|h|h|h|h|h
 · rw [localAt i 0 (by omega) (by omega),
       localAt (i+1) 1 (by omega) (by omega),
       localAt (i+2) 2 (by omega) (by omega),
       localAt (i+3) 3 (by omega) (by omega),
       h,
       if_neg (by omega)]
   exact a
 · rw [localAt i 1 (by omega) (by omega),
       localAt (i+1) 2 (by omega) (by omega),
       localAt (i+2) 3 (by omega) (by omega),
       localAt (i+3) 4 (by omega) (by omega),
       h,
       if_neg (by omega)]
   exact b
 · rw [localAt i 2 (by omega) (by omega),
       localAt (i+1) 3 (by omega) (by omega),
       localAt (i+2) 4 (by omega) (by omega),
       localAt (i+3) 5 (by omega) (by omega),
       h]
   exact c
 · rw [localAt i 3 (by omega) (by omega),
       localAt (i+1) 4 (by omega) (by omega),
       localAt (i+2) 5 (by omega) (by omega),
       nextAt (i+3) 0 (by omega) (by omega),
       h,
       if_neg (by omega)]
   exact d
 · rw [localAt i 4 (by omega) (by omega),
       localAt (i+1) 5 (by omega) (by omega),
       nextAt (i+2) 0 (by omega) (by omega),
       nextAt (i+3) 1 (by omega) (by omega),
       h,
       if_neg (by omega)]
   exact e
 · rw [localAt i 5 (by omega) (by omega),
       nextAt (i+1) 0 (by omega) (by omega),
       nextAt (i+2) 1 (by omega) (by omega),
       nextAt (i+3) 2 (by omega) (by omega),
       h]
   exact f

theorem solve_six {ts : Int → List Int} (late : Late n ts K)
    (eq : ∀ k t, t ∈ ts k ↔ (F k).mem t)
    (phase : r=2 ∨ r=5)
    (good : ∀ k, K ≤ k → (intervals F k).positive ∧
          checks (intervals F k) (intervals F (k+1)) n r) :
    Solved n := by
 refine ⟨series F K,enumerate late eq (fun k h => (good k h).1),?_⟩
 apply scan (r:=r) (by omega)
 intro i
 rw [show gap (series F K) = series (intervals F) K from funext intervals_eq]
 exact six_scan phase (fun k h => (good k h).2) i

end Earlier.Readout
