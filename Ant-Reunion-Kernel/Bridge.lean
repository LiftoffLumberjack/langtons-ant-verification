import Alignment
import Tails

/-! An exact equality of positions and incoming headings, in the original
coordinate system, with no change of time for the comparisons. -/
namespace Reunion
open AntSurgery AntSurgery.Trail ReunionGeometry
set_option autoImplicit false

/-- A pose uses the heading *before* the next turn. -/
def pose (a : World) (n : Nat) : Square × Fin 4 :=
  ((run n a).pos, (run n a).dir)

def meetings (a b : World) (t : Nat) : Nat :=
  (List.range 104).countP fun i => decide (pose a (t+i) = pose b (t+i))

def Synchronize (a b : World) : Prop :=
  ∃ T : Nat, ∀ t ≥ T, pose a t = pose b t

def Frequency (a b : World) (n : Nat) : Prop :=
  ∃ T : Nat, ∀ t ≥ T, meetings a b t = n

def route (a : World) (t : Int) := encode (pose a t.toNat)

theorem route_eq (a b : World) (t : Nat) :
    route a t = route b t ↔ pose a t = pose b t := by
  simp only [route, Int.toNat_natCast]
  generalize pose a t = r
  generalize pose b t = s
  rcases r with ⟨⟨x,y⟩,i⟩
  rcases s with ⟨⟨x',y'⟩,j⟩
  simp only [encode, Pose.mk.injEq, Prod.mk.injEq, letter_injective, and_assoc]

theorem same_count (a b : World) (t : Nat) :
    meetings a b t = meetings104 (route a) (route b) t := by
  unfold meetings meetings104
  apply List.countP_congr
  intro i _
  rw [decide_eq_true_eq, decide_eq_true_eq, ← Int.natCast_add, route_eq]

structure Key where
  d : Drift
  x : Int
  y : Int
  G : Int

def Key.path (k : Key) := highway k.d k.x k.y k.G

def keyAt (h : Fin 4) (p T : Nat) (z : Square) : Key :=
  ⟨orientation h, z.1 - (track h p).x, z.2 - (track h p).y, (T:Int) - p - offset h⟩

private def slot (d : Drift) (n : Int) : Pose :=
  (walk d)[(n % 104).toNat]?.getD ⟨0,0,'E'⟩

private theorem formula (d : Drift) (x y G t : Int) :
    highway d x y G t =
      ⟨x + (slot d (t-G)).x + (t-G)/104 * u d,
       y + (slot d (t-G)).y + (t-G)/104 * v d, (slot d (t-G)).heading⟩ := rfl

private theorem placed (h : Fin 4) (p T i : Nat) (z : Square) :
    (keyAt h p T z).path ((T:Int) + i) =
      translate (z.1 - (track h p).x) (z.2 - (track h p).y) (track h (p+i)) := by
  simp only [Key.path, keyAt, track, formula]
  rw [show (T:Int) + i - (T - p - offset h) =
           offset h + ((p+i : Nat) : Int) - 0 by omega]
  simp only [translate, Int.zero_add, Int.add_assoc]

/-- Convert ANY proven suffix of the colour stream, at any phase.
The same lemma handles both the K=1 theorem and the concrete examples. -/
theorem from_colours (a : World) (h : Fin 4) (p T : Nat)
    (head : (trail h p).2 = (run T a).dir)
    (cols : ∀ i, reads a (T+i) = colour (p+i)) (t : Int) (ht : t ≥ T) :
    route a t = (keyAt h p T (run T a).pos).path t := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, t = (T:Int) + i := ⟨(t-T).toNat, by omega⟩
  have f := follow a T p i h head (fun j _ => cols j) i (Nat.le_refl i)
  rw [placed,alignment h (p+i),alignment h p]
  simp only [route, show ((T:Int) + i).toNat = T + i by omega, pose, encode, translate,
    Pose.mk.injEq, f.2.2, and_true]
  constructor <;> omega

/-- Move an anchor along the drift to put its x-coordinate at 0 or 1.
Compensate for the same number of periods in its clock. -/
theorem normalize (d : Drift) (x y G : Int) :
    ∃ p b g : Int, (0 ≤ p ∧ p ≤ 1) ∧
      ∀ t : Int, highway d x y G t = highway d p b g t := by
  let q := x / u d
  refine ⟨x % 2, y - q * v d, G - 104 * q, by omega, ?_⟩
  intro t
  have hx : x = x % 2 + q * u d := by
    unfold q
    cases d <;> simp only [u] <;> omega
  have es : slot d (t - (G - 104*q)) = slot d (t-G) := by
    unfold slot
    rw [show (t - (G - 104*q)) % 104 = (t-G)%104 by omega]
  rw [formula, formula, es]
  rw [show (t - (G - 104*q)) / 104 = (t-G)/104 + q by omega]
  simp only [Int.add_mul, Pose.mk.injEq, and_true]
  constructor <;> omega

theorem actual_tail (a : World) (ha : Highway a) :
    ∃ (d : Drift) (p b G A : Int), (0 ≤ p ∧ p ≤ 1) ∧
      ∀ t ≥ A, route a t = highway d p b G t := by
  obtain ⟨T,hh⟩ := ha
  let h := (run T a).dir
  have cols (i : Nat) : reads a (T+i) = colour (0+i) := by
    rw [hh,empty_colours,Nat.zero_add]
  let k := keyAt h 0 T (run T a).pos
  obtain ⟨p,b,g,hp,e⟩ := normalize k.d k.x k.y k.G
  exact ⟨k.d,p,b,g,T,hp,fun t ht =>
    (from_colours a h 0 T rfl cols t ht).trans (e t)⟩

theorem highway_gap (a b : World) (ha : Highway a) (hb : Highway b) :
    ∃ T n : Nat, (∀ t ≥ T, meetings a b t = n) ∧
      (n ≤ 17 ∨ (n = 104 ∧ ∀ t ≥ T, pose a t = pose b t)) := by
  obtain ⟨d,p,y,G,A,hp,h1⟩ := actual_tail a ha
  obtain ⟨e,q,z,F,B,hq,h2⟩ := actual_tail b hb
  obtain ⟨T,n,hn,hgap⟩ := eventual_gap (route a) (route b) d e p y G q z F A B hp hq h1 h2
  refine ⟨T.toNat,n,fun t ht => (same_count a b t).trans (hn t (by omega)), ?_⟩
  exact hgap.imp_right fun hh =>
    ⟨hh.1,fun t ht => (route_eq a b t).mp (hh.2 t (by omega))⟩

end Reunion

#print axioms Reunion.actual_tail
#print axioms Reunion.highway_gap
