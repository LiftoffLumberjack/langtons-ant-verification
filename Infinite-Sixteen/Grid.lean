import Core
namespace Ant
set_option maxHeartbeats 2000000
/- Sort |x/4|, |y/4|, z. Split each successive gap at 14. -/
def axis (a : Nat) (s : Nat) : L :=
 if a < 14 then .const a else match s with
 | 0 => ⟨14,1,0,0⟩
 | 1 => ⟨14,0,1,0⟩
 | _ => ⟨14,0,0,1⟩

def wedge (f : L → L → L → Bool) (a : Nat) :=
 (List.range 15).all fun b => (List.range 15).all fun c =>
 let i := axis a 0
 let j := i.plus (axis b 1)
 let k := j.plus (axis c 2)
 f i j k

theorem sorted {f : L → L → L → Bool} (h : ∀ a < 15, wedge f a)
    (i j k : Int) (hi : 0 ≤ i) (hj : i ≤ j) (hk : j ≤ k) :
    ∃ x y z : L, ∃ r : Args, f x y z ∧ x.atP r = i ∧ y.atP r = j ∧ z.atP r = k := by
 let r : Args := ⟨max 0 (i-14), max 0 (j-i-14), by omega, by omega, max 0 (k-j-14),by omega⟩
 let a := min 14 i.toNat
 let b := min 14 (j-i).toNat
 let c := min 14 (k-j).toNat
 have ha : (axis a 0).atP r = i := by
   simp [axis,L.atP,L.const,a,r]; split <;> simp <;> omega
 have hb : (axis b 1).atP r = j-i := by
   simp [axis,L.atP,L.const,b,r]; split <;> simp <;> omega
 have hc : (axis c 2).atP r = k-j := by
   simp [axis,L.atP,L.const,c,r]; split <;> simp <;> omega
 have t := h a (by unfold a; omega)
 unfold wedge at t
 have t' := List.all_eq_true.mp t b (List.mem_range.mpr (by unfold b; omega))
 have t'' := List.all_eq_true.mp t' c (List.mem_range.mpr (by unfold c; omega))
 refine ⟨_,_,_,r,t'',ha,?_,?_⟩ <;> simp only [L.plus_ev,ha,hb,hc] <;> omega

def perm (f : L → L → L → Bool) (a b c : L) :=
 f a b c && f a c b && f b a c && f b c a && f c a b && f c b a

theorem unsorted {f : L → L → L → Bool} (h : ∀ a < 15, wedge (perm f) a)
    (i j k : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    ∃ x y z : L, ∃ r : Args, f x y z ∧ x.atP r = i ∧ y.atP r = j ∧ z.atP r = k := by
 have s := sorted h
 simp only [perm,Bool.and_eq_true] at s
 by_cases ij : i ≤ j
 · by_cases jk : j ≤ k
   · obtain ⟨x,y,z,r,hf,hx,hy,hz⟩ := s i j k hi ij jk
     exact ⟨x,y,z,r,hf.1.1.1.1.1,hx,hy,hz⟩
   by_cases ik : i ≤ k
   · obtain ⟨x,z,y,r,hf,hx,hz,hy⟩ := s i k j hi ik (by omega)
     exact ⟨x,y,z,r,hf.1.1.1.1.2,hx,hy,hz⟩
   · obtain ⟨z,x,y,r,hf,hz,hx,hy⟩ := s k i j hk (by omega) ij
     exact ⟨x,y,z,r,hf.1.1.2,hx,hy,hz⟩
 · by_cases ik : i ≤ k
   · obtain ⟨y,x,z,r,hf,hy,hx,hz⟩ := s j i k hj (by omega) ik
     exact ⟨x,y,z,r,hf.1.1.1.2,hx,hy,hz⟩
   by_cases jk : j ≤ k
   · obtain ⟨y,z,x,r,hf,hy,hz,hx⟩ := s j k i hj jk (by omega)
     exact ⟨x,y,z,r,hf.1.2,hx,hy,hz⟩
   · obtain ⟨z,y,x,r,hf,hz,hy,hx⟩ := s k j i hk (by omega) (by omega)
     exact ⟨x,y,z,r,hf.2,hx,hy,hz⟩

def signed (f : L → L → L → Bool) (x y z : L) :=
 if z.c < 14 then z.constant else
 [true,false].all fun sx => [true,false].all fun sy =>
 (List.range 4).all fun i => (List.range 4).all fun j =>
 f ((L.times (if sx then -4 else 4) x).shift i)
   ((L.times (if sy then -4 else 4) y).shift j) z

def checks (f : L → L → L → Bool) := wedge (perm (signed f))
theorem exhaustive {f : L → L → L → Bool} (h : ∀ a < 15, checks f a)
    (p : Pt) (Z : Int) (hZ : 14 ≤ Z) :
    ∃ x y z : L, ∃ r : Args, f x y z ∧ (x.atP r,y.atP r) = p ∧ z.atP r = Z := by
 rcases p with ⟨X,Y⟩
 let u := X / 4
 let v := Y / 4
 let U := if u < 0 then -u else u
 let V := if v < 0 then -v else v
 have hu : 0 ≤ U := by unfold U; split <;> omega
 have hv : 0 ≤ V := by unfold V; split <;> omega
 obtain ⟨x,y,z,r,hf,hx,hy,hz⟩ := unsorted (f:=signed f) h U V Z hu hv (by omega)
 unfold signed at hf
 split at hf
 · have := z.constant_ev r hf; omega
 let sx := decide (u < 0)
 let sy := decide (v < 0)
 let i := (X%4).toNat
 let j := (Y%4).toNat
 have both (t : Bool) : t ∈ [true,false] := by cases t <;> simp
 have h1 := List.all_eq_true.mp hf sx (both _)
 have h2 := List.all_eq_true.mp h1 sy (both _)
 have h3 := List.all_eq_true.mp h2 i (List.mem_range.mpr (by unfold i; omega))
 have h4 := List.all_eq_true.mp h3 j (List.mem_range.mpr (by unfold j; omega))
 refine ⟨_,_,_,r,h4,?_,hz⟩
 simp only [L.shift_ev,L.times_ev,hx,hy,Prod.mk.injEq]
 constructor
 · simp only [sx,U,u,i,decide_eq_true_eq]; split <;> omega
 · simp only [sy,V,v,j,decide_eq_true_eq]; split <;> omega
end Ant
