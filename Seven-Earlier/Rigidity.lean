import Schedules
namespace Earlier.Mark
set_option maxHeartbeats 4000000
abbrev Row := Int × Int
def flag (i : Int) (t : Nat) := matchesAt (seed i) t letters
def agrees (i j : Int) (a b : Nat) := ∀ t, flag i (a+t) = flag j (b+t)
def upper (j : Int) (rows : List Row) :=
 ∃ N : Nat, ∀ t ≥ N, flag j t = true →
  ∃ k : Int, 0 ≤ k ∧ (t:Int) ∈ rows.map (value k)
def boundedRows (rows : List Row) (M : Int) :=
 ∀ x ∈ rows, 728 ≤ x.1 ∧ x.1 ≤ 1192 ∧ -M ≤ x.2 ∧ x.2 ≤ M
def shiftRow (x : Row) (d : Int) : Row := (x.1,x.2+d)

theorem bounds (i : Int) (h : i ∈ indices) : boundedRows (coeffs i) 1000 := by
 have u : ∀ j ∈ indices, boundedRows (coeffs j) 1000 := by
   unfold boundedRows
   decide
 exact u i h

theorem window {x : Row} {k M : Int} (hk : 0 ≤ k)
 (h : 728 ≤ x.1 ∧ x.1 ≤ 1192 ∧ -M ≤ x.2 ∧ x.2 ≤ M) :
  256*(k*k)+728*k-M ≤ value k x ∧ value k x ≤ 256*(k*k)+1192*k+M := by
 have hl := Int.mul_le_mul_of_nonneg_right h.1 hk
 have hu := Int.mul_le_mul_of_nonneg_right h.2.1 hk
 simp only [value,Int.mul_assoc]
 omega

theorem square_mono {k l : Int} (hk : 0 ≤ k) (hl : k ≤ l) : k*k ≤ l*l :=
 Int.le_trans (Int.mul_le_mul_of_nonneg_left hl hk) (Int.mul_le_mul_of_nonneg_right hl (by omega))

theorem lock {k l M d : Int} {x y : Row}
 (hm : 0 ≤ M) (hl : 0 ≤ l) (hk : 2*M+1 ≤ k) (hd : -M ≤ d ∧ d ≤ M)
 (hx : 728 ≤ x.1 ∧ x.1 ≤ 1192 ∧ -1000 ≤ x.2 ∧ x.2 ≤ 1000)
 (hy : 728 ≤ y.1 ∧ y.1 ≤ 1192 ∧ -M ≤ y.2 ∧ y.2 ≤ M)
 (big : 3*M+1001 ≤ k)
 (eq : value k x + d = value l y) : shiftRow x d = y := by
 have wx := window (M:=1000) (k:=k) (by omega) hx
 have wy := window hl hy
 have e : l=k := by
   by_cases a : k < l
   · have q := square_mono (k:=k+1) (l:=l) (by omega) (by omega)
     simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at q
     omega
   by_cases b : l < k
   · have q := square_mono (k:=l) (l:=k-1) hl (by omega)
     simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at q
     omega
   omega
 subst l
 unfold value at eq
 have eb : x.1=y.1 := by
   by_cases a : x.1 < y.1
   · have q := Int.mul_le_mul_of_nonneg_right (show x.1+1 ≤ y.1 by omega) (show 0 ≤ k by omega)
     rw [Int.add_mul,Int.one_mul] at q
     omega
   by_cases b : y.1 < x.1
   · have q := Int.mul_le_mul_of_nonneg_right (show y.1+1 ≤ x.1 by omega) (show 0 ≤ k by omega)
     rw [Int.add_mul,Int.one_mul] at q
     omega
   omega
 rw [eb] at eq
 exact Prod.ext eb (show x.2+d = y.2 by omega)

theorem transport {i j : Int} {a b : Nat} {rows : List Row} {M : Int}
 (hi : i ∈ indices) (up : upper j rows) (br : boundedRows rows M)
 (e : agrees i j a b) :
 ∀ x ∈ coeffs i, shiftRow x ((b:Int)-a) ∈ rows := by
 intro x hx
 obtain ⟨N,hN⟩ := up
 let D := M.natAbs + a + b + N + 1000
 let k : Int := 4*D+2000
 have dn : 0 ≤ (D:Int) := by omega
 have kl : 3*(D:Int)+1001 ≤ k := by unfold k; omega
 have kn : 40 ≤ k := by omega
 have big : (N:Int)+a+b ≤ D := by unfold D; omega
 have lm : M ≤ D := by unfold D; omega
 obtain ⟨t,ht,hit⟩ := (all_schedules i hi).2 k kn (value k x) (List.mem_map_of_mem hx)
 have wx := window (M:=1000) (k:=k) (by omega) (bounds i hi x hx)
 have sq := square_mono (k:=0) (l:=k) (by decide) (by omega)
 have m : flag j (b+(t-a)) = true := by
    rw [← e (t-a),show a+(t-a)=t by omega]
    exact hit
 obtain ⟨l,hl,g⟩ := hN _ (by omega) m
 obtain ⟨y,hy,ey⟩ := List.mem_map.mp g
 have v := br y hy
 have r := lock (M:=D) (d:=(b:Int)-a) dn hl (by omega) (by omega) (bounds i hi x hx)
    (y:=y) (by omega) kl (by omega)
 rw [r]
 exact hy

def distinguishes (i j : Int) : Prop :=
 ∃ x ∈ coeffs i, ∀ y ∈ coeffs j, x.1 = y.1 →
    (∀ z ∈ coeffs i, shiftRow z (y.2-x.2) ∈ coeffs j) → i=j ∧ x.2=y.2

theorem rigid (i j : Int) (hi : i ∈ indices) (hj : j ∈ indices) (a b : Nat)
    (e : agrees i j a b) : i=j ∧ a=b := by
 have check : ∀ i ∈ indices, ∀ j ∈ indices, distinguishes i j := by
   unfold distinguishes
   decide
 have g := transport hi (show upper j (coeffs j) from (all_schedules j hj).1) (bounds j hj) e
 obtain ⟨x,hx,q⟩ := check i hi j hj
 have r := q _ (g x hx) rfl
 simp only [shiftRow] at r g
 rw [show x.2 + ((b:Int)-a) - x.2 = (b:Int)-a by omega] at r
 exact ⟨(r g).1,by have := (r g).2; omega⟩
end Earlier.Mark
