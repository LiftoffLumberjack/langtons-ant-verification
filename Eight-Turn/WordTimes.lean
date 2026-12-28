import WordSound
namespace Ant.Mark
set_option maxHeartbeats 5000000

def span (o : Bool) (z : Int) := if o then 32*z-232 else 32*z-124
variable {o : Bool} {z k l u v : Int} {B : Board} {A : Atlas}

theorem window (hz : 10 ≤ z) (hk : 0 ≤ k) (h : u ∈ times o k z) :
    256*(k*k) + 728*k - 80*z - 1000 ≤ u ∧ u ≤ 256*(k*k) + 984*k := by
 cases o <;> simp [times,time,Int.mul_assoc] at h <;> omega

theorem square_mono (hk : 0 ≤ k) (hl : k ≤ l) : k*k ≤ l*l :=
 Int.le_trans (Int.mul_le_mul_of_nonneg_left hl hk) (Int.mul_le_mul_of_nonneg_right hl (by omega))

theorem separate_batches (hz : 10 ≤ z) (hl : k < l) {d : Nat}
    (hk : (d:Int)+100*z+1000 ≤ k) (h : u ∈ times o k z) (h' : v ∈ times o l z) :
    u + d < v := by
 have a := (window hz (by omega) h).2
 have b := (window hz (by omega) h').1
 have q := square_mono (k:=k+1) (l:=l) (by omega) (by omega)
 simp only [Int.add_mul, Int.mul_add,Int.one_mul,Int.mul_one] at q
 omega

theorem same_batch (hz : 10 ≤ z) {d : Nat} (hk : (d:Int)+100*z+1000 ≤ k)
    (h : u ∈ times o k z) (h' : v ∈ times o k z) (hd : v = u+d) :
    (d:Int) ≤ span o z := by
 cases o <;> simp [times,time,span,Int.mul_assoc] at h h' ⊢ <;> omega

theorem event_bound (F : Chart) (ps : List Pt) :
    ∃ N : Nat, ∀ p ∈ ps, ∀ e ∈ F p, e.t < (N:Int) := by
 have site (es : List E) : ∃ N : Nat, ∀ e ∈ es, e.t < (N:Int) := by
   induction es with
   | nil => exact ⟨0,by simp⟩
   | cons a es ih =>
     obtain ⟨N,hN⟩ := ih
     refine ⟨N+a.t.toNat+1,?_⟩
     intro e he
     rcases List.mem_cons.mp he with rfl|h
     · omega
     · have := hN e h; omega
 induction ps with
 | nil => exact ⟨0,by simp⟩
 | cons p ps ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := site (F p)
    refine ⟨M+N,?_⟩
    intro q hq e he
    rcases List.mem_cons.mp hq with rfl|h
    · have := hM e he; omega
    · have := hN q h e he; omega

theorem past_box {F : Chart} (g : Valid B F) (R : Int) :
    ∃ N : Nat, ∀ t ≥ N, ¬ (-R ≤ (run B t).p.1 ∧ (run B t).p.1 ≤ R ∧
       -R ≤ (run B t).p.2 ∧ (run B t).p.2 ≤ R) := by
 let xs := (List.range (2*R.toNat+1)).map (fun (n : Nat) => (n:Int)-R)
 have mem (x : Int) (a : -R ≤ x) (b : x ≤ R) : x ∈ xs :=
    List.mem_map.mpr ⟨(x+R).toNat,List.mem_range.mpr (by omega),by omega⟩
 obtain ⟨N,hN⟩ := event_bound F (xs.flatMap fun x => xs.map fun y => (x,y))
 refine ⟨N,?_⟩
 intro t ht h
 have hx := mem _ h.1 h.2.1
 have hy := mem _ h.2.2.1 h.2.2.2
 obtain ⟨e,he,et⟩ := (g.fits t).existsHere
 have := hN (run B t).p (List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩) e he
 omega

theorem late (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z)
    (K : Int) (_hK : 0 ≤ K) :
    ∃ N : Nat, ∀ t ≥ N, matchesAt B t letters →
      ∃ k : Int, K ≤ k ∧ (t:Int) ∈ times o k z := by
 obtain ⟨N,hN⟩ := past_box g (4*z+120)
 have hx := (Bool.and_eq_true_iff.mp h).1
 refine ⟨N+(256*(K*K)+984*K).toNat+1,?_⟩
 intro t ht hit
 obtain ⟨x,y,v,r,hh,hp,hv⟩ := exhaustive (f:=test A o)
     (fun i hi => List.all_eq_true.mp hx i (List.mem_range.mpr hi)) (run B t).p z hz
 have hyp := classify r (show Valid B (chart A (v.atP r)) by rw [hv];exact g) hh hp hit
 rw [hv] at hyp
 obtain ⟨j,hj,tj⟩ := hyp.resolve_left (hN t (by omega))
 refine ⟨j,?_,tj⟩
 by_cases e : j ≤ K
 · have := square_mono hj e
   have := (window hz hj tj).2
   omega
 · omega

theorem recurring_upper (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z)
    {d : Nat} (hd : Recurrent B d) : (d:Int) ≤ span o z := by
 obtain ⟨N,hN⟩ := late g h hz (d+100*z+1000) (by omega)
 obtain ⟨t,ht,a,b⟩ := hd N
 obtain ⟨i,hi,u⟩ := hN t ht a
 obtain ⟨j,hj,v⟩ := hN (t+d) (by omega) b
 by_cases e : i < j
 · have := separate_batches (d:=d) hz e hi u v; omega
 by_cases f : j < i
 · have := separate_batches (d:=d) hz f hj v u; omega
 have he : i = j := by omega
 subst j
 exact same_batch hz hi u v (by omega)

theorem largest_gap (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    Largest B (span o z).toNat := by
 constructor
 · intro N
   let k : Int := z+60+N
   obtain ⟨⟨t,ht,hit⟩,⟨s,hs,hit'⟩⟩ := lower (k:=k) g h hz (by unfold k; omega)
   have big : z+60+N ≤ k := by unfold k; omega
   have sq : 0 ≤ k*k := Int.mul_nonneg (by omega) (by omega)
   have pairEq : N ≤ t ∧ t+(span o z).toNat = s := by
     cases o <;> simp [first,last,time,span,Int.mul_assoc] at ht hs ⊢ <;> omega
   exact ⟨t,pairEq.1,hit,by rw [pairEq.2]; exact hit'⟩
 · intro d hd
   have := recurring_upper g h hz hd
   omega
end Ant.Mark
