import WordResult

/-!
# Exactly which fixed distances recur?

The small group in each sufficiently late batch has three matches. Its
two adjacent gaps account for every fixed recurring consecutive gap.
-/
namespace Ant.Mark
set_option maxHeartbeats 5000000

def Consecutive (B : Board) (d : Nat) : Prop :=
  0 < d ∧ ∀ N : Nat, ∃ t ≥ N, flags B t = true ∧ flags B (t+d) = true ∧
    ∀ r : Nat, t < r → r < t+d → flags B r = false

variable {A : Atlas} {B : Board} {o : Bool} {z k l u v : Int} {d : Nat}

def Scheduled (B : Board) (o : Bool) (z : Int) : Prop :=
  ∃ N : Nat, ∀ t ≥ N, flags B t = true ↔ ∃ k : Int, z+60 ≤ k ∧ (t:Int) ∈ times o k z

theorem exact_schedule (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    Scheduled B o z := by
 obtain ⟨N,hN⟩ := late g h hz (z+60) (by omega)
 refine ⟨N,fun t ht => ⟨hN t ht,?_⟩⟩
 rintro ⟨k,hk,htk⟩
 obtain ⟨r,he,hr⟩ := complete g h hz hk htk
 have : r = t := by omega
 exact this ▸ hr

theorem span_ge (o : Bool) (hz : 10 ≤ z) : 88 ≤ span o z := by
 cases o <;> simp [span] <;> omega

theorem endpoints (o : Bool) (k z : Int) : last o k z = first o k z + span o z := by
 cases o <;> simp [first,last,time,span] <;> omega

theorem middle (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) (hk : z+60 ≤ k) :
    ∃ t : Nat, (t:Int) = first o k z + 44 ∧ flags B t = true := by
 apply complete g h hz hk
 cases o <;> simp [times,time,first] <;> omega

theorem nearby (hz : 10 ≤ z) (hk : (d:Int)+100*z+1000 ≤ k)
    (hl : (d:Int)+100*z+1000 ≤ l)
    (a : u ∈ times o k z) (b : v ∈ times o l z)
    (pos : 0 < d) (e : v = u+d) :
    (u = first o k z ∧ v = first o k z + 44) ∨
    (u = first o k z + 44 ∧ v = last o k z) ∨
    (u = first o k z ∧ v = last o k z) := by
 by_cases lt : k < l
 · have := separate_batches (d:=d) hz lt hk a b; omega
 by_cases gt : l < k
 · have := separate_batches (d:=d) hz gt hl b a; omega
 have eq : l = k := by omega
 subst l
 cases o <;> simp [times,time,first,last,Int.mul_assoc] at a b ⊢ <;>
   rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
   rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | omega

/-- A sufficiently late close pair belongs to the three-match group.
    If it spans that group, a third start lies strictly inside. -/
theorem restrict_pairs (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z)
    (hd : 0 < d) :
    ∃ N : Nat, ∀ t ≥ N, flags B t = true → flags B (t+d) = true →
      d = 44 ∨ d = (span o z).toNat - 44 ∨
      (d = (span o z).toNat ∧ flags B (t+44) = true) := by
 obtain ⟨N,hN⟩ := late g h hz (d+100*z+1000) (by omega)
 refine ⟨N,?_⟩
 intro t ht h1 h2
 obtain ⟨k,hk,a⟩ := hN t ht h1
 obtain ⟨l,hl,b⟩ := hN (t+d) (by omega) h2
 have e := endpoints o k z
 have s := span_ge o hz
 rcases nearby hz hk hl a b hd (by omega) with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
 · left; omega
 · right; left; omega
 · refine Or.inr (Or.inr ⟨by omega,?_⟩)
   obtain ⟨r,er,hr⟩ := middle g h hz (k:=k) (by omega)
   rwa [show t+44 = r by omega]

theorem triples (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z)
    (n : Nat) :
    ∃ t ≥ n, flags B t = true ∧ flags B (t+44) = true ∧ flags B (t+(span o z).toNat) = true ∧
      ∀ r : Nat, t < r → r < t+(span o z).toNat → flags B r = true → r = t+44 := by
 have s := span_ge o hz
 obtain ⟨N,hN⟩ := late g h hz (span o z+100*z+1000) (by omega)
 let k : Int := span o z+100*z+1000+n+N
 have hk : z+60 ≤ k := by unfold k; omega
 obtain ⟨⟨t,et,ht⟩,⟨v,ev,hv⟩⟩ := lower g h hz hk
 obtain ⟨u,eu,hu⟩ := middle g h hz hk
 have e := endpoints o k z
 have small : n ≤ t ∧ N ≤ t := by
   have big : n+N+100*z+1000 ≤ k := by unfold k; omega
   have sq : 0 ≤ k*k := Int.mul_nonneg (by omega) (by omega)
   cases o <;> simp [first,time,Int.mul_assoc] at et <;> omega
 refine ⟨t,small.1,ht,?_,?_,?_⟩
 · rw [show t+44 = u by omega]; exact hu
 · rw [show t+(span o z).toNat = v by omega]; exact hv
 intro r hr hr' hit
 obtain ⟨l,hl,b⟩ := hN r (by omega) hit
 have a : (t:Int) ∈ times o k z := by rw [et]; cases o <;> simp [times,first]
 have hk' : ((r-t:Nat):Int)+100*z+1000 ≤ k := by unfold k; omega
 have hl' : ((r-t:Nat):Int)+100*z+1000 ≤ l := by omega
 have p := nearby hz hk' hl' a b (by omega) (by omega)
 omega

theorem adjacent (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    Consecutive B d ↔ d = 44 ∨ d = (span o z).toNat - 44 := by
 have s := span_ge o hz
 constructor
 · rintro ⟨hd,hc⟩
   obtain ⟨N,hN⟩ := restrict_pairs g h hz hd
   obtain ⟨t,ht,u,v,w⟩ := hc N
   rcases hN t ht u v with e|e|⟨e,mid⟩
   · exact Or.inl e
   · exact Or.inr e
   · have := w (t+44) (by omega) (by omega)
     simp [mid] at this
 · intro e
   refine ⟨by omega,?_⟩
   intro n
   obtain ⟨t,ht,u,v,w,only⟩ := triples g h hz n
   rcases e with e|e
   · subst d
     refine ⟨t,ht,u,v,?_⟩
     intro r hr hr'
     cases hit : flags B r with
     | false => rfl
     | true => have := only r hr (by omega) hit; omega
   · refine ⟨t+44,by omega,v,?_,?_⟩
     · rw [show t+44+d = t+(span o z).toNat by omega]; exact w
     intro r hr hr'
     cases hit : flags B r with
     | false => rfl
     | true => have := only r (by omega) (by omega) hit; omega

theorem spectrum (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    Recurrent B d ↔ d = 0 ∨ d = 44 ∨ d = (span o z).toNat - 44 ∨ d = (span o z).toNat := by
 constructor
 · intro hd
   by_cases e : d = 0
   · exact Or.inl e
   obtain ⟨N,hN⟩ := restrict_pairs g h hz (d:=d) (by omega)
   obtain ⟨t,ht,u,v⟩ := hd N
   rcases hN t ht u v with a|a|⟨a,_⟩ <;> omega
 · intro e
   by_cases full : d = (span o z).toNat
   · rw [full]; exact (largest_gap g h hz).1
   by_cases zero : d = 0
   · subst d
     intro N
     obtain ⟨t,ht,u,_⟩ := (largest_gap g h hz).1 N
     exact ⟨t,ht,u,u⟩
   have hh := (adjacent g h hz (d:=d)).mpr (by omega)
   intro N
   obtain ⟨t,ht,u,v,_⟩ := hh.2 N
   exact ⟨t,ht,u,v⟩

theorem family_schedule (i : Nat) :
    ∃ (z : Int) (o : Bool), 10 ≤ z ∧ param i = 4*z + (if o then -2 else 0) ∧
    Scheduled (seed (param i)) o z := by
 obtain ⟨z,hz,e|e⟩ := phase i
 · refine ⟨z,false,hz,e,?_⟩
   rw [e]
   exact exact_schedule (even_verified.valid hz) checkEven hz
 · refine ⟨z,true,hz,e,?_⟩
   rw [e]
   exact exact_schedule (odd_verified.valid hz) checkOdd hz

theorem gaps (i d : Nat) :
    (Consecutive (seed (param i)) d ↔ d = 44 ∨ d = code i - 44) ∧
    (Recurrent (seed (param i)) d ↔ d = 0 ∨ d = 44 ∨ d = code i - 44 ∨ d = code i) := by
 obtain ⟨z,hz,e|e⟩ := phase i
 · have c : code i = (span false z).toNat := by
     unfold param at e
     simp only [code,span,Bool.false_eq_true,if_false]
     split <;> omega
   rw [e,c]
   exact ⟨adjacent (even_verified.valid hz) checkEven hz,spectrum (even_verified.valid hz) checkEven hz⟩
 · have c : code i = (span true z).toNat := by
     unfold param at e
     simp only [code,span,if_true]
     split <;> omega
   rw [e,c]
   exact ⟨adjacent (odd_verified.valid hz) checkOdd hz,spectrum (odd_verified.valid hz) checkOdd hz⟩

end Ant.Mark
