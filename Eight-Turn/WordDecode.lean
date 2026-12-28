import WordSpectrum

/-!
# A finite decoding rule valid after a board-dependent transient

Wait for a start t without a start 44 moves earlier, and with a start
44 moves later. Take the first start strictly after that later one.
Its distance from t is the board's code. No observation horizon is assumed.
-/
namespace Ant.Mark
set_option maxHeartbeats 3000000

def Trigger (B : Board) (t : Nat) : Prop :=
  44 ≤ t ∧ flags B (t-44) = false ∧ flags B t = true ∧ flags B (t+44) = true

def Reading (B : Board) (t d : Nat) : Prop :=
  44 < d ∧ flags B (t+d) = true ∧
  ∀ r : Nat, t+44 < r → r < t+d → flags B r = false

def Decodes (B : Board) (m : Nat) : Prop :=
  (∀ n : Nat, ∃ t ≥ n, Trigger B t) ∧
  (∃ N : Nat, ∀ t ≥ N, Trigger B t → ∀ d, Reading B t d ↔ d = m)

def decode (m : Nat) : Nat :=
  if m%32 = 24 then 2*((m-88)/32) else 2*((m-196)/32)+1

theorem decode_code (i : Nat) : decode (code i) = i := by
 unfold decode code
 split <;> split <;> omega

variable {A : Atlas} {B : Board} {o : Bool} {z : Int} {t d m : Nat}

theorem reading_unique (a : Reading B t d) (b : Reading B t m) : d = m := by
 rcases Nat.lt_trichotomy d m with h|h|h
 · have e := b.2.2 (t+d) (by have := a.1; omega) (by omega)
   have := a.2.1
   simp_all
 · exact h
 · have e := a.2.2 (t+m) (by have := b.1; omega) (by omega)
   have := b.2.1
   simp_all

theorem triggers (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) (n : Nat) :
    ∃ t ≥ n, Trigger B t := by
 have bound := (largest_gap g h hz).2
 have hn : ¬ Recurrent B ((span o z).toNat + 44) := fun r => by
   have := bound _ r; omega
 unfold Recurrent at hn
 obtain ⟨N,hn⟩ := Classical.not_forall.mp hn
 obtain ⟨t,ht,u,v,w,_⟩ := triples g h hz (N+n+44)
 refine ⟨t,by omega,by omega,?_,u,v⟩
 cases e : flags B (t-44) with
 | false => rfl
 | true =>
   exfalso
   apply hn
   refine ⟨t-44,by omega,e,?_⟩
   rw [show t-44+((span o z).toNat+44) = t+(span o z).toNat by omega]
   exact w

theorem eventual_reading (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    ∃ N : Nat, ∀ t ≥ N, Trigger B t → Reading B t (span o z).toNat := by
 have s := span_ge o hz
 obtain ⟨N,hN⟩ := late g h hz (span o z+100*z+1000) (by omega)
 refine ⟨N,?_⟩
 rintro t ht ⟨ht0,prev,u,v⟩
 obtain ⟨k,hk,a⟩ := hN t ht u
 obtain ⟨l,hl,b⟩ := hN (t+44) (by omega) v
 obtain ⟨⟨r,er,hr⟩,⟨q,eq,hq⟩⟩ := lower g h hz (k:=k) (by omega)
 have e := endpoints o k z
 have start : (t:Int) = first o k z := by
   rcases nearby (d:=44) hz (by omega : (44:Nat)+100*z+1000 ≤ k)
       (by omega : (44:Nat)+100*z+1000 ≤ l) a b (by decide) (by omega) with
          ⟨x,_⟩|⟨x,_⟩|⟨x,_⟩
   · exact x
   · rw [show t-44 = r by omega] at prev
     change flags B r = true at hr
     simp [hr] at prev
   · exact x
 refine ⟨by omega,?_,?_⟩
 · rw [show t+(span o z).toNat = q by omega]; exact hq
 intro j lo hi
 cases hit : flags B j with
 | false => rfl
 | true =>
   obtain ⟨p,hp,c⟩ := hN j (by omega) hit
   have hk' : ((j-t:Nat):Int)+100*z+1000 ≤ k := by omega
   have hp' : ((j-t:Nat):Int)+100*z+1000 ≤ p := by omega
   have := nearby hz hk' hp' a c (by omega) (by omega)
   omega

theorem reads_code (g : Valid B (chart A z)) (h : pass A o) (hz : 10 ≤ z) :
    Decodes B (span o z).toNat := by
 obtain ⟨N,hN⟩ := eventual_reading g h hz
 refine ⟨triggers g h hz,N,?_⟩
 intro t ht trigger d
 have r := hN t ht trigger
 exact ⟨fun a => reading_unique a r,fun e => e.symm ▸ r⟩

theorem decoder (i : Nat) : Decodes (seed (param i)) (code i) := by
 obtain ⟨z,hz,e|e⟩ := phase i
 · have c : code i = (span false z).toNat := by
     unfold param at e
     simp only [code,span,Bool.false_eq_true,if_false]
     split <;> omega
   rw [e,c]
   exact reads_code (even_verified.valid hz) checkEven hz
 · have c : code i = (span true z).toNat := by
     unfold param at e
     simp only [code,span,if_true]
     split <;> omega
   rw [e,c]
   exact reads_code (odd_verified.valid hz) checkOdd hz

theorem identify_from_reading (i : Nat) :
    ∃ N : Nat, ∀ t ≥ N, Trigger (seed (param i)) t →
      (∃ d, Reading (seed (param i)) t d) ∧
      (∀ d, Reading (seed (param i)) t d → decode d = i) := by
 obtain ⟨N,hN⟩ := (decoder i).2
 refine ⟨N,?_⟩
 intro t ht h
 refine ⟨⟨code i,(hN t ht h _).mpr rfl⟩,?_⟩
 intro d a
 rw [(hN t ht h d).mp a,decode_code]

end Ant.Mark
