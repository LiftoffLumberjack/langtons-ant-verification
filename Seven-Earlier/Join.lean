import Bridge
import Connection
namespace Earlier.Mark

theorem matches_eq (B : Board) (t : Nat) (s : List Bool) :
    matchesAt B t s = Ant.Mark.matchesAt B t s := by
 induction s generalizing t with
 | nil => rfl
 | cons b bs ih => rw [matchesAt,Ant.Mark.matchesAt,ih,read_eq,run_eq,Ant.readAt]

theorem flags_eq (j t : Nat) :
    flag j t = Ant.Mark.flags (Ant.seed (Ant.param j)) t := by
 unfold flag Ant.Mark.flags
 rw [seed_eq,matches_eq]
 rfl

theorem table_eq (o : Bool) (k z : Int) :
    Ant.Mark.times o k z = (published o z).map (value k) := by
 cases o <;> simp [Ant.Mark.times,Ant.Mark.time,published,value] <;> omega

theorem apart (i : Int) (hi : i ∈ indices) (j a b : Nat) :
    ¬ agrees i j a b := by
 obtain ⟨z,o,hz,_,N,hN⟩ := Ant.Mark.family_schedule j
 apply different hi hz (o:=o)
 refine ⟨N,?_⟩
 intro t ht he
 rw [flags_eq] at he
 obtain ⟨k,hk,hm⟩ := (hN t ht).mp he
 rw [table_eq] at hm
 exact ⟨k,by omega,hm⟩

def domain (i : Int) := i ∈ indices ∨ 0 ≤ i
theorem combined (i j : Int) (hi : domain i) (hj : domain j) (a b : Nat)
    (h : agrees i j a b) : i=j ∧ a=b := by
 rcases hi with hi|hi <;> rcases hj with hj|hj
 · exact rigid i j hi hj a b h
 · exact (apart i hi j.toNat a b (by simpa [Int.toNat_of_nonneg hj] using h)).elim
 · have e : agrees j i b a := fun t => (h t).symm
   exact (apart j hj i.toNat b a (by simpa [Int.toNat_of_nonneg hi] using e)).elim
 · have e := Ant.Mark.rigid_flags i.toNat j.toNat a b (by
     intro t
     rw [← flags_eq,← flags_eq,Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]
     exact h t)
   omega
end Earlier.Mark
#print Earlier.Mark.domain
#check Earlier.Mark.apart
#check Earlier.Mark.combined
#print axioms Earlier.Mark.combined
