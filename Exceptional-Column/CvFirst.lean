-- SPDX-License-Identifier: MIT
import CvCore
import CvSync

namespace Earlier.Column

def FirstAlignment (y z : Int) (u v : Nat) : Prop :=
  Aligned y z u v ∧ ∀ s t, Aligned y z s t → ∃ k : Nat, s = u+k ∧ t = v+k

namespace Sync

/-- A positive period in the observed positions contradicts finite visit counts. -/
theorem noDelay {y : Int} (finite : VisitBounds y) (u d : Nat) (hd : 0 < d)
    (same : Aligned y y u (u+d)) : False := by
 let p := (run (board y) u).p
 obtain ⟨k,_,_,T,stable⟩ := finite.1 p
 have returns (i : Nat) : (run (board y) (u+i*d)).p = p := by
   induction i with
   | zero => simp [p]
   | succ i ih =>
     have eq := congrArg Prod.fst (same (i*d))
     change (run (board y) (u+i*d)).p = (run (board y) (u+d+i*d)).p at eq
     rw [show u + i.succ*d = u+d+i*d by rw [Nat.succ_mul];omega,←eq,ih]
 have lo : T ≤ u+T*d := by
   have := Nat.mul_le_mul_left T hd
   omega
 have later := stable (u+T*d+1) (by omega)
 change (run (board y) (u+T*d)).hits p +
     (if (run (board y) (u+T*d)).p = p then 1 else 0) = k at later
 rw [stable _ lo,if_pos (returns T)] at later
 omega

theorem unique {y : Int} {u v : Nat} (finite : VisitBounds y) (same : Aligned y y u v) :
    u=v := by
 rcases Nat.lt_trichotomy u v with lt|eq|gt
 · exact False.elim (noDelay finite u (v-u) (by omega) (by rwa [show u+(v-u)=v by omega]))
 · exact eq
 · exact False.elim (noDelay finite v (u-v) (by omega)
     (by rw [show v+(u-v)=u by omega]; exact fun i => (same i).symm))

theorem first {y z : Int} {u v : Nat} (finite : VisitBounds z)
    (good : Aligned y z (u+1) (v+1))
    (prev : observe y u ≠ observe z v) : FirstAlignment y z (u+1) (v+1) := by
 refine ⟨good,?_⟩
 intro s t other
 have offset : v+1+s = t+(u+1) := by
   apply unique finite
   intro i
   rw [Nat.add_assoc, Nat.add_assoc t (u+1), ←good (s+i), ←other (u+1+i)]
   rw [show u+1+(s+i)=s+(u+1+i) by omega]
 have bound : u<s := by
   apply Classical.byContradiction; intro h
   have hg := other (u-s)
   rw [show s+(u-s)=u by omega,show t+(u-s)=v by omega] at hg
   exact prev hg
 exact ⟨s-(u+1),by omega,by omega⟩

end Sync
end Earlier.Column
