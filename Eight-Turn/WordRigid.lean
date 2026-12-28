import WordTimes
namespace Ant.Mark
set_option maxHeartbeats 2500000

def flags (B : Board) (t : Nat) := matchesAt B t letters

/-- The greatest recurring separation between any two starts of the word.
    Other occurrences may lie between the chosen pair. -/
def code (i : Nat) := (if i % 2 = 0 then 88 else 196) + 32*(i/2)

theorem code_injective {i j : Nat} (e : code i = code j) : i = j := by
 unfold code at e
 split at e <;> split at e <;> omega

variable {B C : Board} {a b m n : Nat}

theorem rec_transfer (h : ∀ t, flags B (a+t) = flags C (b+t)) (r : Recurrent B m) :
    Recurrent C m := by
 intro N
 obtain ⟨u,hu,w,v⟩ := r (a+N)
 let k := u-a
 have he : a+k = u := by unfold k; omega
 refine ⟨b+k,by unfold k; omega,?_,?_⟩
 · change flags C (b+k) = true
   rw [← h,he]; exact w
 · change flags C (b+k+m) = true
   rw [Nat.add_assoc,← h,← Nat.add_assoc,he]; exact v

theorem code_eq (g : Largest B m) (g' : Largest C n)
    (h : ∀ t, flags B (a+t) = flags C (b+t)) : m = n :=
 Nat.le_antisymm (g'.2 _ (rec_transfer h g.1))
    (g.2 _ (rec_transfer (a:=b) (b:=a) (fun t => (h t).symm) g'.1))

theorem no_later_copy (g : Largest B m)
    (h : ∀ t, flags B (a+t) = flags B (b+t)) : b ≤ a := by
 by_cases e : b ≤ a
 · exact e
 have r : Recurrent B (m+(b-a)) := by
   intro N
   obtain ⟨u,hu,w,v⟩ := g.1 (a+N)
   refine ⟨u,by omega,w,?_⟩
   have d := h (u+m-a)
   rw [show a+(u+m-a) = u+m by omega,
       show b+(u+m-a) = u+(m+(b-a)) by omega] at d
   exact d.symm.trans v
 have := g.2 _ r
 omega

theorem same_cut (g : Largest B m)
    (h : ∀ t, flags B (a+t) = flags B (b+t)) : a = b :=
 Nat.le_antisymm (no_later_copy g (a:=b) (b:=a) fun t => (h t).symm)
    (no_later_copy g h)

theorem flags_of_turns (h : Same B C a b) (t : Nat) :
    flags B (a+t) = flags C (b+t) := by
 suffices ∀ bs, matchesAt B (a+t) bs = matchesAt C (b+t) bs from this letters
 intro bs
 induction bs generalizing t with
 | nil => rfl
 | cons v l ih =>
    rw [matchesAt,matchesAt,h t,Nat.add_assoc,Nat.add_assoc,ih]

end Ant.Mark
