module

public import AntSurgery.Clock

/-!
# Lemma 4.1. Prefixes of ordered crossing lists
Proof by Codex. There is no cutoff at which we require both lists to be
complete. Compare at matched pairs of clocks. A finite list has a last
clock, and on an infinite list either side eventually supplies any requested
number of entries.
-/

public section
namespace AntSurgery.CleanZone
open AntSurgery.CutProof
open AntSurgery.Walk
set_option autoImplicit false
set_option maxHeartbeats 0

variable {a : World} {w : Int} {n m t u : Nat}

@[expose] def Synchronous (a : World) (w : Int) (n m : Nat) :=
   ∀ i j, Link a w i j → (i<n ↔ j<m)

theorem stops_between (a : World) (w : Int) (t n : Nat)
    (bound : t≤n) (quiet : ∀ x,t≤x → x<n → ¬Crosses a w x) :
    crossings a w n=crossings a w t := by
   induction n with
   | zero => rw [Nat.eq_zero_of_le_zero bound]
   | succ n ih =>
     by_cases h : t=n+1
     · rw [h]
     · have nx : ¬ Crosses a w n:=quiet _ (by omega) (by omega)
       rw [more_marks]
       simp only [nx,↓reduceIte,List.append_nil]
       exact ih (by omega) (fun x l r=>quiet x l (by omega))

theorem common_record (band : SoundBand a w) (sync : Synchronous a w n m) :
    crossings a w n=crossings a (w+4) m := by
   induction n generalizing m with
   | zero =>
       have empty : crossings a (w+4) m=crossings a (w+4) 0 := by
          refine stops_between _ _ _ _ (by omega) ?_
          intro x _ h on
          obtain ⟨i,p⟩:=backward band on
          have low:=(sync _ _ p).mpr h
          omega
       rw [empty];rfl
   | succ n ih =>
       by_cases on : Crosses a w n
       · obtain ⟨j,h⟩:=forward band on
         have small:=(sync n j h).mp (by omega)
         have both : Synchronous a w n j := fun _ _ g=>in_order g h
         have quiet : crossings a (w+4) m=crossings a (w+4) (j+1) := by
            refine stops_between _ _ _ _ (by omega) ?_
            intro x l r hit
            obtain ⟨i,c⟩:=backward band hit
            have hi:=(sync i x c).mpr r
            have lo:=(in_order h c).mpr (by omega)
            omega
         have high:=h.2.1
         have desc:=h.2.2.1
         rw [quiet,more_marks,more_marks,ih both,desc]
         simp [on,high]
       · have prev : Synchronous a w n m := by
            intro i j h
            have ne : i≠n:=fun e=>on (e ▸ h.1)
            exact Iff.trans (by omega : i<n ↔ i<n+1) (sync _ _ h)
         rw [more_marks,ih prev]
         simp [on]

theorem through (band : SoundBand a w) (p : Link a w t u) :
    crossings a w (t+1)=crossings a (w+4) (u+1) := by
   apply common_record band
   intro i j h
   have e:=in_order p h
   omega

/-- A useful finite version when the end of the observation lies outside
both cuts and no relevant event is close enough to straddle that end. -/
theorem clear_front (band : SoundBand a w)
    (guard : ∀ v, n≤v → v<n+104 → ¬Crosses a w v ∧ ¬Crosses a (w+4) v) :
    crossings a w n=crossings a (w+4) n := by
   apply common_record band
   intro i j p
   obtain ⟨lo,hi,_,either⟩:=p
   rcases either with ⟨_,_,e⟩|⟨_,_,e⟩
   · exact ⟨fun h=>by
       apply Classical.byContradiction;intro late
       exact (guard j (by omega) (by omega)).2 hi,fun _=>by omega⟩
   · exact ⟨fun _=>by omega,fun h=>by
       apply Classical.byContradiction;intro late
       exact (guard i (by omega) (by omega)).1 lo⟩

theorem suffix (a : World) (w : Int) (n m : Nat) (after : n≤m) :
    ∃ ys,crossings a w m=crossings a w n ++ ys := by
   induction m with
   | zero =>
      have hn : n=0:=by omega
      rw [hn];exact ⟨[],by simp⟩
   | succ m ih =>
      by_cases last : n=m+1
      · rw [last];exact ⟨[],by simp⟩
      obtain ⟨ys,same⟩:=ih (by omega)
      rw [more_marks,same,List.append_assoc]
      exact ⟨_,rfl⟩

theorem frozen (a : World) (w : Int) (n : Nat) (m : Nat) (after : n≤m)
    (full : t≤(crossings a w n).length) :
    (crossings a w m).take t=(crossings a w n).take t := by
   obtain ⟨extra,h⟩:=suffix a w n m after
   rw [h]
   exact List.take_append_of_le_length full

theorem many (a : World) (w : Int)
    (more : ∀ n : Nat, ∃ t,n≤t ∧ Crosses a w t) (m : Nat) :
    ∃ i, Crosses a w i ∧ m≤(crossings a w (i+1)).length := by
   induction m with
   | zero =>
      obtain ⟨i,_,h⟩:=more 0
      exact ⟨i,h,by omega⟩
   | succ m ih =>
      obtain ⟨i,_,long⟩:=ih
      obtain ⟨j,after,yes⟩:=more (i+1)
      obtain ⟨xs,added⟩:=suffix a w _ _ after
      refine ⟨j,yes,?_⟩
      rw [more_marks,added]
      simp [yes];omega

theorem eventual (band : SoundBand a w) (m : Nat) :
    ∃ N, ∀ n, N≤n →
       (crossings a w n).take m=(crossings a (w+4) n).take m := by
   by_cases always : ∀ n : Nat,∃ i,n≤i ∧ Crosses a w i
   · obtain ⟨t,here,enough⟩:=many a w always m
     obtain ⟨u,links⟩:=forward band here
     have equal:=through band links
     refine ⟨t+u+1,?_⟩
     intro n late
     have other:=enough
     rw [equal] at other
     rw [frozen a w (t+1) n (by omega) enough,
         frozen a (w+4) (u+1) n (by omega) other,equal]
   · have cap : ∃ n : Nat, ∀ i,n≤i → ¬Crosses a w i := by
        apply Classical.byContradiction
        intro no
        apply always
        intro n
        apply Classical.byContradiction
        intro none
        exact no ⟨n,fun i hi on=>none ⟨i,hi,on⟩⟩
     obtain ⟨j,last⟩:=cap
     refine ⟨j+104,?_⟩
     intro n late
     have both : Synchronous a w n n := by
        intro i l p
        have before : i<j:=by
          apply Classical.byContradiction
          intro impossible
          exact last i (by omega) p.1
        rcases p.2.2.2 with ⟨_,_,e⟩|⟨_,_,e⟩ <;>omega
     rw [common_record band both]

theorem along (a : World) (w : Int) (k : Nat)
    (h : ∀ c, w - 1 ≤ c → c ≤ w + 4 * k → Clean a c) (m : Nat) :
    ∃ N, ∀ n, N ≤ n →
      (crossings a w n).take m = (crossings a (w + 4 * k) n).take m := by
   induction k with
   | zero => exact ⟨0,fun _ _=>by simp⟩
   | succ k ih =>
      have ends : w+4*((↑(k+1:Nat)):Int)=w+4*k+4 := by omega
      obtain ⟨M,lo⟩:=ih (fun c l r=>h c l (by omega))
      have band : SoundBand a (w+4*k):=fun c l r=>h c (by omega) (by omega)
      obtain ⟨N,hi⟩:=eventual band m
      refine ⟨M+N,?_⟩
      intro n hn
      rw [ends,lo n (by omega),hi n (by omega)]

end AntSurgery.CleanZone

namespace AntSurgery
theorem clean (S : List Square) (w : Int) (k : Nat)
    (h : ∀ c, w - 1 ≤ c → c ≤ w + 4 * k → Clean (start S) c) (m : Nat) :
    ∃ N, ∀ n, N ≤ n →
      (crossings (start S) w n).take m = (crossings (start S) (w + 4 * k) n).take m :=
   CleanZone.along (start S) w k h m
end AntSurgery
