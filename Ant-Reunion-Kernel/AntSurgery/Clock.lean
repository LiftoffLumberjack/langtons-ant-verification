module

public import AntSurgery.Records

/-!
# An order-preserving matching, one translated lap at a time
Theorems by Codex. The results are forward, backward and in_order. No
assumption about the turn word of a passage is used. It is the overlapping
translations which prevent two matched departure clocks passing each other.
-/

public section
namespace AntSurgery.CleanZone
open AntSurgery.CutProof
open AntSurgery.Walk
set_option autoImplicit false
set_option maxHeartbeats 0

@[expose] def Centre (a : World) (t : Nat) (s : Int) : Prop :=
  ∃ i j, i+104 ≤ t ∧ t+104<j ∧ Passage a s i j

variable {a : World} {s d w : Int} {t u x y : Nat}

theorem endpoint (m : World) (q : Int) (n : Nat) (cross : Crosses m q n) :
   (val (run n m).pos = q-1 ∧ val (run (n+1) m).pos = q) ∨
   (val (run n m).pos = q ∧ val (run (n+1) m).pos = q-1) := by
   unfold Crosses at cross
   have h:=pos_succ m n
   rw [h] at cross ⊢
   have fourDirections (d : Fin 4) : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
   rcases fourDirections ((run (n+1) m).dir) with e|e|e|e <;>
      rw [e] at cross ⊢ <;>simp [plus,val,unit] at cross ⊢ <;>omega

theorem jump (p : Centre a t s) {i : Nat} (lo : t≤i+104) (hi : i≤t) :
   (run (i+104) a).pos=plus (run i a).pos (2*s,2*s) ∧ (run (i+104) a).dir=(run i a).dir := by
   obtain ⟨l,r,h,g,period⟩:=p
   exact period i (by omega) (by omega)

/-- The earlier departure belongs to both ranges of valid translations. -/
theorem common (p : Centre a t s) (q : Centre a u d) (lt : t≤u) (close : u≤t+104) :
    s=d := by
   have seen:=(jump p (i:=t) (by omega) (by omega)).1.symm.trans (jump q close lt).1
   have comp:=congrArg Prod.fst seen
   simp only [plus] at comp
   omega

/-- Two moves are compared only at the two original cuts. -/
@[expose] def Link (a : World) (w : Int) (t u : Nat) : Prop :=
    Crosses a w t ∧ Crosses a (w+4) u ∧ mark a t=mark a u ∧
    ((Centre a t 1 ∧ Centre a u 1 ∧ u=t+104) ∨
     (Centre a t (-1) ∧ Centre a u (-1) ∧ t=u+104))

@[expose] def SoundBand (a : World) (w : Int) := ∀ c, w-1≤c → c≤w+4 → Clean a c

private theorem both_centres {i : Nat}
    (p : Clean a (val (run i a).pos)) (q : Clean a (val (run (i+1) a).pos)) :
    ∃ b : Int, (b=1 ∨ b= -1) ∧ Centre a i b ∧ Centre a (i+1) b := by
   obtain ⟨b,sign,h⟩:=p i rfl
   obtain ⟨d,_,g⟩:=q (i+1) rfl
   have e:=common (s:=b) (d:=d) (t:=i) (u:=i+1) h g (by omega) (by omega)
   exact ⟨b,sign,h,e.symm ▸ g⟩

private theorem nearby (band : SoundBand a w) (i : Nat)
    (floor : w-1≤val (run i a).pos) (top : val (run i a).pos≤w+4)
    (p : Centre a u s) (l : i≤u+104) (h : u≤i+104) : Centre a i s := by
    obtain ⟨z,_,other⟩:=band _ floor top i rfl
    by_cases c : i≤u
    · have eq := common (s:=z) (t:=i) other p c h
      rw [←eq];exact other
    · have eq := common p (d:=z) (u:=i) other (by omega) l
      rw [eq];exact other

private theorem transfer (p : Centre a t s) (q : Centre a (t+1) s)
    (cross : Crosses a w t) :
    Crosses a (w+4*s) (t+104) ∧ mark a t=mark a (t+104) := by
   have now := jump p (i:=t) (by omega) (by omega)
   have later := jump q (i:=t+1) (by omega) (by omega)
   rw [show t+1+104=t+104+1 by omega] at later
   constructor
   · unfold Crosses at cross ⊢
     rw [now.1,later.1]
     simp only [val,plus] at cross ⊢; omega
   · rw [mark,mark,now.1,later.2]
     apply Prod.ext <;>simp only [plus] <;>omega

private theorem backwards (p : Centre a t s) (q : Centre a (t+1) s)
    (cross : Crosses a w t) :
    ∃ j, t=j+104 ∧ Crosses a (w-4*s) j ∧ mark a t=mark a j := by
   have early:=p
   obtain ⟨i,r,hi,_⟩:=early
   let j:=t-104
   have stamp : t=j+104:=by unfold j;omega
   have f:=jump (a:=a) (s:=s) (t:=t) p (i:=j) (by omega) (by omega)
   have g:=jump q (i:=j+1) (by omega) (by omega)
   rw [show j+1+104=t+1 by omega] at g
   rw [← stamp] at f
   refine ⟨j,stamp,?_,?_⟩
   · unfold Crosses at cross ⊢
     rw [f.1,g.1] at cross
     simp only [val,plus] at cross ⊢; omega
   · rw [mark,mark,f.1,g.2]
     apply Prod.ext <;>simp only [plus] <;>omega

theorem forward (band : SoundBand a w) (h : Crosses a w t) :
    ∃ u, Link a w t u := by
   have ends:=endpoint a w t h
   obtain ⟨s,sign,p,q⟩:=both_centres (a:=a) (i:=t) (band _ (by omega) (by omega)) (band _ (by omega) (by omega))
   rcases sign with rfl|rfl
   · obtain ⟨g,e⟩:=transfer p q h
     rw [show w+4*1=w+4 by omega] at g
     have hw:=endpoint _ _ _ g
     exact ⟨_,h,g,e,Or.inl ⟨p,nearby band _ (by omega) (by omega) p (by omega) (by omega),rfl⟩⟩
   · obtain ⟨j,b,g,e⟩:=backwards p q h
     rw [show w-4*(-1)=w+4 by omega] at g
     have hw:=endpoint _ _ _ g
     exact ⟨j,h,g,e,Or.inr ⟨p,nearby band _ (by omega) (by omega) p (by omega) (by omega),b⟩⟩

theorem backward (band : SoundBand a w) (h : Crosses a (w+4) u) :
    ∃ t, Link a w t u := by
   have ends:=endpoint a _ u h
   obtain ⟨s,sign,p,q⟩:=both_centres (a:=a) (i:=u) (band _ (by omega) (by omega)) (band _ (by omega) (by omega))
   rcases sign with rfl|rfl
   · obtain ⟨j,b,g,e⟩:=backwards p q h
     rw [show w+4-4*1=w by omega] at g
     have hw:=endpoint _ _ _ g
     exact ⟨j,g,h,e.symm,Or.inl ⟨nearby band _ (by omega) (by omega) p (by omega) (by omega),p,b⟩⟩
   · obtain ⟨g,e⟩:=transfer p q h
     rw [show w+4+4*(-1)=w by omega] at g
     have hw:=endpoint _ _ _ g
     exact ⟨_,g,h,e.symm,Or.inr ⟨nearby band _ (by omega) (by omega) p (by omega) (by omega),p,rfl⟩⟩

/-- The extra observation is needed at separations of 105 to 208. The
backward mate y lies in the same band, and overlaps the earlier passage. -/
theorem in_order (one : Link a w t u) (two : Link a w x y) :
    t<x ↔ u<y := by
   rcases one.2.2.2 with ⟨pa,qa,ea⟩|⟨pa,qa,ea⟩ <;>
     rcases two.2.2.2 with ⟨pb,qb,eb⟩|⟨pb,qb,eb⟩
   · omega
   · have separate : x<t ∨ t+208<x := by
       apply Classical.byContradiction
       intro impossible
       by_cases far : x≤t+104
       · have e:=common pa pb (by omega) far;omega
       · have e:=common pa qb (by omega) (by omega);omega
     omega
   · have separate : t<x ∨ x+208<t := by
        apply Classical.byContradiction
        intro impossible
        by_cases far : t≤x+104
        · have e:=common pb pa (by omega) far;omega
        · have e:=common pb qa (by omega) (by omega);omega
     omega
   · omega

end AntSurgery.CleanZone
