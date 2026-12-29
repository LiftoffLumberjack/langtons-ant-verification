import OddSound
import OddPath1
import OddPath2
import OddPath3
import OddPath4
import OddPath5
import OddFinite
import OddBridge
import OddConclusion

/-!
The five route tables prove four infinite progressions. Both residue
classes in the southwest A family have the same contact formula, but
their affine visit tables use stride eight. The finite proofs fill the
range before each table applies. No trajectory assumption is needed.
-/
namespace Earlier.OddSetup
open OddPatch
open Branch
set_option maxHeartbeats 4000000

theorem far (b : Branch) (m : Nat) (hm : limit b ≤ m) :
    Escapes (xAt b m) := by
 cases b <;> simp only [limit] at hm
 · exact ⟨_,OddPatch.sound (D:=P1.D) (A:=P1.rows) P1.pass P1.highway (j:=(m:Int)) (m:=m) (by omega)
     (by change 0+1*(m:Int)+0*0 = _;omega)⟩
 · exact ⟨_,OddPatch.sound (D:=P2.D) (A:=P2.rows) P2.pass P2.highway (j:=(m:Int)) (m:=m) (by omega)
     (by change 0+1*(m:Int)+0*0 = _;omega)⟩
 · by_cases ev : m%2=0
   · exact ⟨_,OddPatch.sound (D:=P3.D) (A:=P3.rows) P3.pass P3.highway (j:=((m:Int)-40)/2) (m:=m) (by omega)
       (by change 40+2*(((m:Int)-40)/2)+0*0 = _;omega)⟩
   · exact ⟨_,OddPatch.sound (D:=P5.D) (A:=P5.rows) P5.pass P5.highway (j:=((m:Int)-41)/2) (m:=m) (by omega)
       (by change 41+2*(((m:Int)-41)/2)+0*0 = _;omega)⟩
 · exact ⟨_,OddPatch.sound (D:=P4.D) (A:=P4.rows) P4.pass P4.highway (j:=(m:Int)) (m:=m) (by omega)
     (by change 0+1*(m:Int)+0*0 = _;omega)⟩

theorem progression (b : Branch) (m : Nat) : Escapes (xAt b m) := by
 rcases Nat.lt_or_ge m (limit b) with h|h
 · exact bridge b m h
 · exact far b m h

theorem odd_escape (x : Int) (hx : x%2 = 1) : Escapes x := by
 by_cases hi : 175 ≤ x
 · let m := ((x-175)/4).toNat
   by_cases a : x%4=3
   · rw [show x=xAt neA m by simp [xAt,anchor,L.atP,Thirteen.arg,m];omega]
     exact progression _ _
   · rw [show x=xAt neB m by simp [xAt,anchor,L.atP,Thirteen.arg,m];omega]
     exact progression _ _
 by_cases lo : x ≤ -255
 · let m := ((-255-x)/4).toNat
   by_cases a : x%4=1
   · rw [show x=xAt swA m by simp [xAt,anchor,L.atP,Thirteen.arg,m];omega]
     exact progression _ _
   · rw [show x=xAt swB m by simp [xAt,anchor,L.atP,Thirteen.arg,m];omega]
     exact progression _ _
 let i := ((x+253)/2).toNat
 rw [show x= -253+2*(i:Int) by unfold i;omega]
 exact finite i (by unfold i;omega)

/-- The complete classification of the 16-mark board on every integer anchor. -/
theorem complete (x : Int) : Combined x := combine odd_escape x

theorem coverage (x : Int) :
    (∀ p : Pt, ∃ t : Nat, (run (Diagonal.atX x) t).p = p) ↔
       x%2=0 ∧ (12 ≤ x ∨ (-24 ≤ x ∧ x ≤ -14) ∨ x = 4) :=
 (complete x).2.2.1

end Earlier.OddSetup
#check Earlier.OddSetup.odd_escape
#check Earlier.OddSetup.coverage
#print axioms Earlier.OddSetup.odd_escape
#print axioms Earlier.OddSetup.complete
