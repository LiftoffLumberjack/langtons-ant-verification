import OddPrecise
import OddWindowTest
import OddBridge

namespace Earlier.OddTiming
open OddSetup OddPatch
open OddSetup.Branch
set_option maxHeartbeats 4000000

def prediction (b : Branch) (m : Nat) :=
 (clock b).atP (Thirteen.arg m) + delay b m

private theorem from_chart {D : Route} {A : Patch.Rows} {j : Int} {m : Nat}
    (good : verifyRoute D A) (ok : exitOK D.branch D.heading D.mask) (q : onsetTest D A)
    (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (matchTime : valueH j D.T - 104*(blocks D:Int) = delay D.branch m) :
    Exact (xAt D.branch m) (prediction D.branch m) (drift D.branch) := by
 have a := precise good hj hm ok q
 rw [Int.add_sub_assoc,matchTime] at a
 unfold offset at a
 rw [(firstContact D.branch m).1] at a
 exact a

theorem far_exact (b : Branch) (m : Nat) (hm : limit b ≤ m) :
    Exact (xAt b m) (prediction b m) (drift b) := by
 cases b <;> simp only [limit] at hm
 · exact from_chart (D:=P1.D) (A:=P1.rows) P1.pass P1.highway onset1 (j:=(m:Int)) (m:=m) (by omega)
      (by change 0+1*(m:Int)+0*0 = _;omega)
      (by change 72745+660*(m:Int)+0*0-104*32 = 69417+660*(m:Int);omega)
 · exact from_chart (D:=P2.D) (A:=P2.rows) P2.pass P2.highway onset2 (j:=(m:Int)) (m:=m) (by omega)
      (by change 0+1*(m:Int)+0*0 = _;omega)
      (by change 58677+500*(m:Int)+0*0-104*32 = 55349+500*(m:Int);omega)
 · by_cases ev : m%2=0
   · exact from_chart (D:=P3.D) (A:=P3.rows) P3.pass P3.highway onset3 (j:=((m:Int)-40)/2) (m:=m) (by omega)
       (by change 40+2*(((m:Int)-40)/2)+0*0 = _;omega)
       (by change 371117+5424*(((m:Int)-40)/2)+0*0-104*32 = 259309+2712*(m:Int);omega)
   · exact from_chart (D:=P5.D) (A:=P5.rows) P5.pass P5.highway onset5 (j:=((m:Int)-41)/2) (m:=m) (by omega)
       (by change 41+2*(((m:Int)-41)/2)+0*0 = _;omega)
       (by change 373829+5424*(((m:Int)-41)/2)+0*0-104*32 = 259309+2712*(m:Int);omega)
 · exact from_chart (D:=P4.D) (A:=P4.rows) P4.pass P4.highway onset4 (j:=(m:Int)) (m:=m) (by omega)
      (by change 0+1*(m:Int)+0*0 = _;omega)
      (by change 87793+752*(m:Int)+0*0-104*52 = 82385+752*(m:Int);omega)
end Earlier.OddTiming
#print axioms Earlier.OddTiming.far_exact
