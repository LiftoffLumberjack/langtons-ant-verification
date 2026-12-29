import OddPeriodic
namespace Earlier.OddPatch
open Density.Highway (HighwayFrom)
open Patch (Rows)
open OddTiming (Exact)

theorem precise {D : Route} {A : Rows} {j : Int} {m : Nat}
    (good : verifyRoute D A) (hj : 3 ≤ j) (hm : valueH j D.u = m)
    (ok : exitOK D.branch D.heading D.mask) (q : onsetTest D A) :
    Exact (idx D m) ((offset D m:Int)+valueH j D.T-104*(blocks D:Int)) (drift D.branch) := by
 have ge := lower q hj
 have eq : ((offset D m:Int)+valueH j D.T-104*(blocks D:Int)).toNat = onset D j m := by
   unfold onset endpoint;omega
 have e : onset D j m-1+1 = onset D j m := by unfold onset endpoint;omega
 have sw := tailShift good hj hm ok q
 refine ⟨by omega,by rw [eq];exact sw,?_⟩
 intro T
 have h : HighwayFrom (OddTiming.initial (idx D m)) (onset D j m-1+1) := by
    rw [e]
    exact ⟨drift D.branch,sw⟩
 have diff := mismatch_before good hj hm ok q
 have ev := OddTiming.onset_of_mismatch h (by rw [← OddTiming.translateRead,← OddTiming.translateRead];exact diff) T
 rw [e,← eq] at ev
 simp only [Int.toNat_le] at ev
 exact ev

end Earlier.OddPatch
#print axioms Earlier.OddPatch.precise
