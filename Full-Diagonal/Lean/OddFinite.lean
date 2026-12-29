import OddCandidates
namespace Earlier.OddSetup
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem finite_check : middlePass candidates = true := by native_decide
theorem finite : ∀ i : Nat, i < 214 → Escapes (-253+2*(i:Int)) :=
  prepared_middle finite_check
end Earlier.OddSetup
#print axioms Earlier.OddSetup.finite
#check Earlier.OddSetup.finite
