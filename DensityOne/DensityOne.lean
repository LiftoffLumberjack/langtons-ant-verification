import Complete13
import Complete15
import Proportions

/-!
# Density-one escape for two covering seeds of Langton's ant

The statements below refer to actual infinite walks. No parameters or
hypotheses for the trajectory checks remain. See Report.Conclusion for
the published finite inequalities and the exceptional strips.
-/
namespace Density.One
open Box Highway Result Report

theorem covers : Covers (fromList marks13) ∧ Covers (fromList marks15) :=
  ⟨established13.cover, established15.cover⟩

theorem denominators : ∀ R : Nat, 15 ≤ R →
    E marks13 R = (2*R+1)^2 - 13 ∧ E marks15 R = (2*R+1)^2 - 15 :=
  fun R h => ⟨length13 R h, length15 R h⟩

theorem paper : Conclusion13 ∧ Conclusion15 := ⟨full13, full15⟩

theorem both : DensityOne marks13 ∧ DensityOne marks15 := ⟨density13, density15⟩

theorem rates : Rate marks13 ∧ Rate marks15 := ⟨rateOf13 full13, rateOf15 full15⟩

theorem fromMillion : Million marks13 ∧ Million marks15 :=
  ⟨million rates.1, million rates.2⟩

/-- The two conclusions expanded, so a reviewer can inspect the actual
constants, quantifiers and predicates without unfolding Report.Conclusion. -/
theorem bounds : ∀ R : Nat, 15 ≤ R →
    (12*((R-11)/4)+1 ≤ C marks13 R ∧ C marks13 R ≤ N marks13 R ∧
      16*N marks13 R ≤ 16+100595*R) ∧
    (8*((R-10)/4) ≤ C marks15 R ∧ C marks15 R ≤ N marks15 R ∧
      12*N marks15 R ≤ 12+73103*R) :=
  fun R h => ⟨full13.counts R h, full15.counts R h⟩

theorem strips :
    (∀ z, z ∉ marks13 → Misses marks13 z →
      Residues.minor z.1 z.2 ≤ 928 ∨ Residues.gap z.1 z.2 ≤ 990) ∧
    (∀ z, z ∉ marks15 → Misses marks15 z →
      Residues.minor z.1 z.2 ≤ 1051 ∨ Residues.gap z.1 z.2 ≤ 2234) :=
  ⟨full13.location, full15.location⟩

end Density.One
