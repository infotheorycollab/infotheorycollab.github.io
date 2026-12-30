import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaGlobalOptima
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRoundedWitness
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaPublishedCorrections

/-! # Strict separation and published-value comparison at the exact infima -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- The fixed rational tilted witness bounds BSSC sum capacity below the
exact unweighted infimum by the printed gap. -/
theorem bssc_exact_strict_separation :
    Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ certifiedBsscAuxiliaryValue ∧
      certifiedBsscAuxiliaryValue ≤ (3692969459692060 : ℝ) / 10 ^ 16 ∧
      (3692969459692060 : ℝ) / 10 ^ 16 < (3692971966457761 : ℝ) / 10 ^ 16 ∧
      (3692971966457761 : ℝ) / 10 ^ 16 ≤ sInf (Set.range (bsscOneBitFGK 0)) ∧
      (2506765 : ℝ) / 10 ^ 13 ≤ sInf (Set.range (bsscOneBitFGK 0)) - certifiedBsscAuxiliaryValue := by
  have hOp : Problems.BinarySkewSymmetricBc.bsscSumCapacity ≤ certifiedBsscAuxiliaryValue :=
    bsscSumCapacity_le_certified_auxiliary_pair
  have hLower := bssc_FGK_zero_exact_infimum.1.1
  have hUpper := certifiedBsscAuxiliaryValue_le_printed_decimal
  exact ⟨hOp, hUpper, by norm_num, hLower, by linarith only [hUpper, hLower]⟩

/-- The exact infimum brackets also put both reported values strictly below
the corresponding global infima. -/
theorem bssc_reported_values_strictly_below_exact_infima :
    (369316568803963 : ℝ) / 10 ^ 15 < sInf (Set.range bsscOneBitFJ) ∧
      (369296340638082 : ℝ) / 10 ^ 15 < sInf (Set.range (bsscOneBitFGK 0)) := by
  have hJ := bssc_FJ_exact_infimum.1.1
  have hGK := bssc_FGK_zero_exact_infimum.1.1
  exact ⟨by linarith only [hJ], by linarith only [hGK]⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_exact_strict_separation,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_reported_values_strictly_below_exact_infima] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
