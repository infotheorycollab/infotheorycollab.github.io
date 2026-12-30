import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorProductMoments
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorPowerCoordinates
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 300000

/-- Actual vector Gaussian MMSE is no larger than the paper's no-intercept
linear-estimator risk, for arbitrary finite-power inputs and all nonnegative
SNR. No centering or coordinate independence of the input is required. -/
theorem blockGainMMSE_le_optimalRawRisk {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : Integrable blockPower μ) (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hpow : (∫ x, blockPower x ∂μ) = n*v) :
    blockGainMMSE μ t ≤ ENNReal.ofReal (n * (v/(1+t*v))) := by
  obtain ⟨hx,hn,hcross,hX,hN,hXN⟩ :=
    blockGaussianProduct_rawMoments μ (fun i => blockPower_coordinate_integrable μ hμ i) v hpow
  exact blockGainMMSE_le_rawMomentRisk μ v t hv ht hx hn hcross hX hN hXN

open Lean in
run_cmd do
  for decl in #[``blockGainMMSE_le_optimalRawRisk] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
