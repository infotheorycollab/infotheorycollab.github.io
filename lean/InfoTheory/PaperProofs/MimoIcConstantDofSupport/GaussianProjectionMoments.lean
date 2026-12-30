import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianProjectionSignal
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveMappedMoments
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveGeneralTranslateMoments
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
/-- Uniform projection comparison with all output moments derived from the input moments. -/
theorem gaussian_projection_of_finite_moments {n d r : ℕ}
    (μ : Measure (Fin (n*d) → ℝ)) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hv : v ≠ 0)
    (L : (Fin (n*d) → ℝ) →ₗ[ℝ] (Fin (n*r) → ℝ))
    (hpush : (vectorGaussian (0 : Fin (n*d) → ℝ) v).map L = vectorGaussian (0 : Fin (n*r) → ℝ) v)
    (hm : ∀ i, Integrable (fun x => (x i)^2) μ)
    (hk : klDiv (μ.map L) (vectorGaussian (0 : Fin (n*r) → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy volume (μ.map L) ≤
      canonicalDensityEntropy volume (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*d) → ℝ) v)) id).snd +
      (n : ℝ) * ((r : ℝ)*(Real.log (2*Real.pi)/2 + (v : ℝ)/2) -
        (d : ℝ)*(-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hp := linearMap_mapped_sq_moments μ L hm
  have hT := conditionalTranslate_gaussian_moments μ v (LinearMap.id : (Fin (n*d) → ℝ) →ₗ[ℝ] _) hm
  have hTp := conditionalTranslate_gaussian_moments μ v L hm
  have hr := conditionalTranslate_linear_moments (vectorGaussian (0 : Fin (n*r) → ℝ) v) (μ.map L)
    (LinearMap.id : (Fin (n*r) → ℝ) →ₗ[ℝ] _) (varianceGaussian_coordinate_sq_integrable v) hp
  exact gaussian_projected_signal_uniform μ v hv id measurable_id L hpush hT hTp hp hk hr
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_projection_of_finite_moments).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_projection_of_finite_moments depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
