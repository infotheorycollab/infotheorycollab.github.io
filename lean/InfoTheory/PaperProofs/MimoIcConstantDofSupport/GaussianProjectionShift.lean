import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionShiftDPI
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianShiftKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianReferenceBounds
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
/-- Gaussian-noise specialization of the projection entropy comparison. -/
theorem gaussian_projected_shift_entropy {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {d r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hv : v ≠ 0)
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hpush : (vectorGaussian (0 : Fin d → ℝ) v).map L = vectorGaussian (0 : Fin r → ℝ) v)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin d → ℝ) v)) b))
    (hTp : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin r → ℝ) v)) (fun γ => L (b γ)))) :
    let T := conditionalTranslate (μ.prod (vectorGaussian (0 : Fin d → ℝ) v)) b
    let U := conditionalTranslate (μ.prod (vectorGaussian (0 : Fin r → ℝ) v)) (fun γ => L (b γ))
    canonicalDensityEntropy volume U.snd + canonicalDensityEntropy volume (vectorGaussian (0 : Fin d → ℝ) v) ≤
      canonicalDensityEntropy volume T.snd + canonicalDensityEntropy volume (vectorGaussian (0 : Fin r → ℝ) v) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have h := projected_independent_shift_entropy μ (vectorGaussian (0 : Fin d → ℝ) v) b hb L
    (varianceGaussian_coordinate_sq_integrable v) hT (vectorGaussian_standard_kl_ne_top v hv)
    (conditionalTranslate_gaussian_kl_ne_top μ v hv b hb hT)
    (by rw [hpush]; exact varianceGaussian_coordinate_sq_integrable v)
    (by rw [hpush]; exact hTp)
    (by rw [hpush]; exact vectorGaussian_standard_kl_ne_top v hv)
    (by rw [hpush]; exact conditionalTranslate_gaussian_kl_ne_top μ v hv (fun γ => L (b γ)) (hL.comp hb) hTp)
  simpa only [hpush] using h
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_projected_shift_entropy).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_projected_shift_entropy depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
