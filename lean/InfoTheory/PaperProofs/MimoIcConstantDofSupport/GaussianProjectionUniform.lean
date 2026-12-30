import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianProjectionShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEntropyCeiling
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
/-- Uniform per-time entropy cost for projecting a Gaussian-smoothed signal. -/
theorem gaussian_projected_shift_uniform {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {n d r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hv : v ≠ 0)
    (b : Γ → Fin (n*d) → ℝ) (hb : Measurable b)
    (L : (Fin (n*d) → ℝ) →ₗ[ℝ] (Fin (n*r) → ℝ))
    (hpush : (vectorGaussian (0 : Fin (n*d) → ℝ) v).map L = vectorGaussian (0 : Fin (n*r) → ℝ) v)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*d) → ℝ) v)) b))
    (hTp : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) (fun γ => L (b γ)))) :
    canonicalDensityEntropy volume (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*r) → ℝ) v)) (fun γ => L (b γ))).snd ≤
      canonicalDensityEntropy volume (conditionalTranslate (μ.prod (vectorGaussian (0 : Fin (n*d) → ℝ) v)) b).snd +
      (n : ℝ) * ((r : ℝ)*(Real.log (2*Real.pi)/2 + (v : ℝ)/2) -
        (d : ℝ)*(-Real.log ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))) := by
  have h := gaussian_projected_shift_entropy μ v hv b hb L hpush hT hTp
  have hl := vectorGaussian_entropy_floor (d := n*d) v hv
  have hu := vectorGaussian_entropy_ceiling (d := n*r) v hv
  push_cast at hl hu
  nlinarith
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_projected_shift_uniform).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_projected_shift_uniform depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
