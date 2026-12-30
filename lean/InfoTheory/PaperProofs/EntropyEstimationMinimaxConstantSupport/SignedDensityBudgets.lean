import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RealDensityPairing
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Exact variation budgets for signed measures with real densities. -/
open Filter MeasureTheory Real Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Total variation mass of a signed real density is its absolute integral. -/
theorem signedDensity_variation_real (g : ℝ → ℝ) (hi : Integrable g) :
    (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)).real univ =
      ∫ r, |g r| := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hi,
    measureReal_def, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg (fun r => norm_nonneg (g r)))]
  simp only [Real.norm_eq_abs]

/-- The squared-radius moment of the total variation is the weighted absolute
density integral, using Mathlib's integral convention in all cases. -/
theorem signedDensity_secondMoment (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g) :
    (∫ r : ℝ, r^2 ∂SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g)) =
      ∫ r : ℝ, r^2*|g r| := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hi,
    integral_withDensity_eq_integral_toReal_smul hg.eNorm
      (Filter.Eventually.of_forall fun _ => by simp)]
  simp only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul, mul_comm]

run_cmd do
  for declaration in #[``signedDensity_variation_real, ``signedDensity_secondMoment] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
