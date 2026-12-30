import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedIntegrability
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedDensityBudgets

/-! Integrability of the candidate's moment against its variation. -/
open MeasureTheory Real Set Filter Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem candidate_secondMoment_integrable {l u : ℚ} (hlu : l ≤ u) (q : ℚ[X]) :
    Integrable (fun r : ℝ => r^2)
      (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ (computableSpectrumInverse l u q))) := by
  let g := computableSpectrumInverse l u q
  have hi : Integrable g := computableSpectrumInverse_integrable hlu q
  have hc : Continuous g := by
    change Continuous (bandInverse (l : ℝ) (u : ℝ)
      (fun s => ((computableSpectrumPolynomial l u q).map (Rat.castHom ℝ)).eval s))
    exact bandInverse_continuous _ _ _ (Polynomial.continuous _)
  have h2 : Integrable (fun x : ℝ => x^2*|g x|) := by
    have h := (computableSpectrumInverse_weighted_integrable hlu q).sub hi.abs
    convert h using 1; ext x; simp only [Pi.sub_apply]; ring
  change Integrable (fun r : ℝ => r^2) (SignedMeasure.totalVariation ((volume : Measure ℝ).withDensityᵥ g))
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hi]
  apply (integrable_withDensity_iff_integrable_smul' hc.measurable.eNorm
    (Filter.Eventually.of_forall fun _ => by simp)).2
  simpa only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul, mul_comm] using h2

run_cmd do
  for declaration in #[``candidate_secondMoment_integrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
