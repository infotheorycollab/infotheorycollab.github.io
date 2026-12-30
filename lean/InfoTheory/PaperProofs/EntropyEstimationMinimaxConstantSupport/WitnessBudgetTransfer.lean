import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedIntegralComponents
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedDensityBudgets

/-! Weighted approximation transfers budgets from an actual signed witness. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem witness_budget_transfer (ν : SignedMeasure ℝ) (g h : ℝ → ℝ)
    (hgcont : Continuous g) (hhcont : Continuous h)
    (hdensity : (volume : Measure ℝ).withDensityᵥ h = ν)
    (hg : Integrable (fun r => (1+r^2)*|g r|))
    (he : Integrable (fun r => (1+r^2)*|g r-h r|)) :
    (∫ r, |g r|) ≤ ν.totalVariation.real univ + ∫ r, (1+r^2)*|g r-h r| ∧
    (∫ r, r^2*|g r|) ≤ (∫ r, r^2 ∂ν.totalVariation) + ∫ r, (1+r^2)*|g r-h r| := by
  have hh := weighted_reference_integrable g h hhcont hg he
  obtain ⟨hg0,hg2⟩ := weighted_integrable_components g hgcont hg
  obtain ⟨hh0,hh2⟩ := weighted_integrable_components h hhcont hh
  have hhi : Integrable h := by
    apply hh0.mono' hhcont.aestronglyMeasurable
    filter_upwards with r
    simp [Real.norm_eq_abs]
  have ht := weighted_density_budget_transfer g h hg0 hh0 hg2 hh2 he
  have hm := signedDensity_variation_real h hhi
  have hs := signedDensity_secondMoment h hhcont.measurable hhi
  rw [hdensity] at hm hs
  rw [hm, hs]
  exact ht

run_cmd do
  for declaration in #[``witness_budget_transfer] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
