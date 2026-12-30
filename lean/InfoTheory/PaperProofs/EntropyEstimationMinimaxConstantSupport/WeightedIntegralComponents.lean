import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedReferenceIntegrability

/-! The two budget integrals are finite whenever the weighted norm is finite. -/
open MeasureTheory Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem weighted_integrable_components (h : ℝ → ℝ) (hh : Continuous h)
    (hi : Integrable (fun r => (1+r^2)*|h r|)) :
    Integrable (fun r => |h r|) ∧ Integrable (fun r => r^2*|h r|) := by
  constructor
  · apply hi.mono' (by fun_prop)
    filter_upwards with r
    simp only [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg r, abs_nonneg (h r), mul_nonneg (sq_nonneg r) (abs_nonneg (h r))]
  · apply hi.mono' (by fun_prop)
    filter_upwards with r
    simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg r) (abs_nonneg _))]
    nlinarith [abs_nonneg (h r)]

run_cmd do
  for declaration in #[``weighted_integrable_components] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
