import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedDensityTransfer

/-! Integrable weighted error transfers integrability to a continuous reference. -/
open MeasureTheory Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem weighted_reference_integrable (g h : ℝ → ℝ) (hh : Continuous h)
    (hg : Integrable (fun r => (1+r^2)*|g r|))
    (he : Integrable (fun r => (1+r^2)*|g r-h r|)) :
    Integrable (fun r => (1+r^2)*|h r|) := by
  apply (hg.add he).mono' (by fun_prop)
  filter_upwards with r
  have ht : |h r| ≤ |g r|+|g r-h r| := by
    have htri := abs_add_le (g r) (h r-g r)
    rw [add_sub_cancel] at htri
    simpa only [abs_sub_comm] using htri
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+r^2 by positivity)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1+r^2)*|h r| by positivity)]
  nlinarith

run_cmd do
  for declaration in #[``weighted_reference_integrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
