import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineRationalTaylor
import Mathlib.Topology.Algebra.Order.Floor

/-! Convergence of the rational cosine Taylor remainder. -/
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The rational factorial error tends to zero for every fixed rational input. -/
theorem rational_cos_taylor_error_tendsto_zero (z : ℚ) :
    Tendsto (fun n : ℕ => (rationalCosTaylorError z n : ℝ)) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop |(z : ℝ)|).comp
    (tendsto_add_atTop_nat 1)
  simpa [rationalCosTaylorError, Function.comp_def] using h

run_cmd do
  for declaration in #[``rational_cos_taylor_error_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
