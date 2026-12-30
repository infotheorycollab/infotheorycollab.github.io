import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePointEnclosure
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineTaylorConvergence

/-! Fixed-grid Taylor errors vanish with the truncation order. -/
open Filter Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finiteCosineSampleError_tendsto_zero (p : ℚ[X]) (l u r : ℚ) (N : ℕ) :
    Tendsto (fun n : ℕ => (finiteCosineSampleError p l u r N n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range N,
      ((|p.eval (rationalFrequencyNode l u N i)| : ℚ) : ℝ) *
        (rationalCosTaylorError (rationalFrequencyNode l u N i*r) n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range N) (fun i _ =>
        (rational_cos_taylor_error_tendsto_zero (rationalFrequencyNode l u N i*r)).const_mul
          ((|p.eval (rationalFrequencyNode l u N i)| : ℚ) : ℝ)))
  simpa [finiteCosineSampleError] using h

run_cmd do
  for declaration in #[``finiteCosineSampleError_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
