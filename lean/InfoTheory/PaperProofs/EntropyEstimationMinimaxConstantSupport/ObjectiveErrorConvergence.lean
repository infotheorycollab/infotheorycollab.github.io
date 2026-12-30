import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveRationalEnclosure

/-! Objective quadrature error vanishes with the grid size. -/
open Filter Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem objective_rational_error_tendsto_zero (p : ℚ[X]) (l u : ℚ) :
    Tendsto (fun N : ℕ => (objectiveRationalError p l u N : ℝ)) atTop (𝓝 0) := by
  let K : ℝ := (((derivativeCoefficientMajorant p u + polynomialCoefficientMajorant p u*3*u^2)*(u-l)^2 : ℚ) : ℝ)
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  simpa [objectiveRationalError, K, div_eq_mul_inv] using h

run_cmd do
  for declaration in #[``objective_rational_error_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
