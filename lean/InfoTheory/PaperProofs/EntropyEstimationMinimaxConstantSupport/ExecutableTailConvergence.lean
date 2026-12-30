import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailBound

/-! The explicit positive-tail budget goes to zero as its rational cutoff grows. -/
open Filter Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem executable_tail_tendsto_zero (l u : ℚ) (a : List ℚ) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    Tendsto (fun R : ℕ => (executableTailBound l u R a j : ℝ)) atTop (𝓝 0) := by
  let C : ℝ := (((u-l)*polynomialCoefficientMajorant
    (executablePolynomialIteratedDerivative (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) 6)
    (max |l| |u|) : ℚ) : ℝ)
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rcases hj with rfl | rfl
  · have h5 := (h.pow 5).const_mul (C/5)
    simpa [executableTailBound, C, div_eq_mul_inv, inv_pow, mul_comm, mul_left_comm, mul_assoc] using h5
  · have h3 := (h.pow 3).const_mul (C/3)
    simpa [executableTailBound, C, div_eq_mul_inv, inv_pow, mul_comm, mul_left_comm, mul_assoc, show (5 : ℝ) - 2 = 3 by norm_num] using h3

run_cmd do
  for declaration in #[``executable_tail_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
