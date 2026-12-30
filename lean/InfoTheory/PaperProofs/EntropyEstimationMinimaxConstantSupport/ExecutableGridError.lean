import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetCertificate

/-! The rational spatial quadrature remainders vanish on a fixed cutoff. -/
open Filter Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executableGridError (l u R : ℚ) (a : List ℚ) (N j : ℕ) : ℚ :=
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let K := (u-l)*polynomialCoefficientMajorant p u*u
  let G := (u-l)*polynomialCoefficientMajorant p u
  if j = 0 then K*R^2/N else (R^2*K+2*R*G)*R^2/N

theorem executable_grid_error_tendsto_zero (l u R : ℚ) (a : List ℚ) (j : ℕ) :
    Tendsto (fun N : ℕ => (executableGridError l u R a N j : ℝ)) atTop (𝓝 0) := by
  by_cases hj : j = 0
  · let C : ℝ := ((((u-l)*polynomialCoefficientMajorant
        (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) u*u)*R^2 : ℚ) : ℝ)
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simpa [executableGridError, C, hj, div_eq_mul_inv] using h
  · let C : ℝ := (((R^2*((u-l)*polynomialCoefficientMajorant
        (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) u*u)+
        2*R*((u-l)*polynomialCoefficientMajorant
        (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) u))*R^2 : ℚ) : ℝ)
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simpa [executableGridError, C, hj, div_eq_mul_inv] using h

run_cmd do
  for declaration in #[``executableGridError, ``executable_grid_error_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
