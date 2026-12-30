import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableInversePointCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic

/-! A rational point certificate with executable spectrum and error data. -/
open Real Set Polynomial MeasureTheory
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem executable_inverse_point_certificate {l u r E lo hi : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hlo : 1 ≤ lo)
    (hpil : (lo : ℝ) ≤ π) (hpiu : π ≤ (hi : ℝ))
    (a : List ℚ) {N : ℕ} (hN : 0 < N) (n : ℕ)
    (hE : ∀ i ∈ Finset.range N,
      |(executableSpectrumPolynomial l u (rationalPolynomialOfList a)).eval
        (rationalFrequencyNode l u N i)| *
        rationalCosTaylorError (rationalFrequencyNode l u N i*r) n ≤ E) :
    |computableSpectrumInverse l u (rationalPolynomialOfList a) (r : ℝ) -
      ((computableFrequencyApprox (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n / lo : ℚ) : ℝ)| ≤
      ((computableFrequencyError (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r E N +
        |computableFrequencyApprox (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) l u r N n| * (hi-lo) : ℚ) : ℝ) := by
  rw [executableSpectrumPolynomial_eq] at hE ⊢
  exact computable_inverse_point_certificate hl hlu hlo hpil hpiu _ hN n hE

run_cmd do
  for declaration in #[``executable_inverse_point_certificate] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
