import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePolynomialDerivative
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalTailCertificate

/-! Executable rational upper bounds on inverse-spectrum tails. -/
open MeasureTheory Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executableTailBound (l u R : ℚ) (a : List ℚ) (j : ℕ) : ℚ :=
  (u-l)*polynomialCoefficientMajorant
    (executablePolynomialIteratedDerivative (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) 6)
    (max |l| |u|) / ((5-(j : ℚ))*R^(5-j))

theorem executable_tail_bound {l u R : ℚ} (hlu : l ≤ u) (hR : 0 < R)
    (a : List ℚ) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    (∫ r in Ioi (R : ℝ), r^j*|computableSpectrumInverse l u (rationalPolynomialOfList a) r|) ≤
      (executableTailBound l u R a j : ℝ) := by
  simpa only [executableTailBound, executablePolynomialIteratedDerivative_eq,
    executableSpectrumPolynomial_eq] using
    computableSpectrumInverse_rational_tail hlu hR (rationalPolynomialOfList a) j hj

run_cmd do
  for declaration in #[``executableTailBound, ``executable_tail_bound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
