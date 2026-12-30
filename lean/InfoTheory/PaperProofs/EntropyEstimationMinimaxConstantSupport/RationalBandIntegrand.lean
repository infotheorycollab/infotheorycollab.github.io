import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineRationalTaylor
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum

/-! Rational point certificates for the frequency-band integrand. -/
open Real Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Every rational frequency sample of a rational polynomial spectrum times
cosine has an exact rational approximation and an explicit rational error. -/
theorem rational_polynomial_cosine_sample (p : ℚ[X]) (s r : ℚ) (n : ℕ) :
    |(p.map (Rat.castHom ℝ)).eval (s : ℝ)*cos ((s : ℝ)*(r : ℝ)) -
      ((p.eval s * rationalCosTaylor (s*r) n : ℚ) : ℝ)| ≤
      ((|p.eval s| * rationalCosTaylorError (s*r) n : ℚ) : ℝ) := by
  have h := rational_cos_taylor_certificate (s*r) n
  have he : (p.map (Rat.castHom ℝ)).eval (s : ℝ) = ((p.eval s : ℚ) : ℝ) := by
    exact Polynomial.eval_map_apply (p := p) (Rat.castHom ℝ) s
  rw [he]
  push_cast
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

run_cmd do
  for declaration in #[``rational_polynomial_cosine_sample] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
