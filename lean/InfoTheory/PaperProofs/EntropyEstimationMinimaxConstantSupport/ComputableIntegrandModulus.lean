import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivativeMajorant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Rational frequency modulus for polynomial cosine integrands. -/
open Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rationalPolynomial_computable_cosine_lipschitz {l u : ℚ} (hl : 0 ≤ l) (_hlu : l ≤ u)
    (p : ℚ[X]) (r : ℝ) {x y : ℝ} (hx : x ∈ Icc (l : ℝ) u) (hy : y ∈ Icc (l : ℝ) u) :
    |(p.map (Rat.castHom ℝ)).eval x * cos (x*r) -
      (p.map (Rat.castHom ℝ)).eval y * cos (y*r)| ≤
      ((derivativeCoefficientMajorant p u : ℝ) +
       (polynomialCoefficientMajorant p u : ℝ)*|r|)*|x-y| := by
  let P := p.map (Rat.castHom ℝ)
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hy' : |y| ≤ (u : ℝ) := by rw [abs_of_nonneg (hl'.trans hy.1)]; exact hy.2
  have hp : |P.eval y| ≤ (polynomialCoefficientMajorant p u : ℝ) :=
    norm_rationalPolynomial_eval_le_majorant p hy'
  have hd := rationalPolynomial_computable_lipschitz hl p hx hy
  have hc := Real.abs_cos_sub_cos_le (x*r) (y*r)
  have hc' : |cos (x*r)-cos (y*r)| ≤ |r| * |x-y| := by
    calc
      _ ≤ |x*r-y*r| := hc
      _ = |r| * |x-y| := by rw [← sub_mul, abs_mul]; ring
  have ht := abs_add_le ((P.eval x-P.eval y)*cos (x*r))
    (P.eval y*(cos (x*r)-cos (y*r)))
  rw [abs_mul, abs_mul] at ht
  have hD : 0 ≤ (derivativeCoefficientMajorant p u : ℝ)*|x-y| := (abs_nonneg _).trans hd
  have ha := mul_le_mul hd (abs_cos_le_one (x*r)) (abs_nonneg _) hD
  have hb := mul_le_mul hp hc' (abs_nonneg _) ((abs_nonneg _).trans hp)
  have he : (P.eval x-P.eval y)*cos (x*r)+P.eval y*(cos (x*r)-cos (y*r)) =
      P.eval x*cos (x*r)-P.eval y*cos (y*r) := by ring
  rw [he] at ht
  dsimp [P] at ht
  nlinarith [ha, hb]

run_cmd do
  for declaration in #[``rationalPolynomial_computable_cosine_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
