import Mathlib.Analysis.Real.Pi.Bounds
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandInverseLipschitz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum

/-! Rational spatial modulus for lower-certificate quadrature. -/
open MeasureTheory Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A rational, coefficient-computable global Lipschitz constant for the
inverse transform of a rational polynomial band on nonnegative endpoints. -/
theorem computableSpectrumInverse_rational_modulus {l u : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (q : ℚ[X]) (r t : ℝ) :
    |computableSpectrumInverse l u q r - computableSpectrumInverse l u q t| ≤
      (((u-l) * polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u * u : ℚ) : ℝ) * |r-t| := by
  let p := computableSpectrumPolynomial l u q
  let M : ℝ := (polynomialCoefficientMajorant p u : ℝ)
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : 0 ≤ (u : ℝ) := hl'.trans hlu'
  have hM : 0 ≤ M := by
    have h := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
    exact (abs_nonneg _).trans h
  have hradius (s : ℝ) (hs : s ∈ Icc (l : ℝ) u) : |s| ≤ (u : ℝ) := by
    rw [abs_of_nonneg (hl'.trans hs.1)]
    exact hs.2
  have hbound (s : ℝ) (hs : s ∈ Icc (l : ℝ) u) :
      |(p.map (Rat.castHom ℝ)).eval s| ≤ M :=
    norm_rationalPolynomial_eval_le_majorant p (hradius s hs)
  have h := bandInverse_lipschitz_bound hlu' hM hu' _
    ((p.map (Rat.castHom ℝ)).continuous) hbound hradius r t
  have hc : 0 ≤ ((u : ℝ)-l)*M*u := by positivity
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hscale : ((u : ℝ)-l)*M*u/π ≤ ((u : ℝ)-l)*M*u := div_le_self hc hpi
  have h' := h.trans (mul_le_mul_of_nonneg_right hscale (abs_nonneg (r-t)))
  simpa only [p, M, bandInverse, computableSpectrumInverse, Rat.cast_mul, Rat.cast_sub] using h'

run_cmd do
  for declaration in #[``computableSpectrumInverse_rational_modulus] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
