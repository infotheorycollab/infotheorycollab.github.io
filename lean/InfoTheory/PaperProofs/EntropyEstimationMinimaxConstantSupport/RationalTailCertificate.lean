import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational outward bounds for candidate variation and moment tails. -/
open MeasureTheory Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The positive-tail estimates for orders zero and two have explicit rational
upper bounds, obtained by replacing `1/π` with the valid upper bound one. -/
theorem computableSpectrumInverse_rational_tail {l u R : ℚ} (hlu : l ≤ u) (hR : 0 < R)
    (q : ℚ[X]) (j : ℕ) (hj : j = 0 ∨ j = 2) :
    (∫ r in Ioi (R : ℝ), r^j*|computableSpectrumInverse l u q r|) ≤
      (((u-l)*polynomialCoefficientMajorant ((derivative^[6]) (computableSpectrumPolynomial l u q))
        (max |l| |u|) / ((5-(j : ℚ))*R^(5-j)) : ℚ) : ℝ) := by
  let K : ℚ := polynomialCoefficientMajorant ((derivative^[6]) (computableSpectrumPolynomial l u q))
    (max |l| |u|)
  have hK : 0 ≤ K := by
    unfold K polynomialCoefficientMajorant Polynomial.sum
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg ((abs_nonneg l).trans (le_max_left _ _)) _))
  have hK' : 0 ≤ (K : ℝ) := by exact_mod_cast hK
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hA : 0 ≤ ((u : ℝ)-l)*(K : ℝ) := mul_nonneg (sub_nonneg.mpr hlu') hK'
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hD : 0 ≤ ((5 : ℝ)-(j : ℝ))*(R : ℝ)^(5-j) := by
    rcases hj with rfl | rfl <;> positivity
  have hbound := (computableSpectrumInverse_tail hlu q hR' j hj).2
  have hscale : ((u : ℝ)-l)*(K : ℝ)/π ≤ ((u : ℝ)-l)*(K : ℝ) := div_le_self hA hpi
  have h := hbound.trans (div_le_div_of_nonneg_right hscale hD)
  simpa only [K, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat] using h

run_cmd do
  for declaration in #[``computableSpectrumInverse_rational_tail] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
