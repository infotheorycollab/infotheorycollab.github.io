import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiRationalBounds
import Mathlib.Analysis.Real.Pi.Bounds


/-! Rational normalization of an interval certificate for an integral. -/
open Real
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem reciprocal_pi_interval {lo hi : ℚ} (hlo : (1 : ℚ) ≤ lo)
    (hl : (lo : ℝ) ≤ π) (hu : π ≤ (hi : ℝ)) :
    |1/π - 1/(lo : ℝ)| ≤ ((hi-lo : ℚ) : ℝ) := by
  have hlo' : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hp : 0 < (lo : ℝ) := by linarith
  have hle : 1/π ≤ 1/(lo : ℝ) := one_div_le_one_div_of_le hp hl
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have he : -(1/π - 1/(lo : ℝ)) = (π-(lo : ℝ))/((lo : ℝ)*π) := by field_simp; ring
  rw [he]
  have hn : 0 ≤ π-(lo : ℝ) := sub_nonneg.mpr hl
  have hd : 1 ≤ (lo : ℝ)*π := by nlinarith [Real.pi_gt_three]
  have hb := div_le_self hn hd
  push_cast
  linarith

/-- A rational approximation to an integral and one to `1/π` combine to
certify the normalized integral. -/
theorem normalized_integral_sample_error {I A q e δ : ℝ}
    (hI : |I-A| ≤ e) (hq : |1/π-q| ≤ δ) :
    |I/π-A*q| ≤ e+|A| * δ := by
  have hp : 1 ≤ π := by linarith [Real.pi_gt_three]
  have h1 : 0 ≤ 1/π := by positivity
  have h2 : 1/π ≤ 1 := by simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have htri := abs_add_le ((I-A)*(1/π)) (A*(1/π-q))
  have he : (I-A)*(1/π)+A*(1/π-q) = I/π-A*q := by ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg h1] at htri
  have ha := mul_le_mul hI h2 h1 ((abs_nonneg _).trans hI)
  have hb := mul_le_mul_of_nonneg_left hq (abs_nonneg A)
  nlinarith

run_cmd do
  for declaration in #[``reciprocal_pi_interval, ``normalized_integral_sample_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
