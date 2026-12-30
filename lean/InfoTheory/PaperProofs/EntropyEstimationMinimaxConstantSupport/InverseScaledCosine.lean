import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineFourierNormalization
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Explicit 2π normalization for the inverse transform of a scaled spectrum. -/
open MeasureTheory Real
open scoped FourierTransform
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

set_option maxHeartbeats 1200000

/-- The real part of the inverse Fourier transform of the scaled spectrum is
its full-line inverse cosine integral with the exact factor `1/(2π)`. -/
theorem inverse_scaled_spectrum_real (φ : ℝ → ℝ)
    (hi : Integrable (fun x : ℝ => φ ((2*π)*x))) (r : ℝ) :
    (𝓕⁻ (fun x : ℝ => (φ ((2*π)*x) : ℂ)) r).re =
      (∫ s : ℝ, φ s * cos (s*r)) / (2*π) := by
  have hfreq : (-2*π*r)/(2*π) = -r := by
    field_simp
  have h := real_fourier_re_eq_cosine (fun x : ℝ => φ ((2*π)*x)) hi (-2*π*r)
  rw [hfreq, ← Real.fourierInv_eq_fourier_neg] at h
  have hcos : (∫ x : ℝ, φ ((2*π)*x)*cos ((-2*π*r)*x)) =
      ∫ x : ℝ, φ ((2*π)*x)*cos (((2*π)*x)*r) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [show (-2*π*r)*x = -(((2*π)*x)*r) by ring, cos_neg]
  rw [hcos] at h
  have hs : (∫ x : ℝ, φ ((2*π)*x)*cos (((2*π)*x)*r)) =
      |(2*π : ℝ)⁻¹| * (∫ s : ℝ, φ s*cos (s*r)) := by
    simpa only [smul_eq_mul] using
      (Measure.integral_comp_mul_left (fun s : ℝ => φ s*cos (s*r)) (2*π))
  rw [show |(2*π : ℝ)⁻¹| = (2*π : ℝ)⁻¹ by rw [abs_of_pos (by positivity)]] at hs
  rw [hs] at h
  calc
    _ = (2*π)⁻¹ * (∫ s : ℝ, φ s*cos (s*r)) := h
    _ = _ := by ring

run_cmd do
  for declaration in #[``inverse_scaled_spectrum_real] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
