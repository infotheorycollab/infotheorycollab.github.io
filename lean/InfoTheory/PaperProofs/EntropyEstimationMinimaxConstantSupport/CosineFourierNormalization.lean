import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Normalization bridge between real cosine integrals and Mathlib Fourier transforms. -/

open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The real part of Mathlib's Fourier transform at `s / (2π)` is the
ordinary cosine transform at angular frequency `s`. -/
theorem real_fourier_re_eq_cosine (g : ℝ → ℝ) (hg : Integrable g) (s : ℝ) :
    (𝓕 (fun r : ℝ => (g r : ℂ)) (s / (2 * π))).re =
      ∫ r, g r * cos (s * r) := by
  let G : ℝ → ℂ := fun r => (g r : ℂ)
  have hG : Integrable G := hg.ofReal
  have hi : Integrable (fun r : ℝ =>
      Complex.exp (((-2 * π * inner ℝ r (s / (2 * π)) : ℝ) : ℂ) * Complex.I) • G r) :=
    by
      have hi := (Real.fourierIntegral_convergent_iff (μ := volume) (f := G) (s / (2 * π))).2 hG
      simpa [Real.fourierChar_apply, Circle.smul_def, mul_neg, neg_mul] using hi
  change Integrable (fun r : ℝ => Complex.exp (((-2 * π * inner ℝ r (s / (2 * π)) : ℝ) : ℂ) * Complex.I) • (g r : ℂ)) at hi
  rw [Real.fourier_eq']
  change RCLike.re (∫ r : ℝ, Complex.exp (((-2 * π * inner ℝ r (s / (2 * π)) : ℝ) : ℂ) * Complex.I) • (g r : ℂ)) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with r
  have he : -2 * π * inner ℝ r (s / (2 * π)) = -(s*r) := by
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp
    <;> ring
  rw [he]
  change (Complex.exp ((↑(-(s*r)) : ℂ) * Complex.I) * (g r : ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]

/-- The inverse Fourier transform of a real even integrable function is real. -/
theorem inverse_fourier_even_real (f : ℝ → ℝ) (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) (r : ℝ) :
    (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).im = 0 := by
  have hF : Integrable (fun x : ℝ => (f x : ℂ)) := hf.ofReal
  have hi : Integrable (fun x : ℝ =>
      Complex.exp (((-2 * π * inner ℝ x (-r) : ℝ) : ℂ) * Complex.I) • (f x : ℂ)) := by
    have ht := (Real.fourierIntegral_convergent_iff (μ := volume)
      (f := fun x : ℝ => (f x : ℂ)) (-r)).2 hF
    simpa [Real.fourierChar_apply, Circle.smul_def, mul_neg, neg_mul] using ht
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq']
  change RCLike.im (∫ x : ℝ, Complex.exp (((-2 * π * inner ℝ x (-r) : ℝ) : ℂ) * Complex.I) • (f x : ℂ)) = 0
  rw [← integral_im hi]
  let g : ℝ → ℝ := fun x =>
      RCLike.im (Complex.exp (((-2 * π * inner ℝ x (-r) : ℝ) : ℂ) * Complex.I) • (f x : ℂ))
  have hodd (x : ℝ) : g (-x) = -g x := by
    have hm : -2 * π * inner ℝ (-x) (-r) = -(-2 * π * inner ℝ x (-r)) := by
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    change (Complex.exp (((-2 * π * inner ℝ (-x) (-r) : ℝ) : ℂ) * Complex.I) *
      (f (-x) : ℂ)).im = -(Complex.exp (((-2 * π * inner ℝ x (-r) : ℝ) : ℂ) * Complex.I) *
      (f x : ℂ)).im
    rw [hm, heven, Complex.mul_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul]
  have hh := integral_neg_eq_self g volume
  simp_rw [hodd, integral_neg] at hh
  linarith

/-- Fourier inversion recovers the angular cosine transform of the real
inverse density. The explicit hypotheses isolate the properties to be checked
for a particular spectrum and avoid assuming a priori that it has a density. -/
theorem inverse_fourier_real_cosine (F : ℝ → ℂ) (hF : Continuous F)
    (hFi : Integrable F) (hFourier : Integrable (𝓕 F))
    (hInv : Integrable (𝓕⁻ F)) (hreal : ∀ r, (𝓕⁻ F r).im = 0) (s : ℝ) :
    (∫ r : ℝ, (𝓕⁻ F r).re * cos (s*r)) = (F (s/(2*π))).re := by
  let g : ℝ → ℝ := fun r => (𝓕⁻ F r).re
  have hg : Integrable g := Complex.reCLM.integrable_comp hInv
  have he : (fun r : ℝ => (g r : ℂ)) = 𝓕⁻ F := by
    funext r
    apply Complex.ext
    · simp [g]
    · simpa using (hreal r).symm
  rw [← real_fourier_re_eq_cosine g hg s, he, hF.fourier_fourierInv_eq hFi hFourier]


/-- For real even spectra, inversion recovers the cosine transform without
an independent real-valuedness assumption on the inverse. -/
theorem inverse_even_real_cosine (f : ℝ → ℝ) (hf : Continuous f)
    (hfi : Integrable f) (heven : ∀ x, f (-x) = f x)
    (hFourier : Integrable (𝓕 (fun x : ℝ => (f x : ℂ))))
    (hInv : Integrable (𝓕⁻ (fun x : ℝ => (f x : ℂ)))) (s : ℝ) :
    (∫ r : ℝ, (𝓕⁻ (fun x : ℝ => (f x : ℂ)) r).re * cos (s*r)) =
      f (s/(2*π)) := by
  simpa only [Complex.ofReal_re] using
    inverse_fourier_real_cosine (fun x : ℝ => (f x : ℂ))
      (Complex.continuous_ofReal.comp hf) hfi.ofReal hFourier hInv
      (inverse_fourier_even_real f hfi heven) s

run_cmd do
  for declaration in #[``real_fourier_re_eq_cosine, ``inverse_fourier_even_real, ``inverse_fourier_real_cosine, ``inverse_even_real_cosine] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
