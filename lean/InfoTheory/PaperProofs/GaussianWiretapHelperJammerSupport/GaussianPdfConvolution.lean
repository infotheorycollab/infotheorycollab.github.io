import Mathlib.Probability.Distributions.Gaussian.Real
import Lean.Util.CollectAxioms

/-! Pointwise Gaussian density normalization for all outputs of the likelihood tests. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

private theorem log_gaussianPDFReal (m y v : ℝ) (hv : 0 < v) :
    Real.log (gaussianPDFReal m v.toNNReal y) =
      -Real.log (2 * Real.pi * v) / 2 - (y - m) ^ 2 / (2 * v) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ hv.le,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Completing the square factors the Gaussian two-variable density in the reverse order. -/
theorem gaussian_pdf_product_reverse {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (x y : ℝ) :
    gaussianPDFReal 0 p.toNNReal x * gaussianPDFReal x s.toNNReal y =
      gaussianPDFReal 0 (p + s).toNNReal y * gaussianPDFReal (p * y / (p + s)) (p * s / (p + s)).toNNReal x := by
  have hT : 0 < p + s := by positivity
  have hV : 0 < p * s / (p + s) := by positivity
  have hp' := gaussianPDFReal_pos 0 p.toNNReal x (Real.toNNReal_pos.mpr hp).ne'
  have hs' := gaussianPDFReal_pos x s.toNNReal y (Real.toNNReal_pos.mpr hs).ne'
  have hT' := gaussianPDFReal_pos 0 (p + s).toNNReal y (Real.toNNReal_pos.mpr hT).ne'
  have hV' := gaussianPDFReal_pos (p * y / (p + s)) (p * s / (p + s)).toNNReal x (Real.toNNReal_pos.mpr hV).ne'
  suffices h : Real.log (gaussianPDFReal 0 p.toNNReal x * gaussianPDFReal x s.toNNReal y) =
      Real.log (gaussianPDFReal 0 (p + s).toNNReal y *
        gaussianPDFReal (p * y / (p + s)) (p * s / (p + s)).toNNReal x) by
    simpa only [Real.exp_log (mul_pos hp' hs'), Real.exp_log (mul_pos hT' hV')]
      using congrArg Real.exp h
  rw [Real.log_mul hp'.ne' hs'.ne', Real.log_mul hT'.ne' hV'.ne',
    log_gaussianPDFReal _ _ _ hp, log_gaussianPDFReal _ _ _ hs,
    log_gaussianPDFReal _ _ _ hT, log_gaussianPDFReal _ _ _ hV]
  have hConstant : Real.log (2 * Real.pi * p) + Real.log (2 * Real.pi * s) =
      Real.log (2 * Real.pi * (p + s)) + Real.log (2 * Real.pi * (p * s / (p + s))) := by
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hT.ne'] <;> ring
  have hQuad : x ^ 2 / (2 * p) + (y - x) ^ 2 / (2 * s) =
      y ^ 2 / (2 * (p + s)) + (x - p * y / (p + s)) ^ 2 / (2 * (p * s / (p + s))) := by
    field_simp [hp.ne', hs.ne', hT.ne']
    ring
  simp only [sub_zero]
  linarith only [hConstant, hQuad]

/-- The Gaussian convolution identity holds at each output, including with a
deterministic summand. This yields pointwise normalization of the likelihood ratios. -/
theorem lintegral_gaussian_pdf_convolution {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (y : ℝ) :
    (∫⁻ x, gaussianPDF x s.toNNReal y ∂gaussianReal 0 p.toNNReal) = gaussianPDF 0 (p + s).toNNReal y := by
  rcases hp.eq_or_lt with hp₀ | hp
  · subst p
    simp [gaussianReal_zero_var]
  have hMeas : Measurable (fun x : ℝ => gaussianPDF x s.toNNReal y) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hp).ne',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hMeas]
  have he (x : ℝ) : gaussianPDF 0 p.toNNReal x * gaussianPDF x s.toNNReal y =
      gaussianPDF 0 (p + s).toNNReal y * gaussianPDF (p * y / (p + s)) (p * s / (p + s)).toNNReal x := by
    simp only [gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussian_pdf_product_reverse hp hs]
  simp only [Pi.mul_apply, he]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
    lintegral_gaussianPDF_eq_one _ (Real.toNNReal_pos.mpr (by positivity)).ne', mul_one]

open Lean in
run_cmd do
  for decl in [``gaussian_pdf_product_reverse, ``lintegral_gaussian_pdf_convolution] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
