import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.NormalMoments

/-! The two Mills bounds used in the finite-SNR localization and curvature proof. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalCdf normalPdf_formula normalPdf_pos integrable_normalPdf integrable_normalPdf_mul
    normal_firstMoment_Iic normal_secondMoment_Iic)

private theorem pdf_neg_eq (t : ℝ) : normalPdf (-t) = normalPdf t := by
  simp only [normalPdf_formula, neg_sq]

private theorem integrable_pdf_first : Integrable (fun x => x * normalPdf x) := by
  simpa only [pow_one] using integrable_normalPdf_mul 1

/-- The upper Mills bound for a positive standard Gaussian margin. -/
theorem normal_tail_le_pdf_div {t : ℝ} (ht : 0 < t) : normalCdf (-t) ≤ normalPdf t / t := by
  have h := setIntegral_mono_on (s := Iic (-t)) (integrable_normalPdf.const_mul t).integrableOn
    integrable_pdf_first.neg.integrableOn measurableSet_Iic (fun x hx => by
      change t * normalPdf x ≤ -(x * normalPdf x)
      have hx' : t ≤ -x := by linarith only [show x ≤ -t from hx]
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right hx' (normalPdf_pos x).le)
  simp only [Pi.neg_apply] at h
  rw [integral_const_mul, integral_neg, normal_firstMoment_Iic, neg_neg, pdf_neg_eq] at h
  change t * normalCdf (-t) ≤ normalPdf t at h
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using h)

/-- The lower Mills bound follows by integrating the square of the excess
from the truncation threshold and substituting the first two tail moments. -/
theorem normal_pdf_mul_div_le_tail (t : ℝ) :
    normalPdf t * (t / (1 + t ^ 2)) ≤ normalCdf (-t) := by
  have h₁ := (integrable_pdf_first.const_mul (-2 * t)).integrableOn (s := Iic (-t))
  have h₂ := (integrable_normalPdf_mul 2).integrableOn (s := Iic (-t))
  have h₀ := (integrable_normalPdf.const_mul (t ^ 2)).integrableOn (s := Iic (-t))
  have h := setIntegral_mono_on h₁ (h₂.add h₀) measurableSet_Iic (fun x _ => by
    change (-2 * t) * (x * normalPdf x) ≤ x ^ 2 * normalPdf x + t ^ 2 * normalPdf x
    nlinarith only [mul_nonneg (sq_nonneg (x + t)) (normalPdf_pos x).le])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, normal_firstMoment_Iic, integral_add h₂ h₀, normal_secondMoment_Iic,
    integral_const_mul, pdf_neg_eq] at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  change (-2 * t) * -normalPdf t ≤
    normalCdf (-t) - (-t) * normalPdf t + t ^ 2 * normalCdf (-t) at h
  nlinarith only [h]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``normal_tail_le_pdf_div, ``normal_pdf_mul_div_le_tail] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
