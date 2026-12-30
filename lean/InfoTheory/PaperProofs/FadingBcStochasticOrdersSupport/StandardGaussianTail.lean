import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Gaussian tail bounds used in the tail-spike information limit. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The standard real Gaussian survival probability, with the closed tail. -/
noncomputable def standardGaussianTail (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Ici x)

private theorem standard_gaussian_pdf_set (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num), ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

/-- The upper tail bound holds at every real threshold. -/
theorem standard_gaussian_tail_upper (x : ℝ) :
    standardGaussianTail x ≤ Real.exp (-(max x 0)^2/2) := by
  by_cases hx : 0 ≤ x
  · have h := measure_ge_le_exp_mul_mgf (X := fun z : ℝ => z) (μ := gaussianReal 0 1)
      x hx (integrable_exp_mul_gaussianReal x)
    rw [mgf_fun_id_gaussianReal] at h
    change standardGaussianTail x ≤ _ at h
    rw [max_eq_left hx]
    refine h.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
    ring
  · rw [max_eq_right (le_of_not_ge hx)]
    have h := measureReal_mono (μ := gaussianReal 0 1) (subset_univ (Ici x))
    simpa [standardGaussianTail, probReal_univ] using h

private theorem standard_pdf_decreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h := pow_le_pow_left₀ hx hxy 2
  linarith

/-- Integrating on the first interval of length 1/(x+1) gives the
manuscript's lower bound with its exact constant. -/
theorem standard_gaussian_tail_lower {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(3:ℝ)/2) / (Real.sqrt (2*Real.pi)*(x+1)) * Real.exp (-x^2/2) ≤
      standardGaussianTail x := by
  let r : ℝ := 1/(x+1)
  let a := x+r
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity : 0 < x+1)).2 (by linarith)
  have hxa : x ≤ a := le_add_of_nonneg_right hr₀.le
  have hh : (∫ _ in Icc x a, gaussianPDFReal 0 1 a) ≤
      ∫ y in Icc x a, gaussianPDFReal 0 1 y := by
    refine integral_mono_ae (integrable_const _) (integrable_gaussianPDFReal _ _).integrableOn ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    exact standard_pdf_decreasing (hx.trans hy.1) hy.2
  have hprob : (gaussianReal 0 1).real (Icc x a) ≤ standardGaussianTail x :=
    measureReal_mono Icc_subset_Ici_self
  rw [standard_gaussian_pdf_set] at hprob
  have hmass : (∫ _ in Icc x a, gaussianPDFReal 0 1 a) = r * gaussianPDFReal 0 1 a := by
    rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxa)]
    simp only [a, add_sub_cancel_left, smul_eq_mul]
  have hxr : x*r ≤ 1 := by
    rw [show r = 1/(x+1) from rfl, ← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hsq : a^2/2 ≤ x^2/2 + 3/2 := by
    dsimp [a]
    have hs := pow_le_pow_left₀ hr₀.le hr₁ 2
    nlinarith only [hxr,hs]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc
    _ = (r * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(x^2/2+3/2)) := by
      rw [show -(x^2/2+3/2) = -(3:ℝ)/2 + -x^2/2 by ring, Real.exp_add]
      unfold r
      field_simp [hsqrt.ne', show x+1 ≠ 0 by positivity] <;> ring
    _ ≤ r * gaussianPDFReal 0 1 a := by
      simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      positivity
    _ = _ := hmass.symm
    _ ≤ _ := hh.trans hprob

open Lean in
run_cmd do
  for result in #[``standard_gaussian_tail_upper, ``standard_gaussian_tail_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
