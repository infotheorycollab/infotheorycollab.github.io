import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianMills
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The Gaussian tail equivalent obtained from the two Mills inequalities. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter Real
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalCdf normalCdf_pos normalPdf normalPdf_pos normalPdf_formula)
open scoped Topology

/-- The Gaussian left tail at `-t` is asymptotic to `φ(t)/t` as `t` tends to infinity. -/
theorem normal_tail_isEquivalent_pdf_div :
    (fun t : ℝ => normalCdf (-t)) ~[atTop] (fun t => normalPdf t / t) := by
  have hden : Tendsto (fun t : ℝ => t ^ 2 + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max 1 b)] with t ht
    have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht
    have hbt : b ≤ t := (le_max_right _ _).trans ht
    nlinarith only [hbt, mul_nonneg (show 0 ≤ t by linarith only [ht₁]) (sub_nonneg.mpr ht₁)]
  have hlo : Tendsto (fun t : ℝ => 1 - (t ^ 2 + 1)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hden)
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun t : ℝ => normalCdf (-t) / (normalPdf t / t)) atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos := div_pos (normalPdf_pos t) ht
    apply (le_div_iff₀ hpos).mpr
    calc
      (1 - (t ^ 2 + 1)⁻¹) * (normalPdf t / t) = normalPdf t * (t / (1 + t ^ 2)) := by
        rw [add_comm 1]
        field_simp [ht.ne', show t ^ 2 + 1 ≠ 0 by positivity] <;> ring
      _ ≤ normalCdf (-t) := normal_pdf_mul_div_le_tail t
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_le_iff₀ (div_pos (normalPdf_pos t) ht)).mpr (by simpa using normal_tail_le_pdf_div ht)

/-- The negative logarithm of the Gaussian tail is asymptotic to `t²/2`. -/
theorem normal_tail_neg_log_isEquivalent_sq_div :
    (fun t : ℝ => -log (normalCdf (-t))) ~[atTop] (fun t => t ^ 2 / 2) := by
  let q := fun t : ℝ => normalCdf (-t)
  let f := fun t : ℝ => normalPdf t / t
  let c := log ((sqrt (2 * π))⁻¹)
  have hne : ∀ᶠ t in atTop, f t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_pos (normalPdf_pos t) ht).ne'
  have hratio := (isEquivalent_iff_tendsto_one hne).mp normal_tail_isEquivalent_pdf_div
  have hcorr : Tendsto (fun t => log (q t / f t)) atTop (𝓝 0) := by
    have ht := (continuousAt_log one_ne_zero).tendsto.comp hratio
    change Tendsto (fun t => log (q t / f t)) atTop (𝓝 (log 1)) at ht
    rwa [log_one] at ht
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsquareInv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    hinv.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hlogt : Tendsto (fun t => log t / t ^ 2) atTop (𝓝 0) := by
    have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul hinv
    have h' : Tendsto (fun t => (log t / t) * t⁻¹) atTop (𝓝 0) := by simpa using h
    refine h'.congr' (Eventually.of_forall fun t => ?_)
    change (log t / t) * t⁻¹ = log t / t ^ 2
    rw [← div_eq_mul_inv, div_div, pow_two]
  have hsmall : Tendsto (fun t => log t / t ^ 2 - c / t ^ 2 - log (q t / f t) / t ^ 2)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_self] using
      (hlogt.sub (hsquareInv.const_mul c)).sub (hcorr.mul hsquareInv)
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun t : ℝ => -log (q t) / (t ^ 2 / 2)) atTop (𝓝 1)
  refine (show Tendsto (fun t => 1 + 2 * (log t / t ^ 2 - c / t ^ 2 -
      log (q t / f t) / t ^ 2)) atTop (𝓝 1) from by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hsmall.const_mul 2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hf : 0 < f t := div_pos (normalPdf_pos t) ht
  have hpdf : log (normalPdf t) = c - t ^ 2 / 2 := by
    rw [normalPdf_formula, log_mul (by positivity) (exp_ne_zero _), log_exp]
    unfold c
    ring
  have hlog : log (q t / f t) = log (q t) - log (normalPdf t) + log t := by
    rw [log_div (normalCdf_pos (-t)).ne' hf.ne',
      show f t = normalPdf t / t from rfl, log_div (normalPdf_pos t).ne' ht.ne']
    ring
  rw [hlog, hpdf]
  field_simp [ht.ne'] <;> ring

/-- Exact change in the density under a shift of size `d/t`. -/
theorem normal_pdf_inverse_margin_shift (d : ℝ) {t : ℝ} (ht : t ≠ 0) :
    normalPdf (t + d / t) = normalPdf t * exp (-(d + d ^ 2 / (2 * t ^ 2))) := by
  rw [normalPdf_formula (t + d / t), normalPdf_formula t, mul_assoc, ← exp_add]
  congr 2
  field_simp [ht] <;> ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``normal_tail_isEquivalent_pdf_div, ``normal_tail_neg_log_isEquivalent_sq_div,
      ``normal_pdf_inverse_margin_shift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
