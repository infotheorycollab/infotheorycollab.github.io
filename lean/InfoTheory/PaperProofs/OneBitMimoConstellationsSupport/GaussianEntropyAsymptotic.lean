import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolEntropyCurvature
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianTailAsymptotic

/-! The leading term of the conditional Gaussian sign entropy for large receive margins. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter ProbabilityTheory Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalCdf normalCdf_pos normalPdf normalPdf_pos)
open scoped Topology

private theorem binEntropy_isEquivalent_negMulLog :
    binEntropy ~[𝓝[Set.Ioi (0 : ℝ)] 0] negMulLog := by
  have hlog : Tendsto (fun p : ℝ => -log p) (𝓝[Set.Ioi (0 : ℝ)] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hinv : Tendsto (fun p : ℝ => (-log p)⁻¹) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hu : Tendsto (fun p : ℝ => 1 + (-log p)⁻¹) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  apply isEquivalent_of_tendsto_one
  change Tendsto (fun p : ℝ => binEntropy p / negMulLog p) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
    have hpos : 0 < negMulLog p := by
      unfold negMulLog
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp.1) (log_neg hp.1 hp.2)
    apply (le_div_iff₀ hpos).mpr
    rw [one_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    exact le_add_of_nonneg_right (negMulLog_nonneg (sub_nonneg.mpr hp.2.le) (by linarith [hp.1]))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
    have hlogp := log_neg hp.1 hp.2
    have hpos : 0 < negMulLog p := by
      unfold negMulLog
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hp.1) hlogp
    apply (div_le_iff₀ hpos).mpr
    have he : (1 + (-log p)⁻¹) * negMulLog p = negMulLog p + p := by
      calc
        _ = negMulLog p + (-log p)⁻¹ * (p * (-log p)) := by unfold negMulLog; ring
        _ = _ := by rw [mul_left_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hlogp.ne), mul_one]
    rw [he, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h := negMulLog_le_one_sub_self (sub_nonneg.mpr hp.2.le)
    linarith only [h]

/-- The Gaussian sign entropy is asymptotic to half the margin times its density. -/
theorem gaussianConditionalEntropy_isEquivalent_pdf_mul :
    gaussianConditionalEntropy ~[atTop] (fun t : ℝ => t * normalPdf t / 2) := by
  have hplus : Tendsto gaussianPlus atTop (𝓝 1) := tendsto_cdf_atTop (gaussianReal 0 1)
  have hq₀ : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝 0) := by
    simp_rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hplus
  have hq : Tendsto (fun t : ℝ => normalCdf (-t)) atTop (𝓝[Set.Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq₀, Eventually.of_forall fun t => normalCdf_pos (-t)⟩
  have hbin : gaussianConditionalEntropy ~[atTop] (fun t : ℝ => negMulLog (normalCdf (-t))) := by
    change (binEntropy ∘ (fun t : ℝ => normalCdf (-t))) ~[atTop]
      (negMulLog ∘ (fun t : ℝ => normalCdf (-t)))
    exact binEntropy_isEquivalent_negMulLog.comp_tendsto hq
  have hprod : (fun t : ℝ => negMulLog (normalCdf (-t))) ~[atTop]
      (fun t => (normalPdf t / t) * (t ^ 2 / 2)) := by
    have h := normal_tail_isEquivalent_pdf_div.mul normal_tail_neg_log_isEquivalent_sq_div
    have he : ((fun t : ℝ => normalCdf (-t)) * (fun t => -log (normalCdf (-t)))) =ᶠ[atTop]
        (fun t => negMulLog (normalCdf (-t))) :=
      Eventually.of_forall fun _ => by simp only [Pi.mul_apply, negMulLog, mul_neg, neg_mul]
    have hr : ((fun t : ℝ => normalPdf t / t) * (fun t => t ^ 2 / 2)) =ᶠ[atTop]
        (fun t => (normalPdf t / t) * (t ^ 2 / 2)) := Eventually.of_forall fun _ => rfl
    exact (h.congr_left he).congr_right hr
  refine (hbin.trans hprod).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change normalPdf t / t * (t ^ 2 / 2) = t * normalPdf t / 2
  field_simp [ht.ne'] <;> ring

/-- Shifting a large margin by `d/t` changes its sign entropy by the factor `exp(-d)`. -/
theorem gaussianConditionalEntropy_inverse_margin_shift_tendsto (d : ℝ) :
    Tendsto (fun t : ℝ => gaussianConditionalEntropy (t + d / t) / gaussianConditionalEntropy t)
      atTop (𝓝 (exp (-d))) := by
  let S := fun t : ℝ => t + d / t
  let R := fun t : ℝ => gaussianConditionalEntropy t / (t * normalPdf t / 2)
  let E := fun t : ℝ => exp (-(d + d ^ 2 / (2 * t ^ 2)))
  have hne : ∀ᶠ t : ℝ in atTop, t * normalPdf t / 2 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_pos (mul_pos ht (normalPdf_pos t)) (by norm_num)).ne'
  have hR : Tendsto R atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp gaussianConditionalEntropy_isEquivalent_pdf_mul
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun t : ℝ => d / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul d
  have hS : Tendsto S atTop atTop := tendsto_id.atTop_add hd
  have hinvSq : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    hinv.comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hscale : Tendsto (fun t => S t / t) atTop (𝓝 1) := by
    have hh : Tendsto (fun t => 1 + d * (t ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hinvSq.const_mul d)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change 1 + d * (t ^ 2)⁻¹ = (t + d / t) / t
    field_simp [ht.ne'] <;> ring
  have harg : Tendsto (fun t => d + d ^ 2 / (2 * t ^ 2)) atTop (𝓝 d) := by
    have hh : Tendsto (fun t => d + (d ^ 2 / 2) * (t ^ 2)⁻¹) atTop (𝓝 d) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := d)).add
        (hinvSq.const_mul (d ^ 2 / 2))
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    change d + (d ^ 2 / 2) * (t ^ 2)⁻¹ = d + d ^ 2 / (2 * t ^ 2)
    rw [← div_eq_mul_inv, div_div]
  have hE : Tendsto E atTop (𝓝 (exp (-d))) := continuous_exp.continuousAt.tendsto.comp harg.neg
  have hprod : Tendsto (fun t => (R (S t) / R t) * (S t / t) * E t) atTop (𝓝 (exp (-d))) := by
    have h := ((((hR.comp hS).div hR one_ne_zero).mul hscale).mul hE)
    change Tendsto (fun t => (R (S t) / R t) * (S t / t) * E t)
      atTop (𝓝 ((1 / 1 : ℝ) * 1 * exp (-d))) at h
    simpa only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), one_mul] using h
  refine hprod.congr' ?_
  have hs : ∀ᶠ t in atTop, 0 < S t := hS.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs] with t ht hSt
  have hg : gaussianConditionalEntropy t ≠ 0 := by
    have hsum := gaussianPlus_neg t
    simp only [gaussianPlus_eq_normalCdf] at hsum
    exact (binEntropy_pos (normalCdf_pos (-t)) (by linarith only [hsum, normalCdf_pos t])).ne'
  have hpdf : normalPdf (S t) = normalPdf t * E t := normal_pdf_inverse_margin_shift d ht.ne'
  change (gaussianConditionalEntropy (S t) / (S t * normalPdf (S t) / 2)) /
      (gaussianConditionalEntropy t / (t * normalPdf t / 2)) * (S t / t) * E t = _
  rw [hpdf]
  change _ = gaussianConditionalEntropy (S t) / gaussianConditionalEntropy t
  field_simp [ht.ne', hSt.ne', hg, (normalPdf_pos t).ne', show E t ≠ 0 from exp_ne_zero _] <;> ring

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianConditionalEntropy_isEquivalent_pdf_mul,
      ``gaussianConditionalEntropy_inverse_margin_shift_tendsto] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
