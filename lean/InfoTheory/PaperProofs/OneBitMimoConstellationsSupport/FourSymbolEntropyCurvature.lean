import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolScalarBounds
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSecondDerivative

/-! A uniform Gaussian sign-entropy curvature bound on the large-margin region. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalCdf normalCdf_pos
  normalPdf normalPdf_pos normalPdf_formula hasDerivAt_normalCdf)

/-- Conditional sign entropy at a Gaussian margin. -/
noncomputable def gaussianConditionalEntropy (t : ℝ) : ℝ := binEntropy (normalCdf (-t))

private theorem gaussianCdf_complement (t : ℝ) : normalCdf (-t) = 1 - normalCdf t := by
  simpa only [gaussianPlus_eq_normalCdf] using gaussianPlus_neg t

private theorem strictMono_normalCdf_proof : StrictMono normalCdf := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_normalCdf t).deriv]
  exact normalPdf_pos t

theorem gaussianConditionalEntropy_nonneg (t : ℝ) : 0 ≤ gaussianConditionalEntropy t := by
  unfold gaussianConditionalEntropy
  apply binEntropy_nonneg (normalCdf_pos _).le
  linarith only [gaussianCdf_complement t, normalCdf_pos t]

theorem antitoneOn_gaussianConditionalEntropy : AntitoneOn gaussianConditionalEntropy (Ici 0) := by
  intro u hu v hv huv
  have hzero : normalCdf 0 = (2 : ℝ)⁻¹ := by
    have h := gaussianCdf_complement 0
    rw [neg_zero] at h
    linarith only [h]
  have hmem {t : ℝ} (ht : 0 ≤ t) : normalCdf (-t) ∈ Icc 0 2⁻¹ := by
    refine ⟨(normalCdf_pos _).le, ?_⟩
    rw [← hzero]
    exact strictMono_normalCdf_proof.monotone (neg_nonpos.mpr ht)
  exact binEntropy_strictMonoOn.monotoneOn (hmem hv) (hmem hu)
    (strictMono_normalCdf_proof.monotone (neg_le_neg huv))

theorem gaussianConditionalEntropy_abs (t : ℝ) :
    gaussianConditionalEntropy |t| = binEntropy (gaussianPlus t) := by
  unfold gaussianConditionalEntropy
  rw [← gaussianPlus_eq_normalCdf]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, gaussianPlus_neg, binEntropy_one_sub]
  · rw [abs_of_nonpos h, neg_neg]

theorem gaussianEntropy_eq_log_sub_divergence :
    gaussianConditionalEntropy = fun t => log 2 - gaussianDivergence t := by
  funext t
  simp only [gaussianConditionalEntropy, gaussianDivergence, gaussianPlus_eq_normalCdf]
  ring

private theorem gaussian_log_ratio_eq_twice_logOdds (t : ℝ) :
    log (normalCdf t / normalCdf (-t)) = 2 * logOdds (gaussianSignMean t) := by
  have hp : 0 < normalCdf t := normalCdf_pos t
  have hq : 0 < normalCdf (-t) := normalCdf_pos (-t)
  have h₁ : 1 + gaussianSignMean t = 2 * normalCdf t := by
    rw [gaussianSignMean, gaussianPlus_eq_normalCdf]
    ring
  have h₂ : 1 - gaussianSignMean t = 2 * normalCdf (-t) := by
    rw [gaussianSignMean, gaussianPlus_eq_normalCdf, gaussianCdf_complement]
    ring
  rw [logOdds, h₁, h₂, log_div hp.ne' hq.ne', log_mul (by norm_num) hp.ne', log_mul (by norm_num) hq.ne']
  ring

theorem gaussianEntropy_secondDeriv_eq_neg (t : ℝ) :
    deriv (deriv gaussianConditionalEntropy) t = -deriv (deriv gaussianDivergence) t := by
  have hd : deriv gaussianConditionalEntropy = fun x => -deriv gaussianDivergence x := by
    funext x
    rw [gaussianEntropy_eq_log_sub_divergence]
    have h := gaussianDivergence_hasDerivAt_sign x
    have he : HasDerivAt (fun s => log 2 - gaussianDivergence s)
        (0 - gaussianSignDensity x * logOdds (gaussianSignMean x)) x :=
      (hasDerivAt_const x (log 2)).sub h
    simpa only [zero_sub, h.deriv] using he.deriv
  rw [hd]
  change deriv (-deriv gaussianDivergence) t = _
  rw [(gaussianDivergence_deriv_hasDerivAt t).neg.deriv,
    (gaussianDivergence_deriv_hasDerivAt t).deriv]

theorem gaussianEntropy_secondDeriv_formula (t : ℝ) :
    deriv (deriv gaussianConditionalEntropy) t = normalPdf t * (
      t * log (normalCdf t / normalCdf (-t)) - normalPdf t / (normalCdf t * normalCdf (-t))) := by
  have hp := normalCdf_pos t
  have hq := normalCdf_pos (-t)
  have hm : 1 - gaussianSignMean t ^ 2 = 4 * normalCdf t * normalCdf (-t) := by
    rw [gaussianSignMean, gaussianPlus_eq_normalCdf, gaussianCdf_complement]
    ring
  rw [gaussianEntropy_secondDeriv_eq_neg, (gaussianDivergence_deriv_hasDerivAt t).deriv,
    (gaussianDivergence_hasDerivAt_sign t).deriv, hm, gaussianSignDensity,
    gaussian_log_ratio_eq_twice_logOdds]
  field_simp [hp.ne', hq.ne']
  ring

private theorem gaussian_pdf_div_tail_le (t : ℝ) (ht : (3/2 : ℝ) ≤ t) :
    normalPdf t / normalCdf (-t) ≤ (13/9 : ℝ) * t := by
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 3/2).trans_le ht
  have hq := normalCdf_pos (-t)
  have hm := normal_pdf_mul_div_le_tail t
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)] at hm
  have hsq : (3/2 : ℝ) ^ 2 ≤ t ^ 2 :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3/2) ht₀.le).mpr ht
  have he : 0 ≤ (13/9 : ℝ) * t ^ 2 - (1 + t ^ 2) := by linarith only [hsq]
  have h := mul_nonneg hq.le he
  apply (div_le_iff₀ hq).mpr
  apply (mul_le_mul_iff_of_pos_right ht₀).mp
  nlinarith only [hm, h]

/-- The scalar curvature estimate used in the Gershgorin argument. -/
theorem gaussianEntropy_secondDeriv_large_margin {t : ℝ} (ht : (3/2 : ℝ) ≤ t) :
    (7/10 : ℝ) * t * normalPdf t < deriv (deriv gaussianConditionalEntropy) t := by
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 3/2).trans_le ht
  have hp := normalCdf_pos t
  have hq := normalCdf_pos (-t)
  have hm := strictMono_normalCdf_proof.monotone
  have hqt : normalCdf (-t) ≤ normalCdf (-(3/2)) := hm (neg_le_neg ht)
  have hpt : normalCdf (3/2) ≤ normalCdf t := hm ht
  have hΦ : (91/100 : ℝ) ≤ normalCdf t := by
    linarith only [gaussianCdf_complement t, hqt, gaussian_tail_lt_four_symbol_threshold]
  have hR : normalCdf (3/2) / normalCdf (-(3/2)) ≤ normalCdf t / normalCdf (-t) :=
    (div_le_div_of_nonneg_right hpt (normalCdf_pos _).le).trans
      (div_le_div_of_nonneg_left hp.le hq hqt)
  have hL : (23/10 : ℝ) < log (normalCdf t / normalCdf (-t)) :=
    four_symbol_logOdds_threshold.trans_le (log_le_log (div_pos (normalCdf_pos _) (normalCdf_pos _)) hR)
  have hQ : normalPdf t ≤ (13/9 : ℝ) * t * normalCdf (-t) :=
    (div_le_iff₀ hq).mp (gaussian_pdf_div_tail_le t ht)
  have hU : normalPdf t / (normalCdf t * normalCdf (-t)) ≤ (1300/819 : ℝ) * t := by
    apply (div_le_iff₀ (mul_pos hp hq)).mpr
    have hm' := mul_le_mul_of_nonneg_left hΦ
      (show 0 ≤ (1300/819 : ℝ) * t * normalCdf (-t) by positivity)
    nlinarith only [hQ, hm']
  rw [gaussianEntropy_secondDeriv_formula]
  have hL' := mul_lt_mul_of_pos_left hL ht₀
  have hi : (7/10 : ℝ) * t <
      t * log (normalCdf t / normalCdf (-t)) - normalPdf t / (normalCdf t * normalCdf (-t)) := by
    linarith only [hL', hU, ht₀]
  simpa only [mul_comm (normalPdf t)] using mul_lt_mul_of_pos_left hi (normalPdf_pos t)

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianConditionalEntropy_nonneg, ``antitoneOn_gaussianConditionalEntropy,
      ``gaussianConditionalEntropy_abs, ``gaussianEntropy_eq_log_sub_divergence,
      ``gaussianEntropy_secondDeriv_eq_neg, ``gaussianEntropy_secondDeriv_formula,
      ``gaussianEntropy_secondDeriv_large_margin] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
