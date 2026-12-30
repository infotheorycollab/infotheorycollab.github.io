import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianTails
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.IdenticalRows

/-! Exact derivative and curvature of the one-bit Gaussian information function. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalCdf hasDerivAt_normalPdf hasDerivAt_normalCdf normalPdf_formula
    normalPdf_pos normalCdf_pos)
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

theorem gaussianPlus_eq_normalCdf (t : ℝ) : gaussianPlus t = normalCdf t := by
  rw [gaussianPlus, cdf_eq_real]
  unfold Measure.real normalCdf normalPdf
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _

private theorem normalCdf_complement (t : ℝ) : normalCdf (-t) = 1 - normalCdf t := by
  rw [← gaussianPlus_eq_normalCdf, ← gaussianPlus_eq_normalCdf, gaussianPlus_neg]

private theorem normalPdf_even (t : ℝ) : normalPdf (-t) = normalPdf t := by
  simp only [normalPdf_formula, neg_sq]

/-- The scalar divergence from a fair bit for a Gaussian margin, in nats. -/
def gaussianDivergence (t : ℝ) : ℝ := log 2 - binEntropy (gaussianPlus (-t))

private def gaussianLogOdds (t : ℝ) : ℝ := (log (normalCdf t) - log (normalCdf (-t))) / 2

private def gaussianSlope (t : ℝ) : ℝ := 2 * normalPdf t * gaussianLogOdds t

private def scaledLogOddsDeriv (t : ℝ) : ℝ := normalPdf t ^ 2 / (normalCdf (-t) * normalCdf t)

private theorem gaussianLogOdds_zero : gaussianLogOdds 0 = 0 := by simp [gaussianLogOdds]

private theorem gaussianDivergence_even (t : ℝ) : gaussianDivergence (-t) = gaussianDivergence t := by
  simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]

private theorem gaussianDivergence_zero : gaussianDivergence 0 = 0 := by
  unfold gaussianDivergence
  rw [neg_zero, gaussianPlus_eq_normalCdf]
  have h := normalCdf_complement 0
  rw [neg_zero] at h
  rw [show normalCdf 0 = (2 : ℝ)⁻¹ by linarith, binEntropy_two_inv, sub_self]

private theorem gaussianLogOdds_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianLogOdds (normalPdf t / (2 * (normalCdf (-t) * normalCdf t))) t := by
  have hΦ := (hasDerivAt_normalCdf t).log (normalCdf_pos t).ne'
  have hΨ := ((hasDerivAt_normalCdf (-t)).comp t (hasDerivAt_id t).neg).log (normalCdf_pos (-t)).ne'
  have h := (hΦ.sub hΨ).div_const 2
  convert h using 1
  · rfl
  · rw [normalPdf_even]
    simp only [Function.comp_apply, mul_neg, mul_one]
    have hsum : normalCdf (-t) + normalCdf t = 1 := by rw [normalCdf_complement]; ring
    field_simp [(normalCdf_pos t).ne', (normalCdf_pos (-t)).ne']
    linear_combination -normalPdf t * hsum

private theorem gaussianDivergence_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianDivergence (gaussianSlope t) t := by
  have hp := normalCdf_pos t
  have hp₁ : normalCdf t < 1 := by linarith [normalCdf_pos (-t), normalCdf_complement t]
  have he : gaussianDivergence = fun x => log 2 - binEntropy (normalCdf x) := by
    ext x
    simp only [gaussianDivergence, gaussianPlus_eq_normalCdf, normalCdf_complement, binEntropy_one_sub]
  rw [he]
  have h := (hasDerivAt_const t (log 2)).sub
    ((hasDerivAt_binEntropy hp.ne' hp₁.ne).comp t (hasDerivAt_normalCdf t))
  convert h using 1
  · rfl
  · unfold gaussianSlope gaussianLogOdds
    rw [← normalCdf_complement]
    ring

private theorem scaledLogOddsDeriv_pos (t : ℝ) : 0 < scaledLogOddsDeriv t :=
  div_pos (pow_pos (normalPdf_pos t) _) (mul_pos (normalCdf_pos (-t)) (normalCdf_pos t))

private theorem normalPdf_scale (t : ℝ) :
    normalPdf t * exp (t ^ 2 / 2) = normalPdf 0 := by
  rw [normalPdf_formula, normalPdf_formula, mul_assoc, ← exp_add]
  rw [show -(1 / 2 : ℝ) * t ^ 2 + t ^ 2 / 2 = 0 by ring]
  norm_num

private theorem scaledLogOddsDeriv_eq (t : ℝ) :
    scaledLogOddsDeriv t = (normalPdf 0) ^ 2 / (exp (t ^ 2) * normalCdf (-t) * normalCdf t) := by
  have he : exp (t ^ 2) = exp (t ^ 2 / 2) ^ 2 := by
    rw [pow_two (exp (t ^ 2 / 2)), ← exp_add, add_halves]
  unfold scaledLogOddsDeriv
  rw [he, ← normalPdf_scale t]
  field_simp [(normalCdf_pos (-t)).ne', (normalCdf_pos t).ne', exp_ne_zero]

private theorem scaledLogOddsDeriv_antitone : AntitoneOn scaledLogOddsDeriv (Ici 0) := by
  intro s hs t ht hst
  rw [scaledLogOddsDeriv_eq, scaledLogOddsDeriv_eq]
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos (mul_pos (exp_pos _) (normalCdf_pos (-s))) (normalCdf_pos s))
    (monotoneOn_scaled_normalCdf_product hs ht hst)

private theorem gaussianSlope_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianSlope (scaledLogOddsDeriv t - t * gaussianSlope t) t := by
  convert (((hasDerivAt_normalPdf t).const_mul 2).mul (gaussianLogOdds_hasDerivAt t)) using 1
  · rfl
  · unfold gaussianSlope scaledLogOddsDeriv
    field_simp [(normalCdf_pos t).ne', (normalCdf_pos (-t)).ne']
    ring

private def curvatureComparison (s : ℝ) : ℝ := s * exp (s ^ 2 / 2) / (1 + s ^ 2)

private theorem curvatureComparison_hasDerivAt (s : ℝ) :
    HasDerivAt curvatureComparison (exp (s ^ 2 / 2) * ((1 + s ^ 4) / (1 + s ^ 2) ^ 2)) s := by
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hexp : HasDerivAt (fun x : ℝ => exp (x ^ 2 / 2)) (exp (s ^ 2 / 2) * s) s := by
    convert (hsquare.div_const 2).exp using 1
    ring
  have hden := hsquare.const_add 1
  convert ((hasDerivAt_id s).mul hexp).div hden (by positivity : 1 + s ^ 2 ≠ 0) using 1
  · rfl
  · simp only [id_eq, Pi.mul_apply, one_mul]
    field_simp [(show 1 + s ^ 2 ≠ 0 by positivity)]
    ring

private theorem gaussianSlope_comparison {t : ℝ} (ht : 0 < t) :
    t * scaledLogOddsDeriv t < (1 + t ^ 2) * gaussianSlope t := by
  let a := scaledLogOddsDeriv t / (2 * normalPdf 0)
  have ha : 0 < a := div_pos (scaledLogOddsDeriv_pos t) (mul_pos (by norm_num) (normalPdf_pos 0))
  have hscale s : a * exp (s ^ 2 / 2) = scaledLogOddsDeriv t / (2 * normalPdf s) := by
    dsimp [a]
    rw [← normalPdf_scale s]
    field_simp [(normalPdf_pos s).ne', exp_ne_zero]
  have hderiv s : HasDerivAt (fun s => gaussianLogOdds s - a * curvatureComparison s)
      (normalPdf s / (2 * (normalCdf (-s) * normalCdf s)) -
        a * (exp (s ^ 2 / 2) * ((1 + s ^ 4) / (1 + s ^ 2) ^ 2))) s :=
    (gaussianLogOdds_hasDerivAt s).sub ((curvatureComparison_hasDerivAt s).const_mul a)
  have hmono : StrictMonoOn (fun s => gaussianLogOdds s - a * curvatureComparison s) (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun s _ => (hderiv s).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro s hs
    rw [(hderiv s).deriv, sub_pos]
    have hbound : a * exp (s ^ 2 / 2) ≤ normalPdf s / (2 * (normalCdf (-s) * normalCdf s)) := by
      rw [hscale]
      calc
        _ ≤ scaledLogOddsDeriv s / (2 * normalPdf s) :=
          div_le_div_of_nonneg_right (scaledLogOddsDeriv_antitone hs.1.le ht.le hs.2.le)
            (mul_nonneg (by norm_num) (normalPdf_pos s).le)
        _ = _ := by
          unfold scaledLogOddsDeriv
          field_simp [(normalPdf_pos s).ne', (normalCdf_pos (-s)).ne', (normalCdf_pos s).ne']
    have hfrac : (1 + s ^ 4) / (1 + s ^ 2) ^ 2 < 1 := by
      apply (div_lt_one (by positivity)).mpr
      nlinarith [sq_pos_of_pos hs.1]
    rw [← mul_assoc]
    exact (mul_lt_of_lt_one_right (by positivity) hfrac).trans_le hbound
  have h := hmono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simp only [gaussianLogOdds_zero, curvatureComparison, zero_mul, zero_div, mul_zero,
    sub_zero, sub_pos] at h
  unfold gaussianSlope
  have h' : t * (scaledLogOddsDeriv t / (2 * normalPdf t)) / (1 + t ^ 2) < gaussianLogOdds t := by
    calc
      _ = a * (t * exp (t ^ 2 / 2) / (1 + t ^ 2)) := by rw [← hscale]; ring
      _ < _ := h
  have hm := (div_lt_iff₀ (by positivity : 0 < 1 + t ^ 2)).mp h'
  have hm' := mul_lt_mul_of_pos_left hm
    (mul_pos (by norm_num : (0 : ℝ) < 2) (normalPdf_pos t))
  convert hm' using 1
  · field_simp [(normalPdf_pos t).ne']
  · ring

/-- The exact strict Gaussian curvature inequality at every positive margin. -/
theorem gaussianDivergence_secondDeriv_lt {t : ℝ} (ht : 0 < t) :
    deriv (deriv gaussianDivergence) t < deriv gaussianDivergence t / t := by
  have hs : deriv gaussianDivergence = gaussianSlope := funext fun x => (gaussianDivergence_hasDerivAt x).deriv
  rw [hs, (gaussianSlope_hasDerivAt t).deriv, lt_div_iff₀ ht]
  nlinarith only [gaussianSlope_comparison ht]

private theorem deriv_gaussianDivergence : deriv gaussianDivergence = gaussianSlope :=
  funext fun t => (gaussianDivergence_hasDerivAt t).deriv

theorem strictAntiOn_gaussianDivergence_deriv_div :
    StrictAntiOn (fun t => deriv gaussianDivergence t / t) (Ioi 0) := by
  rw [deriv_gaussianDivergence]
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro t ht
    exact ((gaussianSlope_hasDerivAt t).div (hasDerivAt_id t) ht.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro t ht
    have h : HasDerivAt (fun t => gaussianSlope t / t) _ t :=
      (gaussianSlope_hasDerivAt t).div (hasDerivAt_id t) ht.ne'
    rw [h.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos ht)
    simp only [mul_one]
    nlinarith only [gaussianSlope_comparison ht]

private theorem gaussianSlope_pos {t : ℝ} (ht : 0 < t) : 0 < gaussianSlope t := by
  have hmono : StrictMonoOn gaussianLogOdds (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact fun s _ => (gaussianLogOdds_hasDerivAt s).continuousAt.continuousWithinAt
    · intro s _
      rw [(gaussianLogOdds_hasDerivAt s).deriv]
      exact div_pos (normalPdf_pos s) (mul_pos (by norm_num)
        (mul_pos (normalCdf_pos (-s)) (normalCdf_pos s)))
  have h := hmono (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) ht.le ht
  rw [gaussianLogOdds_zero] at h
  exact mul_pos (mul_pos (by norm_num) (normalPdf_pos t)) h

private theorem gaussianDivergence_sqrt_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => gaussianDivergence (sqrt s))
      (gaussianSlope (sqrt s) / sqrt s / 2) s := by
  convert (gaussianDivergence_hasDerivAt (sqrt s)).comp s (hasDerivAt_sqrt hs.ne') using 1
  · rfl
  · ring

theorem strictMonoOn_gaussianDivergence_sqrt :
    StrictMonoOn (fun s => gaussianDivergence (sqrt s)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact ((continuous_iff_continuousAt.mpr fun t => (gaussianDivergence_hasDerivAt t).continuousAt).comp
      continuous_sqrt).continuousOn
  · rw [interior_Ici]
    intro s hs
    rw [(gaussianDivergence_sqrt_hasDerivAt hs).deriv]
    exact half_pos (div_pos (gaussianSlope_pos (sqrt_pos.2 hs)) (sqrt_pos.2 hs))

theorem strictConcaveOn_gaussianDivergence_sqrt :
    StrictConcaveOn ℝ (Ici 0) (fun s => gaussianDivergence (sqrt s)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · exact ((continuous_iff_continuousAt.mpr fun t => (gaussianDivergence_hasDerivAt t).continuousAt).comp
      continuous_sqrt).continuousOn
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(gaussianDivergence_sqrt_hasDerivAt hs).deriv, (gaussianDivergence_sqrt_hasDerivAt ht).deriv]
    apply div_lt_div_of_pos_right _ (by norm_num)
    have h := strictAntiOn_gaussianDivergence_deriv_div (sqrt_pos.2 hs) (sqrt_pos.2 ht)
      ((sqrt_lt_sqrt_iff hs.le).mpr hst)
    simpa only [deriv_gaussianDivergence] using h

private theorem scaledLogOddsDeriv_zero : scaledLogOddsDeriv 0 = 2 / π := by
  have hΦ := normalCdf_complement 0
  rw [neg_zero] at hΦ
  have hφ : normalPdf 0 ^ 2 = (2 * π)⁻¹ := by
    rw [normalPdf_formula]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, exp_zero, mul_one,
      inv_pow, sq_sqrt (by positivity : 0 ≤ 2 * π)]
  unfold scaledLogOddsDeriv
  rw [neg_zero, hφ, show normalCdf 0 = 1 / 2 by linarith]
  ring

private theorem gaussianSlope_div_tendsto :
    Tendsto (fun t => gaussianSlope t / t) (𝓝[>] 0) (𝓝 (2 / π)) := by
  have h := gaussianSlope_hasDerivAt 0
  simp only [scaledLogOddsDeriv_zero, zero_mul, sub_zero] at h
  have h₀ : gaussianSlope 0 = 0 := by simp [gaussianSlope, gaussianLogOdds_zero]
  have hlim := h.tendsto_slope_zero.mono_left (nhdsWithin_mono _ (fun t ht =>
    show t ∉ ({0} : Set ℝ) from fun he => (ne_of_gt (mem_Ioi.mp ht)) (mem_singleton_iff.mp he)))
  simpa only [zero_add, h₀, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using hlim

private theorem gaussianSlope_div_lt {t : ℝ} (ht : 0 < t) : gaussianSlope t / t < 2 / π := by
  have hm : StrictAntiOn (fun t => gaussianSlope t / t) (Ioi 0) := by
    simpa only [deriv_gaussianDivergence] using strictAntiOn_gaussianDivergence_deriv_div
  have hhalf : 0 < t / 2 := half_pos ht
  refine (hm (mem_Ioi.mpr hhalf) (mem_Ioi.mpr ht) (half_lt_self ht)).trans_le ?_
  apply ge_of_tendsto gaussianSlope_div_tendsto
  filter_upwards [Ioo_mem_nhdsGT hhalf] with s hs
  exact (hm (mem_Ioi.mpr hs.1) (mem_Ioi.mpr hhalf) hs.2).le

/-- The strict quadratic bound in Lemma 2, including negative margins. -/
theorem gaussianDivergence_lt_sq_div_pi {t : ℝ} (ht : t ≠ 0) :
    gaussianDivergence t < t ^ 2 / π := by
  have hderiv s (hs : 0 < s) : HasDerivAt (fun s => s / π - gaussianDivergence (sqrt s))
      (1 / π - gaussianSlope (sqrt s) / sqrt s / 2) s :=
    ((hasDerivAt_id s).div_const π).sub (gaussianDivergence_sqrt_hasDerivAt hs)
  have hmono : StrictMonoOn (fun s => s / π - gaussianDivergence (sqrt s)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · have hc : Continuous gaussianDivergence :=
        continuous_iff_continuousAt.mpr fun s => (gaussianDivergence_hasDerivAt s).continuousAt
      exact ((continuous_id.div_const π).sub (hc.comp continuous_sqrt)).continuousOn
    · rw [interior_Ici]
      intro s hs
      rw [(hderiv s hs).deriv, sub_pos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      convert gaussianSlope_div_lt (sqrt_pos.2 hs) using 1
      ring
  have hpos := sq_pos_of_ne_zero ht
  have h := hmono (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hpos.le) hpos
  have habs : gaussianDivergence |t| = gaussianDivergence t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, gaussianDivergence_even]
  simpa only [sqrt_zero, zero_div, gaussianDivergence_zero, sub_zero, sqrt_sq_eq_abs, habs, sub_pos] using h

end
end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianPlus_eq_normalCdf, ``gaussianDivergence_secondDeriv_lt,
      ``strictAntiOn_gaussianDivergence_deriv_div,
      ``strictMonoOn_gaussianDivergence_sqrt, ``strictConcaveOn_gaussianDivergence_sqrt,
      ``gaussianDivergence_lt_sq_div_pi] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
