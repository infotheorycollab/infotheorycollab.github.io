import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.EntropyBounds

/-! Gaussian marginal derivatives and a quadratic curvature gap near zero. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalPdf_formula normalPdf_pos hasDerivAt_normalPdf normalCdf normalCdf_pos)
open scoped Topology

/-- Derivative of the centered Gaussian sign mean. -/
noncomputable def gaussianSignDensity (t : ℝ) : ℝ := 2 * normalPdf t

theorem gaussianSignDensity_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianSignDensity (-t * gaussianSignDensity t) t := by
  unfold gaussianSignDensity
  convert (hasDerivAt_normalPdf t).const_mul 2 using 1 <;> ring

theorem gaussianSignDensity_eq_exp (t : ℝ) :
    gaussianSignDensity t = gaussianSignDensity 0 * exp (-(t ^ 2 / 2)) := by
  simp only [gaussianSignDensity, normalPdf_formula, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, exp_zero, mul_one]
  ring_nf

private theorem gaussianDivergence_eq_bitBias (t : ℝ) :
    gaussianDivergence t = bitBiasDivergence (gaussianSignMean t) := by
  unfold gaussianDivergence bitBiasDivergence gaussianSignMean
  rw [gaussianPlus_neg, binEntropy_one_sub, show (1 + (2 * gaussianPlus t - 1)) / 2 =
    gaussianPlus t by ring]

theorem gaussianDivergence_hasDerivAt_sign (t : ℝ) :
    HasDerivAt gaussianDivergence (gaussianSignDensity t * logOdds (gaussianSignMean t)) t := by
  rw [show gaussianDivergence = fun x => bitBiasDivergence (gaussianSignMean x) from
    funext gaussianDivergence_eq_bitBias]
  have hm := gaussianSignMean_mem t
  have h := (bitBiasDivergence_hasDerivAt hm.1 hm.2).comp t (gaussianSignMean_hasDerivAt t)
  rw [mul_comm]
  exact h

theorem gaussianDivergence_deriv_hasDerivAt (t : ℝ) :
    HasDerivAt (deriv gaussianDivergence)
      (gaussianSignDensity t ^ 2 / (1 - gaussianSignMean t ^ 2) - t * deriv gaussianDivergence t) t := by
  have hm := gaussianSignMean_mem t
  have hd : deriv gaussianDivergence = fun x => gaussianSignDensity x * logOdds (gaussianSignMean x) :=
    funext fun x => (gaussianDivergence_hasDerivAt_sign x).deriv
  have ho := (logOdds_hasDerivAt hm.1 hm.2).comp t (gaussianSignMean_hasDerivAt t)
  rw [hd]
  change HasDerivAt (gaussianSignDensity * (logOdds ∘ gaussianSignMean)) _ t
  convert (gaussianSignDensity_hasDerivAt t).mul ho using 1
  simp only [gaussianSignDensity, Function.comp_apply]
  ring

theorem gaussianDivergence_secondDeriv_zero :
    deriv (deriv gaussianDivergence) 0 = gaussianSignDensity 0 ^ 2 := by
  rw [(gaussianDivergence_deriv_hasDerivAt 0).deriv]
  simp [gaussianSignMean_zero]

private theorem gaussianSignDensity_scaled_le_at_zero (t : ℝ) :
    gaussianSignDensity t ^ 2 / (1 - gaussianSignMean t ^ 2) ≤ gaussianSignDensity 0 ^ 2 := by
  have hΦ (s : ℝ) : normalCdf (-s) = 1 - normalCdf s := by
    simpa only [gaussianPlus_eq_normalCdf] using gaussianPlus_neg s
  have hhalf : normalCdf 0 = (2 : ℝ)⁻¹ := by
    have h := hΦ 0
    rw [neg_zero] at h
    linarith
  have hden (s : ℝ) : 1 - gaussianSignMean s ^ 2 = 4 * normalCdf (-s) * normalCdf s := by
    rw [gaussianSignMean, gaussianPlus_eq_normalCdf, hΦ]
    ring
  have hprod (s : ℝ) :
      gaussianSignDensity s ^ 2 / (1 - gaussianSignMean s ^ 2) =
        (gaussianSignDensity 0 ^ 2 / 4) / (exp (s ^ 2) * normalCdf (-s) * normalCdf s) := by
    rw [hden, gaussianSignDensity_eq_exp s, mul_pow, ← exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ) * -(s ^ 2 / 2) = -(s ^ 2) by push_cast; ring, exp_neg]
    field_simp [(normalCdf_pos s).ne', (normalCdf_pos (-s)).ne', exp_ne_zero]
  have hpos (s : ℝ) (hs : 0 ≤ s) :
      gaussianSignDensity s ^ 2 / (1 - gaussianSignMean s ^ 2) ≤ gaussianSignDensity 0 ^ 2 := by
    rw [hprod]
    have hcomp := monotoneOn_scaled_normalCdf_product (by simp : (0 : ℝ) ∈ Ici 0) hs hs
    simp only [neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), exp_zero, one_mul, hhalf] at hcomp
    apply (div_le_iff₀ (mul_pos (mul_pos (exp_pos _) (normalCdf_pos _)) (normalCdf_pos _))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hcomp (sq_nonneg (gaussianSignDensity 0))]
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h := hpos (-t) (neg_nonneg.mpr ht)
    rw [gaussianSignDensity_eq_exp (-t), neg_sq, ← gaussianSignDensity_eq_exp t,
      gaussianSignMean_odd, neg_sq] at h
    exact h

/-- The Gaussian information curvature drops by a positive quadratic amount
on a neighborhood of zero. -/
theorem gaussianDivergence_secondDeriv_local_gap :
    ∀ᶠ t in 𝓝 (0 : ℝ), deriv (deriv gaussianDivergence) t ≤
      gaussianSignDensity 0 ^ 2 - (gaussianSignDensity 0 ^ 2 / 2) * t ^ 2 := by
  let e := gaussianSignDensity 0
  have he : 0 < e := mul_pos (by norm_num) (normalPdf_pos 0)
  have hzero : deriv gaussianDivergence 0 = 0 := by
    rw [(gaussianDivergence_hasDerivAt_sign 0).deriv]
    simp [gaussianSignMean_zero, logOdds]
  have hs : HasDerivAt (deriv gaussianDivergence) (e ^ 2) 0 := by
    simpa [gaussianSignMean_zero, e] using gaussianDivergence_deriv_hasDerivAt 0
  have ht := hasDerivAt_iff_tendsto_slope.mp hs
  have hnear := ht.eventually_const_lt (show e ^ 2 / 2 < e ^ 2 by nlinarith only [sq_pos_of_pos he])
  rw [eventually_nhdsWithin_iff] at hnear
  filter_upwards [hnear] with t ht
  by_cases h : t = 0
  · simp [h, gaussianDivergence_secondDeriv_zero]
  have hslope := ht (by simpa using h)
  rw [slope_def_field, hzero, sub_zero, sub_zero] at hslope
  have hm := mul_le_mul_of_nonneg_right hslope.le (sq_nonneg t)
  have hex : deriv gaussianDivergence t / t * t ^ 2 = t * deriv gaussianDivergence t := by
    field_simp [h]
  rw [hex] at hm
  rw [(gaussianDivergence_deriv_hasDerivAt t).deriv]
  nlinarith only [hm, gaussianSignDensity_scaled_le_at_zero t]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianSignDensity_hasDerivAt, ``gaussianSignDensity_eq_exp,
      ``gaussianDivergence_hasDerivAt_sign, ``gaussianDivergence_deriv_hasDerivAt,
      ``gaussianDivergence_secondDeriv_zero, ``gaussianDivergence_secondDeriv_local_gap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
