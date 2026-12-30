import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Plateau
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean

/-! # Theorem 2(2): Analytic Existence and Low-`E` Asymptotics of the Plateau (H5)

Proves `plateau_small_mean`: for all sufficiently small `E > 0` (with `s = √(2 ln(1/E))`),
there exist `x₁ < x₂` with `p = E / x₁ ∈ (0, 1/2)` satisfying the plateau criterion of Theorem 2(1)
(`h'_{x₁, p}(x₁) = 0`, `h''_{x₁, p}(x₁) < 0`), with
- `|x₁ - (s + (ln s)/s)| ≤ K / s`,
- `|x₂ - (2 x₁ - 4 / √(2π))| ≤ K / s`,
- and hence plateau width `x₂ - x₁ = s - 4/√(2π) + (ln s)/s + O(1/s)`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ## Elementary integral bounds for the binary log-likelihood and its derivative -/

lemma binInfoDens_zero_le {x₁ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    binInfoDens x₁ p 0 ≤ -Real.log (1 - p) := by
  unfold binInfoDens divergence
  have hint := integrable_log_normalPdf.sub (log_twoDensity_integrable (a := x₁) hp0 hp1 0)
  have hle : ∀ z : ℝ, Real.log (normalPdf z) - Real.log (twoDensity x₁ p (0 + z)) ≤ -Real.log (1 - p) := by
    intro z
    rw [zero_add]
    have h1 : (1 - p) * normalPdf z ≤ twoDensity x₁ p z := by
      unfold twoDensity; linarith [mul_nonneg hp0 (normalPdf_pos (z - x₁)).le]
    have h2 := Real.log_le_log (mul_pos (by linarith) (normalPdf_pos z)) h1
    rw [Real.log_mul (by linarith) (normalPdf_pos z).ne'] at h2
    linarith
  have h := integral_mono hint (integrable_const _) hle
  simpa using h

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (-a * |v|)) := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-a * v)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have h2 : IntegrableOn (fun v : ℝ => Real.exp (a * v)) (Iic 0) :=
    integrableOn_exp_mul_Iic ha 0
  have hsplit : (fun v : ℝ => Real.exp (-a * |v|)) =
      (Ioi 0).indicator (fun v => Real.exp (-a * v)) +
      (Iic 0).indicator (fun v => Real.exp (a * v)) := by
    ext v; by_cases hv : 0 < v
    · simp only [Pi.add_apply, indicator_of_mem (show v ∈ Ioi 0 from hv),
        indicator_of_notMem (show v ∉ Iic 0 from not_le.mpr hv), add_zero, abs_of_pos hv]
    · have hle : v ≤ 0 := le_of_not_gt hv
      simp only [Pi.add_apply, indicator_of_notMem (show v ∉ Ioi 0 from hv),
        indicator_of_mem (show v ∈ Iic 0 from hle), zero_add, abs_of_nonpos hle]
      ring_nf
  rw [hsplit]
  exact (h1.integrable_indicator measurableSet_Ioi).add (h2.integrable_indicator measurableSet_Iic)

lemma integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ v : ℝ, Real.exp (-a * |v|) = 2 / a := by
  have hint := integrable_exp_neg_mul_abs ha
  have hsp := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint).symm
  rw [compl_Ioi] at hsp
  have hpos_part : ∫ v in Ioi (0 : ℝ), Real.exp (-a * |v|) = 1 / a := by
    have h1 : ∫ v in Ioi (0 : ℝ), Real.exp (-a * |v|) = ∫ v in Ioi (0 : ℝ), Real.exp (-a * v) :=
      setIntegral_congr_fun measurableSet_Ioi fun v hv => by rw [abs_of_pos hv]
    rw [h1, integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
    simp [div_eq_mul_inv]
  have hneg_part : ∫ v in Iic (0 : ℝ), Real.exp (-a * |v|) = 1 / a := by
    rw [show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
    simp only [neg_zero, abs_neg]
    exact hpos_part
  rw [hsp, hpos_part, hneg_part]; ring

lemma log_one_add_exp_abs_integral_le {a : ℝ} (ha : 0 < a) (d : ℝ) :
    0 ≤ ∫ z, Real.log (1 + Real.exp (-a * |d + z|)) ∂noise ∧
      ∫ z, Real.log (1 + Real.exp (-a * |d + z|)) ∂noise ≤ 1 / a := by
  have hcont : Continuous (fun z : ℝ => Real.log (1 + Real.exp (-a * |d + z|))) :=
    Continuous.log (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.add continuous_id).abs)))) (fun _ => by positivity)
  have hle_exp : ∀ z : ℝ, Real.log (1 + Real.exp (-a * |d + z|)) ≤ Real.exp (-a * |d + z|) := fun z => by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-a * |d + z|) by positivity)
    linarith
  have hnn : ∀ z : ℝ, 0 ≤ Real.log (1 + Real.exp (-a * |d + z|)) := fun z =>
    Real.log_nonneg (by linarith [Real.exp_pos (-a * |d + z|)])
  constructor
  · exact integral_nonneg hnn
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hint_lhs : Integrable (fun z : ℝ => gaussianPDFReal 0 1 z • Real.log (1 + Real.exp (-a * |d + z|))) := by
      refine Integrable.mono' integrable_normalPdf
        (continuous_normalPdf.mul hcont).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero), abs_of_nonneg (hnn z)]
      have h1 : Real.log (1 + Real.exp (-a * |d + z|)) ≤ 1 :=
        (hle_exp z).trans (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ a * |d + z| := mul_nonneg ha.le (abs_nonneg _); linarith))
      exact mul_le_of_le_one_right (gaussianPDFReal_pos 0 1 z one_ne_zero).le h1
    have hint_rhs : Integrable (fun z : ℝ => peakDensity * Real.exp (-a * |d + z|)) :=
      ((integrable_exp_neg_mul_abs ha).comp_add_left d).const_mul peakDensity
    have hmono := integral_mono hint_lhs hint_rhs fun z => by
      simp only [smul_eq_mul]
      exact mul_le_mul (normalPdf_le z) (hle_exp z) (hnn z) peakDensity_pos.le
    rw [integral_const_mul, integral_add_left_eq_self (μ := volume) (fun v => Real.exp (-a * |v|)) d,
      integral_exp_neg_mul_abs ha] at hmono
    have hc := peakDensity_lt
    have hbd : peakDensity * (2 / a) ≤ 1 / a := by
      rw [show peakDensity * (2 / a) = (2 * peakDensity) / a by ring]
      exact div_le_div_of_nonneg_right (by linarith) ha.le
    exact hmono.trans hbd

/-- Approximation of `binInfoDens x₁ p x` by `x²/2 - ln(1-p) - x₁ Ψ(x - c)` within `1/x₁`. -/
lemma binInfoDens_approx {x₁ p : ℝ} (hx₁ : 0 < x₁) (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    |binInfoDens x₁ p x -
        (x ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp (x - binCenter x₁ p))| ≤ 1 / x₁ := by
  set s := x - binCenter x₁ p
  rw [binInfoDens_eq hx₁ hp0 hp1 x]
  have hsplit : ∀ z : ℝ, Real.log (1 + Real.exp (x₁ * (s + z))) =
      x₁ * max (s + z) 0 + Real.log (1 + Real.exp (-x₁ * |s + z|)) := by
    intro z
    rcases le_total (s + z) 0 with h | h
    · rw [max_eq_right h, mul_zero, zero_add, abs_of_nonpos h]
      rw [show -x₁ * -(s + z) = x₁ * (s + z) by ring]
    · rw [max_eq_left h, abs_of_nonneg h]
      have hfac : 1 + Real.exp (x₁ * (s + z)) =
          Real.exp (x₁ * (s + z)) * (1 + Real.exp (-x₁ * (s + z))) := by
        rw [mul_add (Real.exp _), mul_one, ← Real.exp_add,
          show x₁ * (s + z) + -x₁ * (s + z) = 0 by ring, Real.exp_zero, add_comm]
      rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [show (fun z : ℝ => Real.log (1 + Real.exp (x₁ * (s + z)))) =
      fun z => x₁ * max (s + z) 0 + Real.log (1 + Real.exp (-x₁ * |s + z|)) from funext hsplit]
  have hint_rem : Integrable (fun z => Real.log (1 + Real.exp (-x₁ * |s + z|))) noise := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.log (continuous_const.add (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add continuous_id).abs))))
        (fun z => (by positivity : 0 < 1 + Real.exp (-x₁ * |s + z|)).ne')).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ Real.log (1 + Real.exp (-x₁ * |s + z|)) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-x₁ * |s + z|)])
    rw [Real.norm_of_nonneg hnn]
    exact (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x₁ * |s + z|) by positivity)] :
      Real.log (1 + Real.exp (-x₁ * |s + z|)) ≤ Real.exp (-x₁ * |s + z|)).trans
      (Real.exp_le_one_iff.mpr (by have : 0 ≤ x₁ * |s + z| := mul_nonneg hx₁.le (abs_nonneg _); linarith))
  rw [integral_add ((integrable_noise_ramp s).const_mul x₁) hint_rem,
    integral_const_mul, integral_ramp]
  obtain ⟨h0, h1⟩ := log_one_add_exp_abs_integral_le hx₁ s
  rw [show x ^ 2 / 2 - Real.log (1 - p) - (x₁ * ramp s + ∫ z, Real.log (1 + Real.exp (-x₁ * |s + z|)) ∂noise) -
      (x ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp s) =
      -(∫ z, Real.log (1 + Real.exp (-x₁ * |s + z|)) ∂noise) by ring, abs_neg, abs_of_nonneg h0]
  exact h1

lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => v * Real.exp (-a * v)) (Ioi 0) := by
  refine Integrable.mono' (g := fun v => (2 / a) * Real.exp (-(a / 2) * v))
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos ha)) 0).const_mul _)
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
  have hv0 : 0 < v := hv
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : (a / 2) * v ≤ Real.exp ((a / 2) * v) := by
    linarith [Real.add_one_le_exp ((a / 2) * v)]
  have hsplit : Real.exp (-a * v) = Real.exp (-(a / 2) * v) * (Real.exp ((a / 2) * v))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hve : v * (Real.exp ((a / 2) * v))⁻¹ ≤ 2 / a := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have := mul_le_mul_of_nonneg_left hexp (div_nonneg two_pos.le ha.le)
    have hsimp : 2 / a * (a / 2 * v) = v := by field_simp [ha.ne']
    linarith
  have := mul_le_mul_of_nonneg_right hve (Real.exp_pos (-(a / 2) * v)).le
  linarith

/-- Integral `∫_{v > 0} v * exp(-a * v) = 1 / a²`. -/
lemma integral_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ v in Ioi (0 : ℝ), v * Real.exp (-a * v) = 1 / a ^ 2 := by
  have hd : ∀ v : ℝ, HasDerivAt (fun t => -(a * t + 1) / a ^ 2 * Real.exp (-a * t))
      (v * Real.exp (-a * v)) v := by
    intro v
    have h1 : HasDerivAt (fun t => -(a * t + 1) / a ^ 2) (-a / a ^ 2) v := by
      have h0 := ((((hasDerivAt_id' v).const_mul a).add_const 1).neg).div_const (a ^ 2)
      refine h0.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t => Real.exp (-a * t)) (-a * Real.exp (-a * v)) v := by
      have hlin : HasDerivAt (fun t => -a * t) (-a) v := by
        simpa only [mul_one] using (hasDerivAt_id' v).const_mul (-a)
      exact ((Real.hasDerivAt_exp (-a * v)).comp v hlin).congr_deriv (mul_comm _ _)
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hint : IntegrableOn (fun v : ℝ => v * Real.exp (-a * v)) (Ioi 0) :=
    integrableOn_mul_exp_neg_Ioi ha
  have hlim : Tendsto (fun t : ℝ => -(a * t + 1) / a ^ 2 * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => (a * t + 1) * Real.exp (-a * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h2 : Tendsto (fun t : ℝ => (a * t) * Real.exp (-(a * t))) atTop (𝓝 0) :=
        h1.comp (tendsto_id.const_mul_atTop ha)
      have h3 : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha)).congr
          fun t => by simp [neg_mul])
      have hsum := h2.add h3
      rw [add_zero] at hsum
      exact hsum.congr fun t => by rw [show -a * t = -(a * t) by ring]; ring
    have := h0.const_mul (-(1 / a ^ 2))
    rw [mul_zero] at this
    exact this.congr fun t => by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hd v) hint hlim
  simp only [mul_zero, zero_add, Real.exp_zero, mul_one, neg_div] at h
  linarith

/-- Derivative approximation: `|x₁ E[σ(-x₁(d + Z))] - x₁ Φ(-d)| ≤ 1 / x₁`. -/
lemma sigmoid_tail_approx {x₁ : ℝ} (hx₁ : 0 < x₁) (d : ℝ) :
    |x₁ * (∫ z, (1 - sigmoid (x₁ * (d + z))) ∂noise - normalCdf (-d))| ≤ 1 / x₁ := by
  have hsig_id : ∀ t : ℝ, 1 - sigmoid t = (1 + Real.exp t)⁻¹ := fun t => by
    unfold sigmoid
    have he := Real.exp_ne_zero t
    rw [Real.exp_neg]
    field_simp [he, show 1 + (Real.exp t)⁻¹ ≠ 0 by positivity, show 1 + Real.exp t ≠ 0 by positivity]
    ring
  -- Express `normalCdf (-d) = ∫ z in Iic (-d), normalPdf z = ∫ v in Iic 0, normalPdf (v - d)`
  -- and `∫ z, (1 - σ(x₁(d+z))) ∂noise = ∫ v, (1 + e^{x₁ v})⁻¹ * normalPdf (v - d)`.
  have h1 : ∫ z, (1 - sigmoid (x₁ * (d + z))) ∂noise =
      ∫ v, (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d) := by
    simp_rw [hsig_id]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hsub := integral_add_right_eq_self (μ := volume)
      (fun v => (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) d
    rw [← hsub]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [normalPdf, smul_eq_mul, add_sub_cancel_right]
    rw [show d + z = z + d by ring, mul_comm]
  have h2 : normalCdf (-d) = ∫ v in Iic (0 : ℝ), normalPdf (v - d) := by
    unfold normalCdf
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self (μ := volume) (fun t => (Iic (-d)).indicator normalPdf t) d]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    by_cases hv : v ≤ 0
    · have h1 : v - d ∈ Iic (-d) := by show v - d ≤ -d; linarith
      simp [indicator_of_mem h1, indicator_of_mem (show v ∈ Iic (0 : ℝ) from hv)]
    · have h1 : v - d ∉ Iic (-d) := by show ¬ (v - d ≤ -d); linarith
      simp [indicator_of_notMem h1, indicator_of_notMem (show v ∉ Iic (0 : ℝ) from hv)]
  have hint_full : Integrable (fun v => (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) := by
    refine Integrable.mono' (integrable_normalPdf.comp_sub_right d)
      (((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).inv₀
        (fun v => (by positivity : 0 < 1 + Real.exp (x₁ * v)).ne')).mul
        (continuous_normalPdf.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (normalPdf_pos _).le)]
    exact mul_le_of_le_one_left (normalPdf_pos _).le (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (x₁ * v)]))
  have hsp := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_full).symm
  rw [compl_Ioi] at hsp
  have hdiff : ∫ z, (1 - sigmoid (x₁ * (d + z))) ∂noise - normalCdf (-d) =
      ∫ v in Ioi (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * (normalPdf (v - d) - normalPdf (v + d)) := by
    rw [h1, h2, hsp]
    have hneg_part : (∫ v in Iic (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) -
        (∫ v in Iic (0 : ℝ), normalPdf (v - d)) =
        ∫ v in Ioi (0 : ℝ), -((1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v + d)) := by
      rw [← integral_sub hint_full.integrableOn (integrable_normalPdf.comp_sub_right d).integrableOn,
        show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
      simp only [neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      have he : (1 + Real.exp (x₁ * -v))⁻¹ - 1 = -(1 + Real.exp (x₁ * v))⁻¹ := by
        rw [mul_neg, Real.exp_neg]
        have hpos := Real.exp_ne_zero (x₁ * v)
        field_simp [hpos, show 1 + (Real.exp (x₁ * v))⁻¹ ≠ 0 by positivity,
          show 1 + Real.exp (x₁ * v) ≠ 0 by positivity]
        ring
      rw [show -v - d = -(v + d) by ring, normalPdf_neg]
      calc (1 + Real.exp (x₁ * -v))⁻¹ * normalPdf (v + d) - normalPdf (v + d)
          = ((1 + Real.exp (x₁ * -v))⁻¹ - 1) * normalPdf (v + d) := by ring
        _ = -((1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v + d)) := by rw [he]; ring
    have hint_neg : IntegrableOn (fun v => -((1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v + d))) (Ioi 0) := by
      refine Integrable.integrableOn (Integrable.mono' (integrable_normalPdf.comp_add_right d)
        (((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).inv₀
          (fun v => (by positivity : 0 < 1 + Real.exp (x₁ * v)).ne')).mul
          (continuous_normalPdf.comp (continuous_id.add continuous_const))).neg.aestronglyMeasurable
        (ae_of_all _ fun v => ?_))
      rw [Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (normalPdf_pos _).le)]
      exact mul_le_of_le_one_left (normalPdf_pos _).le (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (x₁ * v)]))
    have hcomb : (∫ v in Ioi (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) +
        (∫ v in Iic (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) -
        ∫ v in Iic (0 : ℝ), normalPdf (v - d) =
        (∫ v in Ioi (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v - d)) +
        ∫ v in Ioi (0 : ℝ), -((1 + Real.exp (x₁ * v))⁻¹ * normalPdf (v + d)) := by
      rw [add_sub_assoc, hneg_part]
    rw [hcomb, ← integral_add hint_full.integrableOn hint_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by ring
  rw [hdiff, abs_mul, abs_of_pos hx₁]
  -- Bound `|φ(v - d) - φ(v + d)| ≤ 2 * peakDensity * v` using MVT on `φ`: `|φ'(t)| = |t| φ(t) ≤ peakDensity`!
  have hφ_lip : ∀ v > 0, |normalPdf (v - d) - normalPdf (v + d)| ≤ 2 * peakDensity * v := by
    intro v hv
    rw [show normalPdf (v + d) = normalPdf (-v - d) by
      rw [show -v - d = -(v + d) by ring, normalPdf_neg]]
    have hlt : -v - d < v - d := by linarith
    obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope normalPdf hlt
      (fun t _ => (hasDerivAt_normalPdf t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_normalPdf t).differentiableAt.differentiableWithinAt)
    rw [(hasDerivAt_normalPdf ξ).deriv] at hξ
    have hdif : normalPdf (v - d) - normalPdf (-v - d) = (-ξ * normalPdf ξ) * (2 * v) := by
      have : v - d - (-v - d) = 2 * v := by ring
      rw [this] at hξ
      rw [hξ, div_mul_cancel₀ _ (by linarith)]
    rw [hdif, abs_mul, abs_of_pos (by linarith : 0 < 2 * v), abs_mul, abs_neg,
      abs_of_pos (normalPdf_pos ξ)]
    have hξ_bd : |ξ| * normalPdf ξ ≤ peakDensity := by
      rw [normalPdf_formula]
      have hexp : |ξ| ≤ Real.exp (ξ ^ 2 / 2) := by
        have := Real.add_one_le_exp (ξ ^ 2 / 2)
        nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ]
      have h1 : |ξ| * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2) ≤ 1 := by
        rw [show -(1 / 2 : ℝ) * ξ ^ 2 = -(ξ ^ 2 / 2) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact hexp
      have h2 : |ξ| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2)) =
          peakDensity * (|ξ| * Real.exp (-(1 / 2 : ℝ) * ξ ^ 2)) := by unfold peakDensity; ring
      rw [h2]
      exact mul_le_of_le_one_right peakDensity_pos.le h1
    nlinarith [peakDensity_pos]
  have hint_dom : IntegrableOn (fun v : ℝ => (2 * peakDensity) * (v * Real.exp (-x₁ * v))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_Ioi hx₁).const_mul _
  have hnorm_le : |∫ v in Ioi (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * (normalPdf (v - d) - normalPdf (v + d))| ≤
      ∫ v in Ioi (0 : ℝ), (2 * peakDensity) * (v * Real.exp (-x₁ * v)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun v hv => ?_
    · refine Integrable.norm (Integrable.mono' hint_dom
        (((continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).inv₀
          (fun v => (by positivity : 0 < 1 + Real.exp (x₁ * v)).ne')).mul
          ((continuous_normalPdf.comp (continuous_id.sub continuous_const)).sub
            (continuous_normalPdf.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 + Real.exp (x₁ * v))⁻¹)]
      have hinv : (1 + Real.exp (x₁ * v))⁻¹ ≤ Real.exp (-x₁ * v) := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
      calc (1 + Real.exp (x₁ * v))⁻¹ * |normalPdf (v - d) - normalPdf (v + d)|
          ≤ Real.exp (-x₁ * v) * (2 * peakDensity * v) :=
            mul_le_mul hinv (hφ_lip v hv) (abs_nonneg _) (Real.exp_pos _).le
        _ = 2 * peakDensity * (v * Real.exp (-x₁ * v)) := by ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (1 + Real.exp (x₁ * v))⁻¹)]
      have hinv : (1 + Real.exp (x₁ * v))⁻¹ ≤ Real.exp (-x₁ * v) := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
      calc (1 + Real.exp (x₁ * v))⁻¹ * |normalPdf (v - d) - normalPdf (v + d)|
          ≤ Real.exp (-x₁ * v) * (2 * peakDensity * v) :=
            mul_le_mul hinv (hφ_lip v hv) (abs_nonneg _) (Real.exp_pos _).le
        _ = 2 * peakDensity * (v * Real.exp (-x₁ * v)) := by ring
  rw [integral_const_mul, integral_mul_exp_neg_Ioi hx₁] at hnorm_le
  have hc := peakDensity_lt
  calc x₁ * |∫ v in Ioi (0 : ℝ), (1 + Real.exp (x₁ * v))⁻¹ * (normalPdf (v - d) - normalPdf (v + d))|
      ≤ x₁ * (2 * peakDensity * (1 / x₁ ^ 2)) := mul_le_mul_of_nonneg_left hnorm_le hx₁.le
    _ = (2 * peakDensity) / x₁ := by field_simp [hx₁.ne']
    _ ≤ 1 / x₁ := div_le_div_of_nonneg_right (by linarith) hx₁.le

/-- Stationarity residual bound at `x₁`:
for `x₁ ≥ 1`, `|h'_{x₁, p}(x₁) - (Ψ(d) - x₁ (Φ(d) - 1/2))| ≤ (2 - ln(1 - p)) / x₁`, where `d = x₁ - c`. -/
lemma binExcessDeriv_at_x1_approx {x₁ p : ℝ} (hx₁ : 1 ≤ x₁) (hp0 : 0 < p) (hp1 : p < 1) :
    |binExcessDeriv x₁ p x₁ -
        (ramp (x₁ - binCenter x₁ p) - x₁ * (normalCdf (x₁ - binCenter x₁ p) - 1 / 2))| ≤
      (2 - Real.log (1 - p)) / x₁ := by
  have hx₁0 : 0 < x₁ := by linarith
  set d := x₁ - binCenter x₁ p
  have h1 := binInfoDens_approx hx₁0 hp0 hp1 x₁
  have h0_ge : 0 ≤ binInfoDens x₁ p 0 := binInfoDens_nonneg hp0.le hp1 0
  have h0_le : binInfoDens x₁ p 0 ≤ -Real.log (1 - p) := binInfoDens_zero_le hp0.le hp1
  have hlog_nn : 0 ≤ -Real.log (1 - p) := by
    have : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hlam : |binLambda x₁ p - (x₁ / 2 - ramp d)| ≤ (1 - Real.log (1 - p)) / x₁ := by
    have hrew : binLambda x₁ p - (x₁ / 2 - ramp d) =
        ((binInfoDens x₁ p x₁ - (x₁ ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp d)) -
          (Real.log (1 - p) + binInfoDens x₁ p 0)) / x₁ := by
      unfold binLambda; field_simp [hx₁0.ne']; ring
    rw [hrew, abs_div, abs_of_pos hx₁0]
    refine div_le_div_of_nonneg_right ?_ hx₁0.le
    have h2 : |Real.log (1 - p) + binInfoDens x₁ p 0| ≤ -Real.log (1 - p) := by
      rw [abs_le]; constructor <;> linarith
    have h3 : 1 / x₁ ≤ 1 := (div_le_one hx₁0).mpr hx₁
    have h4 := abs_sub (binInfoDens x₁ p x₁ - (x₁ ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp d))
      (Real.log (1 - p) + binInfoDens x₁ p 0)
    linarith
  have hsig := sigmoid_tail_approx hx₁0 d
  have hderiv_rew : binExcessDeriv x₁ p x₁ - (ramp d - x₁ * (normalCdf d - 1 / 2)) =
      x₁ * (∫ z, (1 - sigmoid (x₁ * (d + z))) ∂noise - normalCdf (-d)) -
        (binLambda x₁ p - (x₁ / 2 - ramp d)) := by
    unfold binExcessDeriv
    have hint_sig : Integrable (fun z => sigmoid (x₁ * (d + z))) noise :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (continuous_sigmoid.comp (continuous_const.mul (continuous_const.add continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sigmoid_pos _).le]; exact sigmoid_le_one _)
    rw [integral_sub (integrable_const (1 : ℝ)) hint_sig, normalCdf_neg]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hderiv_rew]
  calc _ ≤ |x₁ * (∫ z, (1 - sigmoid (x₁ * (d + z))) ∂noise - normalCdf (-d))| +
        |binLambda x₁ p - (x₁ / 2 - ramp d)| := abs_sub _ _
    _ ≤ 1 / x₁ + (1 - Real.log (1 - p)) / x₁ := add_le_add hsig hlam
    _ = (2 - Real.log (1 - p)) / x₁ := by ring

/-- Negative curvature at `x₁` for large `x₁` and `|x₁ - c| ≤ 1/2`. -/
lemma binExcessDeriv2_at_x1_neg {x₁ p : ℝ} (hx₁ : 20 ≤ x₁) (hd : |x₁ - binCenter x₁ p| ≤ 1 / 2) :
    binExcessDeriv2 x₁ p x₁ < 0 := by
  have hx₁0 : 0 < x₁ := by linarith
  set d := x₁ - binCenter x₁ p
  unfold binExcessDeriv2
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  set a := -d - 2 / x₁
  set b := -d + 2 / x₁
  have hab : a ≤ b := by simp only [a, b]; linarith [div_pos two_pos hx₁0]
  have hint_full : Integrable (fun z => gaussianPDFReal 0 1 z • sech (x₁ / 2 * (d + z)) ^ 2) := by
    refine Integrable.mono' integrable_normalPdf
      (continuous_normalPdf.mul ((continuous_sech.comp
        (continuous_const.mul (continuous_const.add continuous_id))).pow 2)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero),
      abs_of_nonneg (sq_nonneg (sech (x₁ / 2 * (d + z))))]
    exact mul_le_of_le_one_right (gaussianPDFReal_pos 0 1 z one_ne_zero).le (sech_sq_le_one _)
  have hlow : (4 / x₁) * (normalPdf 1 * sech 1 ^ 2) ≤
      ∫ z, gaussianPDFReal 0 1 z • sech (x₁ / 2 * (d + z)) ^ 2 := by
    have h1 : ∫ _ in Icc a b, (normalPdf 1 * sech 1 ^ 2) ≤
        ∫ z in Icc a b, gaussianPDFReal 0 1 z • sech (x₁ / 2 * (d + z)) ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hint_full.integrableOn measurableSet_Icc fun z hz => ?_
      have hdz : |d + z| ≤ 2 / x₁ := by
        rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have harg : |x₁ / 2 * (d + z)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < x₁ / 2)]
        have := mul_le_mul_of_nonneg_left hdz (by linarith : 0 ≤ x₁ / 2)
        have hsimp : x₁ / 2 * (2 / x₁) = 1 := by field_simp [hx₁0.ne']
        linarith
      have hcosh : Real.cosh (x₁ / 2 * (d + z)) ≤ Real.cosh 1 := by
        rw [← Real.cosh_abs]
        exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_pos zero_lt_one]; exact harg)
      have hsech : sech 1 ^ 2 ≤ sech (x₁ / 2 * (d + z)) ^ 2 :=
        pow_le_pow_left₀ (sech_pos 1).le (inv_anti₀ (Real.cosh_pos _) hcosh) 2
      have hz1 : |z| ≤ 1 := by
        have h2x : 2 / x₁ ≤ 1 / 10 := by rw [div_le_div_iff₀ hx₁0 (by norm_num)]; linarith
        have := abs_le.mp hd
        rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have hφ : normalPdf 1 ≤ normalPdf z := by
        rw [normalPdf_formula, normalPdf_formula]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have : z ^ 2 ≤ 1 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
        linarith
      simp only [smul_eq_mul]
      exact mul_le_mul hφ hsech (sq_nonneg _) (normalPdf_pos z).le
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul] at h1
    have hba : b - a = 4 / x₁ := by simp only [a, b]; ring
    rw [hba] at h1
    exact h1.trans (setIntegral_le_integral (s := Icc a b) hint_full (ae_of_all _ fun z => by
      simp only [smul_eq_mul]; exact mul_nonneg (normalPdf_pos z).le (sq_nonneg _)))
  have hnum : 1 < x₁ * (normalPdf 1 * sech 1 ^ 2) := by
    have he_lt : Real.exp 1 < 2.72 := by
      have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he_gt : 2.71 < Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have heinv : Real.exp (-1) < 0.37 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have hcosh_lt : Real.cosh 1 < 1.55 := by rw [Real.cosh_eq]; linarith
    have hsech_gt : 0.4 < sech 1 ^ 2 := by
      unfold sech
      rw [inv_pow, lt_inv_comm₀ (by norm_num) (sq_pos_of_pos (Real.cosh_pos 1))]
      nlinarith [Real.cosh_pos 1]
    have hexp_half : 0.6 < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have h := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hφ1_gt : 0.23 < normalPdf 1 := by
      rw [normalPdf_formula]
      have : (Real.sqrt (2 * Real.pi))⁻¹ = peakDensity := rfl
      rw [this, one_pow, mul_one]
      have hc := peakDensity_gt
      nlinarith
    have hprod : 0.092 < normalPdf 1 * sech 1 ^ 2 := by nlinarith
    have hpos_prod : 0 < normalPdf 1 * sech 1 ^ 2 := by linarith
    nlinarith
  have hmul : x₁ * (normalPdf 1 * sech 1 ^ 2) ≤
      x₁ ^ 2 / 4 * ∫ z, gaussianPDFReal 0 1 z • sech (x₁ / 2 * (d + z)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ x₁ ^ 2 / 4 by positivity)
    have hsimp : x₁ ^ 2 / 4 * (4 / x₁ * (normalPdf 1 * sech 1 ^ 2)) =
        x₁ * (normalPdf 1 * sech 1 ^ 2) := by field_simp [hx₁0.ne']
    linarith
  linarith

private lemma continuousOn_binCenter_diag {E : ℝ} (hE : 0 < E) :
    ContinuousOn (fun x₁ => binCenter x₁ (E / x₁)) (Ioi E) := by
  unfold binCenter
  refine (continuous_id.div_const 2).continuousOn.add ?_
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx => (hE.trans hx).ne')
  refine ContinuousOn.log ?_ (fun x hx => ?_)
  · refine (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun x hx => (hE.trans hx).ne'))).div
      (continuousOn_const.div continuousOn_id (fun x hx => (hE.trans hx).ne'))
      (fun x hx => (div_pos hE (hE.trans hx)).ne')
  · exact (div_pos (sub_pos.mpr ((div_lt_one (hE.trans hx)).mpr hx)) (div_pos hE (hE.trans hx))).ne'

private lemma continuousOn_binInfoDens_diag {E : ℝ} (hE : 0 < E) {y : ℝ → ℝ}
    (hy : ContinuousOn y (Ioi E)) :
    ContinuousOn (fun x₁ => binInfoDens x₁ (E / x₁) (y x₁)) (Ioi E) := by
  have hc_center := continuousOn_binCenter_diag hE
  intro x₀ hx₀
  set a := (E + x₀) / 2
  set b := x₀ + 1
  have haE : E < a := by simp only [a]; linarith [mem_Ioi.mp hx₀]
  have hax0 : a < x₀ := by simp only [a]; linarith [mem_Ioi.mp hx₀]
  have hx0b : x₀ < b := by simp only [b]; linarith
  have hsub : Icc a b ⊆ Ioi E := fun x hx => haE.trans_le hx.1
  have hcont_ab : ContinuousOn (fun x₁ => binInfoDens x₁ (E / x₁) (y x₁)) (Icc a b) := by
    have heq_ab : EqOn (fun x₁ => binInfoDens x₁ (E / x₁) (y x₁))
        (fun x₁ => y x₁ ^ 2 / 2 - Real.log (1 - E / x₁) -
          ∫ z, Real.log (1 + Real.exp (x₁ * (y x₁ - binCenter x₁ (E / x₁) + z))) ∂noise) (Icc a b) :=
      fun x₁ hx₁ => binInfoDens_eq (hE.trans (hsub hx₁)) (div_pos hE (hE.trans (hsub hx₁)))
        ((div_lt_one (hE.trans (hsub hx₁))).mpr (hsub hx₁)) (y x₁)
    refine ContinuousOn.congr ?_ heq_ab
    have hy_ab : ContinuousOn y (Icc a b) := hy.mono hsub
    have hc_ab : ContinuousOn (fun x₁ => binCenter x₁ (E / x₁)) (Icc a b) := hc_center.mono hsub
    have hs_ab : ContinuousOn (fun x₁ => y x₁ - binCenter x₁ (E / x₁)) (Icc a b) := hy_ab.sub hc_ab
    obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_ab
    have hb0 : 0 < b := hE.trans (haE.trans (hax0.trans hx0b))
    have hint_cont : ContinuousOn
        (fun x₁ => ∫ z, Real.log (1 + Real.exp (x₁ * (y x₁ - binCenter x₁ (E / x₁) + z))) ∂noise) (Icc a b) := by
      refine continuousOn_of_dominated
        (bound := fun z => Real.log 2 + b * (max Ms 0 + |z|))
        (fun x₁ hx₁ => (integrable_log_one_add_exp_noise (hE.trans (hsub hx₁)) _).aestronglyMeasurable)
        (fun x₁ hx₁ => ae_of_all _ fun z => ?_)
        ((integrable_const _).add (((integrable_const _).add integrable_noise_id.abs).const_mul b))
        (ae_of_all _ fun z => ContinuousOn.log
          (continuousOn_const.add (Real.continuous_exp.comp_continuousOn
            (continuousOn_id.mul (hs_ab.add continuousOn_const))))
          (fun t _ => (by positivity : 0 < 1 + Real.exp (t * (y t - binCenter t (E / t) + z))).ne'))
      have hpos : 0 ≤ Real.log (1 + Real.exp (x₁ * (y x₁ - binCenter x₁ (E / x₁) + z))) :=
        Real.log_nonneg (by linarith [Real.exp_pos (x₁ * (y x₁ - binCenter x₁ (E / x₁) + z))])
      rw [Real.norm_of_nonneg hpos]
      have hx₁_pos : 0 < x₁ := hE.trans (hsub hx₁)
      have hMs' : |y x₁ - binCenter x₁ (E / x₁)| ≤ max Ms 0 := by
        have := hMs x₁ hx₁
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hsz : |y x₁ - binCenter x₁ (E / x₁) + z| ≤ max Ms 0 + |z| :=
        (abs_add_le _ _).trans (add_le_add hMs' le_rfl)
      have harg : x₁ * (y x₁ - binCenter x₁ (E / x₁) + z) ≤ b * (max Ms 0 + |z|) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hx₁_pos.le).trans
          (mul_le_mul hx₁.2 hsz (abs_nonneg _) hb0.le)
      have hsum : 1 + Real.exp (x₁ * (y x₁ - binCenter x₁ (E / x₁) + z)) ≤
          2 * Real.exp (b * (max Ms 0 + |z|)) := by
        have h1 : (1 : ℝ) ≤ Real.exp (b * (max Ms 0 + |z|)) :=
          Real.one_le_exp (mul_nonneg hb0.le (add_nonneg (le_max_right _ _) (abs_nonneg _)))
        linarith [Real.exp_le_exp.mpr harg]
      have hlog := Real.log_le_log (by positivity) hsum
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
      exact hlog
    refine (((hy_ab.pow 2).div_const 2).sub ?_).sub hint_cont
    refine ContinuousOn.log (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun x hx => (hE.trans (hsub hx)).ne'))) (fun x hx => ?_)
    exact (sub_pos.mpr ((div_lt_one (hE.trans (hsub hx))).mpr (hsub hx))).ne'
  exact (hcont_ab.continuousAt (Icc_mem_nhds hax0 hx0b)).continuousWithinAt

/-- Continuity of `x₁ ↦ binExcessDeriv x₁ (E / x₁) x₁` on `(E, ∞)` for fixed `E > 0`. -/
lemma continuousOn_binExcessDeriv_diag {E : ℝ} (hE : 0 < E) :
    ContinuousOn (fun x₁ => binExcessDeriv x₁ (E / x₁) x₁) (Ioi E) := by
  have hc_d : ContinuousOn (fun x₁ => x₁ - binCenter x₁ (E / x₁)) (Ioi E) :=
    continuousOn_id.sub (continuousOn_binCenter_diag hE)
  have hc_sig : ContinuousOn (fun x₁ => ∫ z, sigmoid (x₁ * (x₁ - binCenter x₁ (E / x₁) + z)) ∂noise) (Ioi E) := by
    refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
      (fun x₁ _ => (continuous_sigmoid.comp (continuous_const.mul (continuous_const.add continuous_id))).aestronglyMeasurable)
      (fun x₁ _ => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (sigmoid_pos _).le]; exact sigmoid_le_one _)
      (integrable_const 1) (ae_of_all _ fun z =>
        continuous_sigmoid.comp_continuousOn (continuousOn_id.mul (hc_d.add continuousOn_const)))
  have hc_lam : ContinuousOn (fun x₁ => binLambda x₁ (E / x₁)) (Ioi E) := by
    unfold binLambda
    exact ((continuousOn_binInfoDens_diag hE continuousOn_id).sub
      (continuousOn_binInfoDens_diag hE continuousOn_const)).div
      continuousOn_id (fun x hx => (hE.trans hx).ne')
  unfold binExcessDeriv
  exact (continuousOn_id.sub (continuousOn_id.mul hc_sig)).sub hc_lam

/-- Tail of the Gaussian ramp: for `τ ≥ 0`, `0 ≤ ramp (-τ) ≤ normalPdf τ`. -/
lemma ramp_neg_le_normalPdf {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ ramp (-τ) ∧ ramp (-τ) ≤ normalPdf τ := by
  refine ⟨ramp_nonneg (-τ), ?_⟩
  unfold ramp
  rw [normalPdf_neg]
  have h1 : 0 ≤ τ * normalCdf (-τ) := mul_nonneg hτ (normalCdf_pos _).le
  linarith

private lemma binExcessDeriv_hi_neg {E a_hi : ℝ} (hE0 : 0 < E) (ha_ge : 40 ≤ a_hi)
    (hE_small : E ≤ 1 / 100) (hl1 : -Real.log (1 - E / a_hi) ≤ 1 / 100)
    (hhi_d1 : 3 ≤ a_hi * (a_hi - binCenter a_hi (E / a_hi)))
    (hhi_d2 : a_hi * (a_hi - binCenter a_hi (E / a_hi)) ≤ 6) :
    binExcessDeriv a_hi (E / a_hi) a_hi < 0 := by
  have hapx := binExcessDeriv_at_x1_approx (x₁ := a_hi) (p := E / a_hi) (by linarith)
    (div_pos hE0 (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
  have herr : (2 - Real.log (1 - E / a_hi)) / a_hi ≤ 0.11 := by
    rw [div_le_iff₀ (by linarith : 0 < a_hi)]; linarith
  set d := a_hi - binCenter a_hi (E / a_hi)
  have hd_lo : 3 / a_hi ≤ d := (div_le_iff₀ (by linarith : 0 < a_hi)).mpr (by linarith)
  have hd_hi : d ≤ 6 / a_hi := (le_div_iff₀ (by linarith : 0 < a_hi)).mpr (by linarith)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_lo
  have hd_le_half : d ≤ 3 / 10 := by
    have : 6 / a_hi ≤ 3 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hcdf_ge : 2.7 * peakDensity ≤ a_hi * (normalCdf d - 1 / 2) := by
    have h1 := normalCdf_ge_of_nonneg hd_pos.le
    have h2 : 0.9 * d ≤ d - d ^ 3 / 6 := by nlinarith [sq_nonneg d]
    have h3 : 0.9 * peakDensity * d ≤ normalCdf d - 1 / 2 := by nlinarith [peakDensity_pos]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ a_hi)
    have h5 : 2.7 * peakDensity ≤ a_hi * (0.9 * peakDensity * d) := by
      have : 3 ≤ a_hi * d := hhi_d1
      nlinarith [peakDensity_pos]
    linarith
  have hramp_le : ramp d ≤ peakDensity + 3 / 10 := by
    unfold ramp
    have : d * normalCdf d ≤ d := mul_le_of_le_one_right hd_pos.le (normalCdf_le_one d)
    linarith [normalPdf_le d]
  have hc := peakDensity_gt
  linarith [(abs_le.mp hapx).2]

private lemma plateau_x1_xd_bound {E s x₁ : ℝ} (hE0 : 0 < E) (hs40 : 40 ≤ s)
    (hsq : s ^ 2 / 2 = -Real.log E) (hls_nn : 0 ≤ Real.log s) (hls_le : Real.log s ≤ s / 4)
    (hx1_lo : s + Real.log s / s ≤ x₁) (hx1_hi : x₁ ≤ s + (Real.log s + 4) / s)
    (hl0 : 0 ≤ -Real.log (1 - E / x₁)) (hl1 : -Real.log (1 - E / x₁) ≤ 1 / 100)
    (hxd_eq : x₁ * (x₁ - binCenter x₁ (E / x₁)) =
      x₁ ^ 2 / 2 - Real.log x₁ - s ^ 2 / 2 - Real.log (1 - E / x₁)) :
    |x₁ * (x₁ - binCenter x₁ (E / x₁))| ≤ 6 := by
  have hs0 : 0 < s := by linarith
  set a_lo := s + Real.log s / s
  set a_hi := s + (Real.log s + 4) / s
  have halo_ge : 40 ≤ a_lo := by simp only [a_lo]; linarith [div_nonneg hls_nn hs0.le]
  have hx1_pos : 0 < x₁ := by linarith
  have hahi_le : a_hi ≤ s + 1 := by
    simp only [a_hi]
    have : (Real.log s + 4) / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    linarith
  rw [hxd_eq]
  have hlog_ge : Real.log s ≤ Real.log x₁ := Real.log_le_log hs0 (by
    have : s ≤ a_lo := by simp only [a_lo]; linarith [div_nonneg hls_nn hs0.le]
    linarith)
  have hlog_le : Real.log x₁ ≤ Real.log s + 1 / s := by
    have h1 : x₁ ≤ s * (1 + 1 / s) := by
      have : s * (1 + 1 / s) = s + 1 := by field_simp [hs0.ne']
      linarith
    have h2 := Real.log_le_log hx1_pos h1
    rw [Real.log_mul hs0.ne' (by positivity)] at h2
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / s by positivity)]
  have hsq_ge : Real.log s ≤ x₁ ^ 2 / 2 - s ^ 2 / 2 := by
    have h1 : a_lo ^ 2 / 2 - s ^ 2 / 2 = Real.log s + (Real.log s / s) ^ 2 / 2 := by
      simp only [a_lo]; field_simp [hs0.ne']; ring
    have h2 : a_lo ^ 2 ≤ x₁ ^ 2 := by nlinarith [halo_ge, hx1_lo]
    have h3 : 0 ≤ (Real.log s / s) ^ 2 / 2 := by positivity
    linarith
  have hsq_le : x₁ ^ 2 / 2 - s ^ 2 / 2 ≤ Real.log s + 4 + 1 / 2 := by
    have h1 : a_hi ^ 2 / 2 - s ^ 2 / 2 = Real.log s + 4 + ((Real.log s + 4) / s) ^ 2 / 2 := by
      simp only [a_hi]; field_simp [hs0.ne']; ring
    have h2 : x₁ ^ 2 ≤ a_hi ^ 2 := by nlinarith [hx1_pos, hx1_hi]
    have hq_le : (Real.log s + 4) / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    have hq_nn : 0 ≤ (Real.log s + 4) / s := div_nonneg (by linarith) hs0.le
    have hq_sq : ((Real.log s + 4) / s) ^ 2 ≤ 1 := by nlinarith
    linarith
  have h1s : 1 / s ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hs40
  rw [abs_le]; constructor <;> linarith

private lemma plateau_small_mean_x1 {E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ Real.exp (-800)) :
    let s := level E
    ∃ x₁ ∈ Icc (s + Real.log s / s) (s + (Real.log s + 4) / s),
      binExcessDeriv x₁ (E / x₁) x₁ = 0 ∧
      |x₁ * (x₁ - binCenter x₁ (E / x₁))| ≤ 6 ∧
      0 ≤ -Real.log (1 - E / x₁) ∧ -Real.log (1 - E / x₁) ≤ 1 / 100 := by
  intro s
  have hE_le1 : E ≤ 1 := hE1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hs40 : 40 ≤ s := by
    have hlog := Real.log_le_log hE0 hE1
    rw [Real.log_exp] at hlog
    apply Real.le_sqrt_of_sq_le
    rw [one_div, Real.log_inv]; linarith
  have hs0 : 0 < s := by linarith
  have hsq : s ^ 2 / 2 = -Real.log E := level_sq hE0 hE_le1
  have hls_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hls_le : Real.log s ≤ s / 4 := by
    have h8 : Real.log 8 ≤ 3 := by
      have : (8 : ℝ) ≤ Real.exp 3 := by
        have := Real.sum_le_exp_of_nonneg (x := 3) (by norm_num) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      exact (Real.log_le_log (by norm_num) this).trans (by rw [Real.log_exp])
    have h8' : Real.log s = Real.log (s / 8) + Real.log 8 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have hlog8 : Real.log (s / 8) ≤ s / 8 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hE_small : E ≤ 1 / 100 := by
    refine hE1.trans ?_
    rw [show (-800 : ℝ) = -(800 : ℝ) by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (800 : ℝ)]
  set a_lo := s + Real.log s / s
  set a_hi := s + (Real.log s + 4) / s
  have halo_ge : 40 ≤ a_lo := by simp only [a_lo]; linarith [div_nonneg hls_nn hs0.le]
  have hahi_gt : a_lo < a_hi := by
    simp only [a_lo, a_hi]; rw [add_div]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hs0]
  have hahi_le : a_hi ≤ s + 1 := by
    simp only [a_hi]
    have : (Real.log s + 4) / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    linarith
  have hxd_id : ∀ x₁ ∈ Icc a_lo a_hi,
      x₁ * (x₁ - binCenter x₁ (E / x₁)) =
        x₁ ^ 2 / 2 - Real.log x₁ - s ^ 2 / 2 - Real.log (1 - E / x₁) := by
    intro x₁ hx₁
    have hx₁_pos : 0 < x₁ := by linarith [hx₁.1]
    have hp_lt1 : E / x₁ < 1 := (div_lt_one hx₁_pos).mpr (by linarith [hx₁.1])
    have hrat : (1 - E / x₁) / (E / x₁) = (1 - E / x₁) * x₁ / E := by
      field_simp [hx₁_pos.ne', hE0.ne']
    unfold binCenter
    rw [hrat, Real.log_div (mul_pos (sub_pos.mpr hp_lt1) hx₁_pos).ne' hE0.ne',
      Real.log_mul (sub_pos.mpr hp_lt1).ne' hx₁_pos.ne']
    have hlogE : Real.log E = -(s ^ 2 / 2) := by linarith
    rw [hlogE]
    field_simp [hx₁_pos.ne']
    ring
  have hlog1p : ∀ x₁ ∈ Icc a_lo a_hi,
      0 ≤ -Real.log (1 - E / x₁) ∧ -Real.log (1 - E / x₁) ≤ 1 / 100 := by
    intro x₁ hx₁
    have hx₁_pos : 0 < x₁ := by linarith [hx₁.1]
    have hp_le : E / x₁ ≤ 1 / 4000 := by rw [div_le_iff₀ hx₁_pos]; linarith [hx₁.1]
    constructor
    · linarith [Real.log_nonpos (show 0 ≤ 1 - E / x₁ by linarith)
        (show 1 - E / x₁ ≤ 1 by linarith [div_pos hE0 hx₁_pos])]
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 - E / x₁)⁻¹ by
          exact inv_pos.mpr (by linarith))
      rw [Real.log_inv] at h1
      have h2 : (1 - E / x₁)⁻¹ - 1 ≤ 1 / 100 := by
        set u := E / x₁
        have hu1 : 1 - u ≠ 0 := by linarith
        have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hu1]; ring
        rw [heq, div_le_iff₀ (by linarith)]; linarith
      linarith
  have hlo_d : |a_lo * (a_lo - binCenter a_lo (E / a_lo))| ≤ 1 / 4 := by
    rw [hxd_id a_lo ⟨le_rfl, hahi_gt.le⟩]
    have hlog_ge : Real.log s ≤ Real.log a_lo :=
      Real.log_le_log hs0 (by simp only [a_lo]; linarith [div_nonneg hls_nn hs0.le])
    have hlog_le : Real.log a_lo ≤ Real.log s + Real.log s / s ^ 2 := by
      have h1 : a_lo = s * (1 + Real.log s / s ^ 2) := by simp only [a_lo]; field_simp [hs0.ne']
      rw [h1, Real.log_mul hs0.ne' (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log s / s ^ 2 by positivity)]
    have hsq_lo : a_lo ^ 2 / 2 - s ^ 2 / 2 = Real.log s + (Real.log s / s) ^ 2 / 2 := by
      simp only [a_lo]; field_simp [hs0.ne']; ring
    have hls_s : Real.log s / s ≤ 1 / 4 := (div_le_iff₀ hs0).mpr (by linarith)
    have hls_sq : (Real.log s / s) ^ 2 / 2 ≤ 1 / 32 := by nlinarith [div_nonneg hls_nn hs0.le]
    have hls_sq0 : 0 ≤ (Real.log s / s) ^ 2 / 2 := by positivity
    have hls_s2 : Real.log s / s ^ 2 ≤ 1 / 160 := by
      rw [div_le_iff₀ (sq_pos_of_pos hs0)]; nlinarith
    obtain ⟨hl0, hl1⟩ := hlog1p a_lo ⟨le_rfl, hahi_gt.le⟩
    rw [abs_le]; constructor <;> linarith
  have hhi_d : 3 ≤ a_hi * (a_hi - binCenter a_hi (E / a_hi)) ∧
      a_hi * (a_hi - binCenter a_hi (E / a_hi)) ≤ 6 := by
    rw [hxd_id a_hi ⟨hahi_gt.le, le_rfl⟩]
    have hlog_ge : Real.log s ≤ Real.log a_hi :=
      Real.log_le_log hs0 (by simp only [a_hi]; linarith [div_pos (by linarith : 0 < Real.log s + 4) hs0])
    have hlog_le : Real.log a_hi ≤ Real.log s + 1 / s := by
      have h1 : a_hi ≤ s * (1 + 1 / s) := by
        have : s * (1 + 1 / s) = s + 1 := by field_simp [hs0.ne']
        linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_mul hs0.ne' (by positivity)] at h2
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / s by positivity)]
    have hsq_hi : a_hi ^ 2 / 2 - s ^ 2 / 2 = Real.log s + 4 + ((Real.log s + 4) / s) ^ 2 / 2 := by
      simp only [a_hi]; field_simp [hs0.ne']; ring
    have hq_le : (Real.log s + 4) / s ≤ 1 := (div_le_one hs0).mpr (by linarith)
    have hq_nn : 0 ≤ (Real.log s + 4) / s := div_nonneg (by linarith) hs0.le
    have hq_sq : ((Real.log s + 4) / s) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have hq_sq0 : 0 ≤ ((Real.log s + 4) / s) ^ 2 / 2 := by positivity
    have h1s : 1 / s ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hs40
    obtain ⟨hl0, hl1⟩ := hlog1p a_hi ⟨hahi_gt.le, le_rfl⟩
    constructor <;> linarith
  have hpos_lo : 0 < binExcessDeriv a_lo (E / a_lo) a_lo := by
    have hapx := binExcessDeriv_at_x1_approx (x₁ := a_lo) (p := E / a_lo) (by linarith)
      (div_pos hE0 (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    obtain ⟨hl0, hl1⟩ := hlog1p a_lo ⟨le_rfl, hahi_gt.le⟩
    have herr : (2 - Real.log (1 - E / a_lo)) / a_lo ≤ 0.11 := by
      rw [div_le_iff₀ (by linarith : 0 < a_lo)]; linarith
    set d := a_lo - binCenter a_lo (E / a_lo)
    have hd_abs : |d| ≤ 1 / (4 * a_lo) := by
      have : |a_lo * d| = a_lo * |d| := by rw [abs_mul, abs_of_pos (by linarith : 0 < a_lo)]
      rw [this] at hlo_d
      rw [le_div_iff₀ (by positivity)]; linarith
    have hramp_ge : peakDensity - 1 / 160 ≤ ramp d := by
      have hrg := rampGap_nonneg d; unfold rampGap at hrg
      have h2 : 1 / (4 * a_lo) ≤ 1 / 80 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [(abs_le.mp hd_abs).1]
    have hcdf_le : a_lo * (normalCdf d - 1 / 2) ≤ peakDensity / 4 := by
      have hlip : normalCdf d - 1 / 2 ≤ peakDensity * |d| := by
        rcases le_or_gt d 0 with hd0 | hd0
        · have hmono : Monotone normalCdf := monotone_of_deriv_nonneg
            (fun x => (hasDerivAt_normalCdf x).differentiableAt)
            (fun x => by rw [(hasDerivAt_normalCdf x).deriv]; exact (normalPdf_pos x).le)
          have : normalCdf d ≤ normalCdf 0 := hmono hd0
          rw [normalCdf_zero] at this
          linarith [mul_nonneg peakDensity_pos.le (abs_nonneg d)]
        · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope normalCdf hd0
            (fun t _ => (hasDerivAt_normalCdf t).continuousAt.continuousWithinAt)
            (fun t _ => (hasDerivAt_normalCdf t).differentiableAt.differentiableWithinAt)
          rw [(hasDerivAt_normalCdf ξ).deriv, normalCdf_zero, sub_zero, eq_div_iff hd0.ne'] at hξ
          rw [abs_of_pos hd0]
          nlinarith [normalPdf_le ξ]
      have h1 := mul_le_mul_of_nonneg_left hlip (by linarith : 0 ≤ a_lo)
      have h2 : a_lo * (peakDensity * |d|) ≤ peakDensity / 4 := by
        have : a_lo * |d| ≤ 1 / 4 := by
          have := (le_div_iff₀ (by positivity : 0 < 4 * a_lo)).mp hd_abs; linarith
        nlinarith [peakDensity_pos]
      linarith
    have hc := peakDensity_gt
    linarith [(abs_le.mp hapx).1]
  have hneg_hi : binExcessDeriv a_hi (E / a_hi) a_hi < 0 :=
    binExcessDeriv_hi_neg hE0 (by linarith) hE_small (hlog1p a_hi ⟨hahi_gt.le, le_rfl⟩).2 hhi_d.1 hhi_d.2
  have hcont_diag : ContinuousOn (fun x₁ => binExcessDeriv x₁ (E / x₁) x₁) (Icc a_lo a_hi) :=
    (continuousOn_binExcessDeriv_diag hE0).mono (fun x hx => by show E < x; linarith [hx.1])
  obtain ⟨x₁, ⟨hx1_lo, hx1_hi⟩, hx1_eq⟩ := intermediate_value_Icc' hahi_gt.le hcont_diag
    ⟨hneg_hi.le, hpos_lo.le⟩
  obtain ⟨hl0, hl1⟩ := hlog1p x₁ ⟨hx1_lo, hx1_hi⟩
  have hxd_bound : |x₁ * (x₁ - binCenter x₁ (E / x₁))| ≤ 6 :=
    plateau_x1_xd_bound hE0 hs40 hsq hls_nn hls_le hx1_lo hx1_hi hl0 hl1 (hxd_id x₁ ⟨hx1_lo, hx1_hi⟩)
  exact ⟨x₁, ⟨hx1_lo, hx1_hi⟩, hx1_eq, hxd_bound, hl0, hl1⟩

private lemma plateau_small_mean_x2_bound {x₁ p : ℝ} (hx1_ge40 : 40 ≤ x₁)
    (hp0 : 0 < p) (hp_lt_half : p < 1 / 2)
    (hxd_bound : |x₁ * (x₁ - binCenter x₁ p)| ≤ 6)
    (hl0 : 0 ≤ -Real.log (1 - p)) (hl1 : -Real.log (1 - p) ≤ 1 / 100)
    (hx1_eq : binExcessDeriv x₁ p x₁ = 0)
    (hd2_neg : binExcessDeriv2 x₁ p x₁ < 0) :
    ∃ x₂ : ℝ, x₁ < x₂ ∧
      (∀ A ∈ Icc x₁ x₂, IsUniqueOptimal (Icc 0 A) (p * x₁) (twoLevel x₁ p)) ∧
      (∀ A > x₂, info (twoLevel x₁ p) < capPeak A (p * x₁)) ∧
      |x₂ - (2 * x₁ - 4 * peakDensity)| ≤ 100 / x₁ := by
  have hx1_pos : 0 < x₁ := by linarith
  have hp_lt1 : p < 1 := by linarith
  set d := x₁ - binCenter x₁ p
  have hd_abs : |d| ≤ 1 / 2 := by
    have : |x₁ * d| = x₁ * |d| := by rw [abs_mul, abs_of_pos hx1_pos]
    rw [this] at hxd_bound
    nlinarith
  obtain ⟨hneg_0x1, x₂, hx1_lt_x2, hneg_x1x2, hx2_eq, _, hpos_gt_x2⟩ :=
    plateau_excess_sign hx1_pos hp0 hp_lt_half hx1_eq hd2_neg
  obtain ⟨x₂', hx1_lt_x2', huniq', _, hstrict', _⟩ :=
    plateau_criterion hx1_pos hp0 hp_lt_half hx1_eq hd2_neg
  have hx2_eq' : x₂' = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set A := (x₂' + x₂) / 2
      have hA_gt : x₂' < A := by simp only [A]; linarith
      have hA_lt : A < x₂ := by simp only [A]; linarith
      have h1 := hstrict' A hA_gt
      have hfeas : Feasible (Icc 0 A) (p * x₁) (twoLevel x₁ p) :=
        twoLevel_feasible hp0.le hp_lt1.le ⟨le_rfl, by linarith⟩ ⟨hx1_pos.le, by linarith⟩ le_rfl
      have hdens : dens (twoLevel x₁ p) = twoDensity x₁ p := funext (dens_twoLevel hp0.le hp_lt1.le)
      have hopt := unique_optimal_of_affine (S := Icc 0 A) (fun _ hx => hx.1) hfeas
        (binInfoDens_nonneg hp0.le hp_lt1 0) (binLambda_pos hx1_pos hp0 hp_lt_half).le
        (fun x hx => by
          rw [hdens]
          have hex : binExcess x₁ p x ≤ 0 := by
            rcases eq_or_lt_of_le hx.1 with rfl | hx0
            · rw [binExcess_zero]
            · rcases lt_trichotomy x x₁ with h1' | rfl | h1'
              · exact (hneg_0x1 x ⟨hx0, h1'⟩).le
              · rw [binExcess_at_x₁ hx1_pos.ne']
              · exact (hneg_x1x2 x ⟨h1', hx.2.trans_lt hA_lt⟩).le
          have : binInfoDens x₁ p x - binLambda x₁ p * x - binInfoDens x₁ p 0 ≤ 0 := hex
          change binInfoDens x₁ p x ≤ binInfoDens x₁ p 0 + binLambda x₁ p * x
          linarith)
        (info_twoLevel_eq_affine hx1_pos hp0.le hp_lt1)
      exact h1.ne hopt.2.1
    · have hopt := (huniq' x₂' ⟨hx1_lt_x2'.le, le_rfl⟩).2.1
      have hfeas' : Feasible (Icc 0 x₂') (p * x₁) (twoLevel x₁ p) :=
        twoLevel_feasible hp0.le hp_lt1.le ⟨le_rfl, by linarith⟩ ⟨hx1_pos.le, hx1_lt_x2'.le⟩ le_rfl
      have hx2'_pos : 0 < x₂' := by linarith
      set q := p * x₁ / x₂'
      have hq0 : 0 < q := div_pos (mul_pos hp0 hx1_pos) hx2'_pos
      have hq1 : q < 1 := (div_lt_one hx2'_pos).mpr (by nlinarith)
      have hQfeas : Feasible (Icc 0 x₂') (p * x₁) (twoLevel x₂' q) :=
        twoLevel_feasible hq0.le hq1.le ⟨le_rfl, hx2'_pos.le⟩ ⟨hx2'_pos.le, le_rfl⟩
          (by simp only [q]; rw [div_mul_cancel₀ _ hx2'_pos.ne'])
      have hkkt := kkt_necessary hfeas' hQfeas hopt.ge
        (by rw [hopt]; exact capPeak_ne_top x₂' (p * x₁))
      have hdens : dens (twoLevel x₁ p) = twoDensity x₁ p := funext (dens_twoLevel hp0.le hp_lt1.le)
      rw [twoLevel_lintegral, hdens, info_twoLevel_eq_affine hx1_pos hp0.le hp_lt1] at hkkt
      have h0 : 0 ≤ divergence (twoDensity x₁ p) 0 := binInfoDens_nonneg hp0.le hp_lt1 0
      have hA_nn : 0 ≤ divergence (twoDensity x₁ p) x₂' := binInfoDens_nonneg hp0.le hp_lt1 x₂'
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hq0.le,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) h0) (mul_nonneg hq0.le hA_nn)] at hkkt
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by
        have h0' : 0 ≤ binInfoDens x₁ p 0 := h0
        have := (binLambda_pos hx1_pos hp0 hp_lt_half).le
        nlinarith [mul_pos hp0 hx1_pos])).mp hkkt
      have hqA : q * x₂' = p * x₁ := div_mul_cancel₀ _ hx2'_pos.ne'
      have hposA : 0 < binExcess x₁ p x₂' := hpos_gt_x2 x₂' hgt
      have hdiff : q * binExcess x₁ p x₂' ≤ 0 := by
        unfold binExcess binInfoDens at *
        have h1 : (1 - q) * divergence (twoDensity x₁ p) 0 + q * divergence (twoDensity x₁ p) x₂' ≤
            divergence (twoDensity x₁ p) 0 + binLambda x₁ p * (q * x₂') := by rw [hqA]; exact hreal
        nlinarith
      linarith [mul_pos hq0 hposA]
  subst x₂'
  have happrox_h : ∀ Δ : ℝ, x₁ / 2 ≤ Δ → Δ ≤ 2 * x₁ →
      |binExcess x₁ p (x₁ + Δ) - (Δ ^ 2 / 2 - (x₁ / 2 - peakDensity) * Δ + peakDensity * x₁)| ≤ 34 := by
    intro Δ hΔ1 hΔ2
    have h1 := binInfoDens_approx hx1_pos hp0 hp_lt1 (x₁ + Δ)
    have h0_ge : 0 ≤ binInfoDens x₁ p 0 := binInfoDens_nonneg hp0.le hp_lt1 0
    have h0_le : binInfoDens x₁ p 0 ≤ -Real.log (1 - p) := binInfoDens_zero_le hp0.le hp_lt1
    set τ := Δ + d
    have hτ10 : 10 ≤ τ := by
      have := (abs_le.mp hd_abs).1
      simp only [τ]; linarith
    have hramp_τ : |ramp τ - τ| ≤ normalPdf τ := by
      have hneg := ramp_neg_le_normalPdf (by linarith : 0 ≤ τ)
      have hident : ramp τ - τ = ramp (-τ) := by rw [ramp_neg]
      rw [hident, abs_of_nonneg hneg.1]
      exact hneg.2
    have hφτ : x₁ * normalPdf τ ≤ 1 := by
      have hτ_ge : x₁ / 3 ≤ τ := by
        have := (abs_le.mp hd_abs).1
        simp only [τ]; linarith
      have hexp : τ ^ 2 / 2 ≤ Real.exp (τ ^ 2 / 2) := by linarith [Real.add_one_le_exp (τ ^ 2 / 2)]
      have hφ_le : normalPdf τ ≤ peakDensity / (τ ^ 2 / 2) := by
        rw [normalPdf_formula]
        have : (Real.sqrt (2 * Real.pi))⁻¹ = peakDensity := rfl
        rw [this, show -(1 / 2 : ℝ) * τ ^ 2 = -(τ ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left peakDensity_pos.le (by positivity) hexp
      have h1' : x₁ * normalPdf τ ≤ x₁ * (peakDensity / (τ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hφ_le hx1_pos.le
      have h2' : x₁ * (peakDensity / (τ ^ 2 / 2)) ≤ 1 := by
        have hc := peakDensity_lt
        rw [mul_div_assoc', div_le_one (by positivity)]
        nlinarith [sq_nonneg x₁]
      linarith
    have hlam_approx : |binLambda x₁ p - (x₁ / 2 - peakDensity)| ≤ 8 / x₁ := by
      have h1' := binInfoDens_approx hx1_pos hp0 hp_lt1 x₁
      have hlam1 : |binLambda x₁ p - (x₁ / 2 - ramp d)| ≤ (1 - Real.log (1 - p)) / x₁ := by
        have hrew : binLambda x₁ p - (x₁ / 2 - ramp d) =
            ((binInfoDens x₁ p x₁ - (x₁ ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp d)) -
              (Real.log (1 - p) + binInfoDens x₁ p 0)) / x₁ := by
          unfold binLambda; field_simp [hx1_pos.ne']; ring
        rw [hrew, abs_div, abs_of_pos hx1_pos]
        refine div_le_div_of_nonneg_right ?_ hx1_pos.le
        have h2 : |Real.log (1 - p) + binInfoDens x₁ p 0| ≤ -Real.log (1 - p) := by
          rw [abs_le]; constructor <;> linarith
        have h3 : 1 / x₁ ≤ 1 := (div_le_one hx1_pos).mpr (by linarith)
        linarith [abs_sub (binInfoDens x₁ p x₁ - (x₁ ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp d))
          (Real.log (1 - p) + binInfoDens x₁ p 0)]
      have hramp_d : |ramp d - peakDensity| ≤ |d| := by
        have h0' : ramp 0 = peakDensity := by unfold ramp; rw [zero_mul, zero_add, normalPdf_zero]
        rcases eq_or_ne d 0 with hd0 | hdne
        · rw [hd0, h0', sub_self, abs_zero]
        · rcases lt_or_gt_of_ne hdne with hlt | hgt
          · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope ramp hlt
              (fun t _ => (hasDerivAt_ramp t).continuousAt.continuousWithinAt)
              (fun t _ => (hasDerivAt_ramp t).differentiableAt.differentiableWithinAt)
            rw [(hasDerivAt_ramp ξ).deriv, h0', zero_sub, eq_div_iff (by linarith)] at hξ
            have hdif : ramp d - peakDensity = normalCdf ξ * d := by linarith
            rw [hdif, abs_mul, abs_of_pos (normalCdf_pos ξ)]
            exact mul_le_of_le_one_left (abs_nonneg d) (normalCdf_le_one ξ)
          · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope ramp hgt
              (fun t _ => (hasDerivAt_ramp t).continuousAt.continuousWithinAt)
              (fun t _ => (hasDerivAt_ramp t).differentiableAt.differentiableWithinAt)
            rw [(hasDerivAt_ramp ξ).deriv, h0', sub_zero, eq_div_iff hdne] at hξ
            have hdif : ramp d - peakDensity = normalCdf ξ * d := by linarith
            rw [hdif, abs_mul, abs_of_pos (normalCdf_pos ξ)]
            exact mul_le_of_le_one_left (abs_nonneg d) (normalCdf_le_one ξ)
      have hd_le : |d| ≤ 6 / x₁ := by
        have : |x₁ * d| = x₁ * |d| := by rw [abs_mul, abs_of_pos hx1_pos]
        rw [this] at hxd_bound
        rw [le_div_iff₀ hx1_pos]; linarith
      have htri : |binLambda x₁ p - (x₁ / 2 - peakDensity)| ≤
          |binLambda x₁ p - (x₁ / 2 - ramp d)| + |ramp d - peakDensity| := by
        have : binLambda x₁ p - (x₁ / 2 - peakDensity) =
            (binLambda x₁ p - (x₁ / 2 - ramp d)) - (ramp d - peakDensity) := by ring
        rw [this]; exact abs_sub _ _
      have hnum : (1 - Real.log (1 - p)) / x₁ ≤ 2 / x₁ :=
        div_le_div_of_nonneg_right (by linarith) hx1_pos.le
      have hsum8 : 2 / x₁ + 6 / x₁ = 8 / x₁ := by ring
      linarith
    have hrew : binExcess x₁ p (x₁ + Δ) - (Δ ^ 2 / 2 - (x₁ / 2 - peakDensity) * Δ + peakDensity * x₁) =
        (binInfoDens x₁ p (x₁ + Δ) - ((x₁ + Δ) ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp τ)) -
        x₁ * (ramp τ - τ) -
        (binLambda x₁ p - (x₁ / 2 - peakDensity)) * (x₁ + Δ) -
        (x₁ * d) - (Real.log (1 - p) + binInfoDens x₁ p 0) := by
      unfold binExcess
      simp only [τ, d]
      ring
    have h1_le : |binInfoDens x₁ p (x₁ + Δ) - ((x₁ + Δ) ^ 2 / 2 - Real.log (1 - p) - x₁ * ramp τ)| ≤ 1 := by
      have : x₁ + Δ - binCenter x₁ p = τ := by simp only [τ, d]; ring
      rw [← this]
      exact h1.trans ((div_le_one hx1_pos).mpr (by linarith))
    have h2_le : |x₁ * (ramp τ - τ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx1_pos]
      exact (mul_le_mul_of_nonneg_left hramp_τ hx1_pos.le).trans hφτ
    have h3_le : |(binLambda x₁ p - (x₁ / 2 - peakDensity)) * (x₁ + Δ)| ≤ 24 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < x₁ + Δ)]
      have h3x : x₁ + Δ ≤ 3 * x₁ := by linarith
      have := mul_le_mul hlam_approx h3x (by linarith) (by positivity)
      have hsimp : 8 / x₁ * (3 * x₁) = 24 := by field_simp [hx1_pos.ne']; ring
      linarith
    have h5_le : |Real.log (1 - p) + binInfoDens x₁ p 0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [hrew]
    have htri : ∀ a b c d e : ℝ, |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c - d - e| ≤ |a - b - c - d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_sub (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    exact (htri _ _ _ _ _).trans (by linarith)
  set Δ_lo := x₁ - 4 * peakDensity - 100 / x₁
  set Δ_hi := x₁ - 4 * peakDensity + 100 / x₁
  have h100x0 : 0 < 100 / x₁ := by positivity
  have h100x : 100 / x₁ ≤ 5 / 2 := by rw [div_le_div_iff₀ hx1_pos (by norm_num)]; linarith
  have hc_lt := peakDensity_lt
  have hc_gt := peakDensity_gt
  have hneg_lo : binExcess x₁ p (x₁ + Δ_lo) < 0 := by
    have hap := happrox_h Δ_lo (by simp only [Δ_lo]; linarith) (by simp only [Δ_lo]; linarith)
    have hmain : Δ_lo ^ 2 / 2 - (x₁ / 2 - peakDensity) * Δ_lo + peakDensity * x₁ =
        4 * peakDensity ^ 2 - (x₁ - 6 * peakDensity) / 2 * (100 / x₁) + (100 / x₁) ^ 2 / 2 := by
      simp only [Δ_lo]; ring
    have hlin : 46 ≤ (x₁ - 6 * peakDensity) / 2 * (100 / x₁) := by
      have : (x₁ - 6 * peakDensity) / 2 * (100 / x₁) = 50 - 300 * peakDensity / x₁ := by
        field_simp [hx1_pos.ne']; ring
      rw [this]
      have : 300 * peakDensity / x₁ ≤ 4 := by rw [div_le_iff₀ hx1_pos]; nlinarith
      linarith
    have hsq1 : (100 / x₁) ^ 2 / 2 ≤ 25 / 8 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 100) hx1_pos]
    have hc2 : 4 * peakDensity ^ 2 ≤ 1 := by nlinarith [peakDensity_pos]
    linarith [(abs_le.mp hap).2]
  have hpos_hi : 0 < binExcess x₁ p (x₁ + Δ_hi) := by
    have hap := happrox_h Δ_hi (by simp only [Δ_hi]; linarith) (by simp only [Δ_hi]; linarith)
    have hmain : Δ_hi ^ 2 / 2 - (x₁ / 2 - peakDensity) * Δ_hi + peakDensity * x₁ =
        4 * peakDensity ^ 2 + (x₁ - 6 * peakDensity) / 2 * (100 / x₁) + (100 / x₁) ^ 2 / 2 := by
      simp only [Δ_hi]; ring
    have hlin : 46 ≤ (x₁ - 6 * peakDensity) / 2 * (100 / x₁) := by
      have : (x₁ - 6 * peakDensity) / 2 * (100 / x₁) = 50 - 300 * peakDensity / x₁ := by
        field_simp [hx1_pos.ne']; ring
      rw [this]
      have : 300 * peakDensity / x₁ ≤ 4 := by rw [div_le_iff₀ hx1_pos]; nlinarith
      linarith
    have hsq1 : 0 ≤ (100 / x₁) ^ 2 / 2 := by positivity
    have hc2 : 0 ≤ 4 * peakDensity ^ 2 := by positivity
    linarith [(abs_le.mp hap).1]
  have hx2_gt : x₁ + Δ_lo < x₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hx2_eq; linarith
    · linarith [hpos_gt_x2 (x₁ + Δ_lo) hlt]
  have hx2_lt : x₂ < x₁ + Δ_hi := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hx2_eq; linarith
    · linarith [hneg_x1x2 (x₁ + Δ_hi) ⟨by simp only [Δ_hi]; linarith, hlt⟩]
  refine ⟨x₂, hx1_lt_x2, huniq', hstrict', ?_⟩
  rw [abs_le]
  simp only [Δ_lo, Δ_hi] at hx2_gt hx2_lt
  constructor <;> linarith

/-- **Theorem 2(2) (Analytic existence and low-`E` asymptotics of the peak-inactive plateau).** -/
theorem plateau_small_mean :
    ∃ E₀ > 0, ∃ K > 0, ∀ E : ℝ, 0 < E → E ≤ E₀ →
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ E / x₁ < 1 / 2 ∧ x₁ < x₂ ∧
        binExcessDeriv x₁ (E / x₁) x₁ = 0 ∧
        binExcessDeriv2 x₁ (E / x₁) x₁ < 0 ∧
        (∀ A ∈ Icc x₁ x₂, IsUniqueOptimal (Icc 0 A) E (twoLevel x₁ (E / x₁))) ∧
        (∀ A > x₂, info (twoLevel x₁ (E / x₁)) < capPeak A E) ∧
        |x₁ - (level E + Real.log (level E) / level E)| ≤ K / level E ∧
        |x₂ - (2 * x₁ - 4 * peakDensity)| ≤ K / level E ∧
        |(x₂ - x₁) - (level E - 4 * peakDensity + Real.log (level E) / level E)| ≤
          2 * K / level E := by
  refine ⟨Real.exp (-800), Real.exp_pos _, 100, by norm_num, fun E hE0 hE1 => ?_⟩
  set s := level E
  have hs40 : 40 ≤ s := by
    have hlog := Real.log_le_log hE0 hE1
    rw [Real.log_exp] at hlog
    apply Real.le_sqrt_of_sq_le
    rw [one_div, Real.log_inv]; linarith
  have hs0 : 0 < s := by linarith
  have hls_nn : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hE_small : E ≤ 1 / 100 := by
    refine hE1.trans ?_
    rw [show (-800 : ℝ) = -(800 : ℝ) by norm_num, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (800 : ℝ)]
  obtain ⟨x₁, ⟨hx1_lo, hx1_hi⟩, hx1_eq, hxd_bound, hl0, hl1⟩ := plateau_small_mean_x1 hE0 hE1
  have hs_le_x1 : s ≤ x₁ := by linarith [div_nonneg hls_nn hs0.le]
  have hx1_ge40 : 40 ≤ x₁ := hs40.trans hs_le_x1
  have hx1_pos : 0 < x₁ := by linarith
  set p := E / x₁
  have hp0 : 0 < p := div_pos hE0 hx1_pos
  have hp_lt_half : p < 1 / 2 := by simp only [p]; rw [div_lt_iff₀ hx1_pos]; linarith
  have hpx1 : p * x₁ = E := div_mul_cancel₀ E hx1_pos.ne'
  have hd_abs : |x₁ - binCenter x₁ p| ≤ 1 / 2 := by
    have : |x₁ * (x₁ - binCenter x₁ p)| = x₁ * |x₁ - binCenter x₁ p| := by
      rw [abs_mul, abs_of_pos hx1_pos]
    rw [this] at hxd_bound
    nlinarith
  have hd2_neg : binExcessDeriv2 x₁ p x₁ < 0 := binExcessDeriv2_at_x1_neg (by linarith) hd_abs
  obtain ⟨x₂, hx1_lt_x2, huniq', hstrict', hx2_x1⟩ :=
    plateau_small_mean_x2_bound hx1_ge40 hp0 hp_lt_half hxd_bound hl0 hl1 hx1_eq hd2_neg
  have hx1_err : |x₁ - (s + Real.log s / s)| ≤ 100 / s := by
    rw [abs_le]
    have h4 : (Real.log s + 4) / s - Real.log s / s = 4 / s := by ring
    have h4le : 4 / s ≤ 100 / s := div_le_div_of_nonneg_right (by norm_num) hs0.le
    constructor
    · linarith [div_pos (by norm_num : (0 : ℝ) < 100) hs0]
    · linarith
  have hx2_err : |x₂ - (2 * x₁ - 4 * peakDensity)| ≤ 100 / s :=
    hx2_x1.trans (div_le_div_of_nonneg_left (by norm_num) hs0 hs_le_x1)
  have hwidth_err : |(x₂ - x₁) - (s - 4 * peakDensity + Real.log s / s)| ≤ 2 * 100 / s := by
    have hrew : (x₂ - x₁) - (s - 4 * peakDensity + Real.log s / s) =
        (x₂ - (2 * x₁ - 4 * peakDensity)) + (x₁ - (s + Real.log s / s)) := by ring
    rw [hrew]
    calc _ ≤ |x₂ - (2 * x₁ - 4 * peakDensity)| + |x₁ - (s + Real.log s / s)| := abs_add_le _ _
      _ ≤ 100 / s + 100 / s := add_le_add hx2_err hx1_err
      _ = 2 * 100 / s := by ring
  refine ⟨x₁, x₂, hx1_pos, hp_lt_half, hx1_lt_x2, hx1_eq, hd2_neg,
    fun A hA => by have h := huniq' A hA; rwa [hpx1] at h,
    fun A hA => by have h := hstrict' A hA; rwa [hpx1] at h,
    hx1_err, hx2_err, hwidth_err⟩

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
