import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AirySignConverse

/-!
# Theorem 1, Part I (Main Theorem): Sharp 1-D Airy Sign-Uncertainty Converse

This module assembles Steps 1–4 of the proof of Theorem 1 Part I (`thm:airy`) using the
machinery from `AirySignConverse`, `AiryHeatKernel`, and `FourierLaplace`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Helper: Continuous `L¹` function with vanishing Fourier transform is identically zero -/

/-- If `f : ℝ → ℝ` is continuous and `L¹(ℝ)` and `∫ τ, exp(ivτ) f(τ) dτ = 0` for all `v : ℝ`,
then `f τ = 0` for all `τ : ℝ`. -/
lemma continuous_eq_zero_of_fourier_eq_zero {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume)
    (h0 : ∀ v : ℝ, ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * (f τ : ℂ) = 0) :
    ∀ τ : ℝ, f τ = 0 := by
  let fpos : ℝ → ℝ := fun τ => max (f τ) 0
  let fneg : ℝ → ℝ := fun τ => max (-f τ) 0
  have hfpos_int : Integrable fpos volume := hf_int.pos_part
  have hfneg_int : Integrable fneg volume := hf_int.neg_part
  let μ₁ : Measure ℝ := volume.withDensity (fun τ => ENNReal.ofReal (fpos τ))
  let μ₂ : Measure ℝ := volume.withDensity (fun τ => ENNReal.ofReal (fneg τ))
  haveI : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hfpos_int.2
  haveI : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hfneg_int.2
  have hfour : ∀ v : ℝ,
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
        (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂) = 0 := by
    intro v
    have h1 : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁ =
        ∫ τ : ℝ, (fpos τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (hf_cont.max continuous_const).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only [fpos]
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul]
    have h2 : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂ =
        ∫ τ : ℝ, (fneg τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) := by
      have hmeas_fneg : Measurable (fun τ => ENNReal.ofReal (fneg τ)) :=
        (hf_cont.neg.max continuous_const).measurable.ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_fneg
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only [fneg]
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul]
    have hint1 : Integrable (fun τ : ℝ => (fpos τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ))) volume :=
      hfpos_int.mono' (((Complex.continuous_ofReal.comp (hf_cont.max continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Complex.norm_exp]; simp)
    have hint2 : Integrable (fun τ : ℝ => (fneg τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ))) volume :=
      hfneg_int.mono' (((Complex.continuous_ofReal.comp (hf_cont.neg.max continuous_const)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Complex.norm_exp]; simp)
    rw [h1, h2, ← integral_sub hint1 hint2]
    have hsub : ∫ τ : ℝ, ((fpos τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) -
        (fneg τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ))) =
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      have hf_split : fpos τ - fneg τ = f τ := by
        dsimp only [fpos, fneg]; rcases le_total 0 (f τ) with h | h <;> simp [h, max_eq_left, max_eq_right]
      calc (fpos τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) -
            (fneg τ : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ))
          = ((fpos τ - fneg τ : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) := by push_cast; ring
        _ = Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * (f τ : ℂ) := by rw [hf_split, mul_comm]
    rw [hsub, h0 v]
  have hμ_eq : μ₁ = μ₂ := measure_eq_of_fourier_eq_zero μ₁ μ₂ hfour
  intro τ₀
  by_contra hne
  -- If `f τ₀ > 0`, `f > 0` on a ball `(τ₀ - δ, τ₀ + δ)`, so `μ₁(ball) > 0 = μ₂(ball)`; similarly if `f τ₀ < 0`!
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (-f τ₀ / 2) (by linarith)
    have hneg_on : ∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), f τ < 0 := by
      intro τ hτ
      have hdist : dist τ τ₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
      have := hball hdist; rw [Real.dist_eq, abs_lt] at this; linarith
    have hμ1_0 : μ₁ (Ioo (τ₀ - δ) (τ₀ + δ)) = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo]
      refine (lintegral_eq_zero_iff (hf_cont.max continuous_const).measurable.ennreal_ofReal).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp [fpos, (hneg_on τ hτ).le]
    have hμ2_pos : 0 < μ₂ (Ioo (τ₀ - δ) (τ₀ + δ)) := by
      rw [withDensity_apply _ measurableSet_Ioo]
      have hge : ENNReal.ofReal (-f τ₀ / 2) * volume (Ioo (τ₀ - δ) (τ₀ + δ)) ≤
          ∫⁻ τ in Ioo (τ₀ - δ) (τ₀ + δ), ENNReal.ofReal (fneg τ) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae (hf_cont.neg.max continuous_const).measurable.ennreal_ofReal.aemeasurable
          (Filter.Eventually.of_forall fun τ hτ => ?_)
        have hdist : dist τ τ₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
        have := hball hdist; rw [Real.dist_eq, abs_lt] at this
        exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_max_left (-f τ) 0))
      have hpos : 0 < ENNReal.ofReal (-f τ₀ / 2) * volume (Ioo (τ₀ - δ) (τ₀ + δ)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
      exact lt_of_lt_of_le hpos hge
    rw [hμ_eq] at hμ1_0; exact hμ2_pos.ne' hμ1_0
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f τ₀ / 2) (by linarith)
    have hpos_on : ∀ τ ∈ Ioo (τ₀ - δ) (τ₀ + δ), 0 < f τ := by
      intro τ hτ
      have hdist : dist τ τ₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
      have := hball hdist; rw [Real.dist_eq, abs_lt] at this; linarith
    have hμ2_0 : μ₂ (Ioo (τ₀ - δ) (τ₀ + δ)) = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo]
      refine (lintegral_eq_zero_iff (hf_cont.neg.max continuous_const).measurable.ennreal_ofReal).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      simp [fneg, (hpos_on τ hτ).le]
    have hμ1_pos : 0 < μ₁ (Ioo (τ₀ - δ) (τ₀ + δ)) := by
      rw [withDensity_apply _ measurableSet_Ioo]
      have hge : ENNReal.ofReal (f τ₀ / 2) * volume (Ioo (τ₀ - δ) (τ₀ + δ)) ≤
          ∫⁻ τ in Ioo (τ₀ - δ) (τ₀ + δ), ENNReal.ofReal (fpos τ) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae (hf_cont.max continuous_const).measurable.ennreal_ofReal.aemeasurable
          (Filter.Eventually.of_forall fun τ hτ => ?_)
        have hdist : dist τ τ₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
        have := hball hdist; rw [Real.dist_eq, abs_lt] at this
        exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_max_left (f τ) 0))
      have hpos : 0 < ENNReal.ofReal (f τ₀ / 2) * volume (Ioo (τ₀ - δ) (τ₀ + δ)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
      exact lt_of_lt_of_le hpos hge
    rw [hμ_eq] at hμ1_pos; exact hμ1_pos.ne' hμ2_0

/-- Complex version: if `f : ℝ → ℂ` is continuous and `L¹(ℝ)` and `∫ τ, exp(ivτ) f(τ) dτ = 0`
for all `v : ℝ`, then `f τ = 0` for all `τ : ℝ`. -/
lemma continuous_complex_eq_zero_of_fourier_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume)
    (h0 : ∀ v : ℝ, ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * f τ = 0) :
    ∀ τ : ℝ, f τ = 0 := by
  -- Note: `∫ e^{ivτ} f(τ) dτ = 0` for all `v` implies `∫ e^{ivτ} conj(f(τ)) dτ = conj(∫ e^{-ivτ} f(τ) dτ) = 0`!
  -- Hence `Re f = (f + conj f)/2` and `Im f = (f - conj f)/(2i)` both have vanishing Fourier transform!
  have hconj0 : ∀ v : ℝ, ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * starRingEnd ℂ (f τ) = 0 := by
    intro v
    have h2 : starRingEnd ℂ (∫ τ : ℝ, Complex.exp (Complex.I * ((-v : ℝ) : ℂ) * (τ : ℂ)) * f τ) = 0 := by
      rw [h0 (-v), map_zero]
    rw [← integral_conj] at h2
    refine Eq.trans ?_ h2
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]
  have hre0 : ∀ v : ℝ, ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((f τ).re : ℂ) = 0 := by
    intro v
    have hint1 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * f τ) volume :=
      hf_int.norm.mono'
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by rw [norm_mul, Complex.norm_exp]; simp)
    have hint2 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * starRingEnd ℂ (f τ)) volume :=
      hf_int.norm.mono'
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_conj.comp hf_cont)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by rw [norm_mul, Complex.norm_exp, RCLike.norm_conj]; simp)
    have hadd := integral_add hint1 hint2
    rw [h0 v, hconj0 v, add_zero] at hadd
    have hrew : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((f τ).re : ℂ) =
        (2 : ℂ)⁻¹ * ∫ τ : ℝ, (Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * f τ +
          Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * starRingEnd ℂ (f τ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      have hre_eq : ((f τ).re : ℂ) = (2 : ℂ)⁻¹ * (f τ + starRingEnd ℂ (f τ)) := by
        rw [Complex.add_conj]; push_cast; ring
      dsimp only; rw [hre_eq]; ring
    rw [hrew, hadd, mul_zero]
  have him0 : ∀ v : ℝ, ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((f τ).im : ℂ) = 0 := by
    intro v
    have hint1 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * f τ) volume :=
      hf_int.norm.mono'
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hf_cont).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by rw [norm_mul, Complex.norm_exp]; simp)
    have hint2 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * starRingEnd ℂ (f τ)) volume :=
      hf_int.norm.mono'
        (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_conj.comp hf_cont)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by rw [norm_mul, Complex.norm_exp, RCLike.norm_conj]; simp)
    have hsub := integral_sub hint1 hint2
    rw [h0 v, hconj0 v, sub_zero] at hsub
    have hrew : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((f τ).im : ℂ) =
        (2 * Complex.I)⁻¹ * ∫ τ : ℝ, (Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * f τ -
          Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * starRingEnd ℂ (f τ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      have him_eq : ((f τ).im : ℂ) = (2 * Complex.I)⁻¹ * (f τ - starRingEnd ℂ (f τ)) := by
        rw [Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero]
      dsimp only; rw [him_eq]; ring
    rw [hrew, hsub, mul_zero]
  have hf_re := continuous_eq_zero_of_fourier_eq_zero (Complex.continuous_re.comp hf_cont)
    (Complex.reCLM.integrable_comp hf_int) hre0
  have hf_im := continuous_eq_zero_of_fourier_eq_zero (Complex.continuous_im.comp hf_cont)
    (Complex.imCLM.integrable_comp hf_int) him0
  intro τ
  exact Complex.ext (hf_re τ) (hf_im τ)

/-! ### Step 1: Entire density `ρ` and Laplace representation on `{Re w ≥ 0}` -/

set_option maxHeartbeats 800000 in
lemma airy_converse_step1_density
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h_neg : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Iic 0 → μ₁ s ≤ μ₂ s)
    (h_tot : μ₂ Set.univ ≤ μ₁ Set.univ)
    (h_exp1 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₁)
    (h_exp2 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₂)
    {C h_tilde : ℝ} (hC : 0 ≤ C)
    (h_bound : ∀ w : ℂ, 0 < w.re →
      ‖(∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂‖ ≤
        C * Real.exp (h_tilde * w.re + (w ^ 3).re / 12)) :
    ∃ (ρ : ℝ → ℝ) (ρC : ℂ → ℂ),
      Continuous ρ ∧
      Differentiable ℂ ρC ∧
      (∀ τ : ℝ, ρC (τ : ℂ) = (ρ τ : ℂ)) ∧
      (∀ τ ≤ (0 : ℝ), ρ τ ≤ 0) ∧
      (0 ≤ ∫ τ : ℝ, ρ τ) ∧
      (∀ u ≥ (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ) * |ρ τ|) volume) ∧
      (∀ w : ℂ, 0 ≤ w.re →
        (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂) =
          ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)) := by
  let F : ℂ → ℂ := fun w =>
    (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂
  -- Weighted finite measures `ν₁ = e^τ dμ₁`, `ν₂ = e^τ dμ₂`:
  let ν₁ : Measure ℝ := μ₁.withDensity (fun τ => ENNReal.ofReal (Real.exp τ))
  let ν₂ : Measure ℝ := μ₂.withDensity (fun τ => ENNReal.ofReal (Real.exp τ))
  have h1_int1 : Integrable (fun τ : ℝ => Real.exp τ) μ₁ := by simpa using h_exp1 1 zero_lt_one
  have h1_int2 : Integrable (fun τ : ℝ => Real.exp τ) μ₂ := by simpa using h_exp2 1 zero_lt_one
  haveI : IsFiniteMeasure ν₁ := isFiniteMeasure_withDensity_ofReal h1_int1.2
  haveI : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_ofReal h1_int2.2
  have hF_ν : ∀ v : ℝ,
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂ν₁) -
        (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂ν₂) = F (1 + Complex.I * (v : ℂ)) := by
    intro v
    have hw : ∀ (μ : Measure ℝ),
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂(μ.withDensity (fun τ => ENNReal.ofReal (Real.exp τ))) =
        ∫ τ : ℝ, Complex.exp ((1 + Complex.I * (v : ℂ)) * (τ : ℂ)) ∂μ := fun μ => by
      rw [integral_withDensity_eq_integral_toReal_smul (Real.continuous_exp.measurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; ring
    rw [hw μ₁, hw μ₂]
  -- Gaussian decay of `v ↦ F(1 + iv)`:
  have hF1_bound : ∀ v : ℝ, ‖F (1 + Complex.I * (v : ℂ))‖ ≤
      (C * Real.exp (h_tilde + 1 / 12)) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
    intro v
    have h := h_bound (1 + Complex.I * (v : ℂ)) (by simp)
    have hre1 : (1 + Complex.I * (v : ℂ)).re = 1 := by simp
    have hre3 : ((1 + Complex.I * (v : ℂ)) ^ 3).re = 1 - 3 * v ^ 2 := by
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hexp : (1 + Complex.I * (v : ℂ)) ^ 3 =
          ((1 - 3 * v ^ 2 : ℝ) : ℂ) + Complex.I * ((3 * v - v ^ 3 : ℝ) : ℂ) := by
        have h1 : (1 + Complex.I * (v : ℂ)) ^ 3 =
            1 + 3 * Complex.I * (v : ℂ) + 3 * Complex.I ^ 2 * (v : ℂ) ^ 2 + Complex.I ^ 3 * (v : ℂ) ^ 3 := by ring
        rw [h1, Complex.I_sq, hI3]; push_cast; ring
      rw [hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    rw [hre1, hre3] at h
    refine le_trans h (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF1_cont : Continuous (fun v : ℝ => F (1 + Complex.I * (v : ℂ))) := by
    have hcont_m : ∀ (μ : Measure ℝ), Integrable (fun τ : ℝ => Real.exp τ) μ →
        Continuous (fun v : ℝ => ∫ τ : ℝ, Complex.exp ((1 + Complex.I * (v : ℂ)) * (τ : ℂ)) ∂μ) := fun μ hμ => by
      refine continuous_of_dominated
        (fun v => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
        (fun v => Filter.Eventually.of_forall fun τ => by
          rw [Complex.norm_exp]; have : ((1 + Complex.I * (v : ℂ)) * (τ : ℂ)).re = τ := by simp
          rw [this])
        hμ
        (Filter.Eventually.of_forall fun τ =>
          Complex.continuous_exp.comp ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const))
    exact (hcont_m μ₁ h1_int1).sub (hcont_m μ₂ h1_int2)
  have hF1_int : Integrable (fun v : ℝ => F (1 + Complex.I * (v : ℂ))) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (C * Real.exp (h_tilde + 1 / 12))).mono'
      hF1_cont.aestronglyMeasurable (Filter.Eventually.of_forall hF1_bound)
  -- Apply `fourier_inversion_signed ν₁ ν₂`:
  have hFν_int : Integrable (fun v : ℝ =>
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂ν₁) -
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂ν₂) volume :=
    hF1_int.congr (Filter.Eventually.of_forall fun v => (hF_ν v).symm)
  obtain ⟨hρ₁_cont, hρ₁_rep⟩ := fourier_inversion_signed ν₁ ν₂ hFν_int
  let ρ₁ : ℝ → ℝ := fun τ => ((2 * Real.pi : ℂ)⁻¹ *
    ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))).re
  have hρ₁_eq : ∀ τ : ℝ, ρ₁ τ = ((2 * Real.pi : ℂ)⁻¹ *
      ∫ v : ℝ, ((∫ t : ℝ, Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) ∂ν₁) -
        ∫ t : ℝ, Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) ∂ν₂) *
        Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))).re := fun τ => by
    dsimp only [ρ₁]
    apply congrArg Complex.re
    apply congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by dsimp only; rw [hF_ν v])
  let ρ : ℝ → ℝ := fun τ => Real.exp (-τ) * ρ₁ τ
  have hρ_cont : Continuous ρ :=
    (Real.continuous_exp.comp continuous_neg).mul (hρ₁_cont.congr fun τ => (hρ₁_eq τ).symm)
  -- Entire extension `ρC(ζ) = (2π)⁻¹ ∫ v, F(1 + iv) exp(-(1 + iv) ζ) dv`:
  let ρC : ℂ → ℂ := fun ζ =>
    (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-(1 + Complex.I * (v : ℂ)) * ζ)
  have hρC_diff : Differentiable ℂ ρC := by
    intro ζ₀
    -- On `Metric.ball ζ₀ 1`, `‖-(1 + iv) * F(1 + iv) * exp(-(1 + iv) ζ)‖ ≤ C' (1 + |v|) exp(-v²/4 + (‖ζ₀‖ + 1) |v|)`:
    let R : ℝ := ‖ζ₀‖ + 1
    have hbound_int : Integrable (fun v : ℝ =>
        (1 + |v|) * ((C * Real.exp (h_tilde + 1 / 12)) * Real.exp R) *
          Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|)) volume := by
      -- Compare `-(1/4) v² + R |v| ≤ -(1/8) v² + 2 R²`!
      have h1 : Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) volume := by
        have ha := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
        have hb := integrable_abs_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
        exact (ha.add hb).congr (Filter.Eventually.of_forall fun v => by dsimp only [Pi.add_apply]; ring)
      refine (h1.const_mul (((C * Real.exp (h_tilde + 1 / 12)) * Real.exp R) * Real.exp (2 * R ^ 2))).mono'
        (((continuous_const.add continuous_abs).mul continuous_const |>.mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).add
            (continuous_const.mul continuous_abs)))).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hquad : -(1 / 4 : ℝ) * v ^ 2 + R * |v| ≤ -(1 / 8 : ℝ) * v ^ 2 + 2 * R ^ 2 := by
        nlinarith [sq_nonneg (|v| - 4 * R), sq_abs v]
      have hexp : Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) ≤
          Real.exp (2 * R ^ 2) * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc (1 + |v|) * (C * Real.exp (h_tilde + 1 / 12) * Real.exp R) * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|)
          ≤ (1 + |v|) * (C * Real.exp (h_tilde + 1 / 12) * Real.exp R) * (Real.exp (2 * R ^ 2) * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C * Real.exp (h_tilde + 1 / 12) * Real.exp R * Real.exp (2 * R ^ 2) * ((1 + |v|) * Real.exp (-(1 / 8 : ℝ) * v ^ 2)) := by ring
    refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := fun ζ v => F (1 + Complex.I * (v : ℂ)) * Complex.exp (-(1 + Complex.I * (v : ℂ)) * ζ))
      (F' := fun ζ v => -(1 + Complex.I * (v : ℂ)) * F (1 + Complex.I * (v : ℂ)) * Complex.exp (-(1 + Complex.I * (v : ℂ)) * ζ))
      (x₀ := ζ₀) (s := Metric.ball ζ₀ 1) (Metric.ball_mem_nhds ζ₀ zero_lt_one)
      (bound := fun v => (1 + |v|) * ((C * Real.exp (h_tilde + 1 / 12)) * Real.exp R) * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|))
      ?_ ?_ ?_ ?_ hbound_int ?_).2.const_mul (2 * Real.pi : ℂ)⁻¹).differentiableAt
    · filter_upwards with ζ
      exact (hF1_cont.mul (Complex.continuous_exp.comp
        ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul continuous_const))).aestronglyMeasurable
    · refine hbound_int.mono'
        ((hF1_cont.mul (Complex.continuous_exp.comp
          ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul continuous_const))).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(1 + Complex.I * (v : ℂ)) * ζ₀).re ≤ R + R * |v| := by
        have h1 : (-(1 + Complex.I * (v : ℂ)) * ζ₀).re = -ζ₀.re + v * ζ₀.im := by simp
        rw [h1]
        have ha : -ζ₀.re ≤ R := by linarith [neg_abs_le ζ₀.re, Complex.abs_re_le_norm ζ₀]
        have hb : v * ζ₀.im ≤ R * |v| := by
          calc v * ζ₀.im ≤ |v * ζ₀.im| := le_abs_self _
            _ = |v| * |ζ₀.im| := abs_mul _ _
            _ ≤ |v| * R := mul_le_mul_of_nonneg_left (by linarith [Complex.abs_im_le_norm ζ₀]) (abs_nonneg v)
            _ = R * |v| := mul_comm _ _
        linarith
      have h1 : ‖F (1 + Complex.I * (v : ℂ))‖ * Real.exp (-(1 + Complex.I * (v : ℂ)) * ζ₀).re ≤
          (C * Real.exp (h_tilde + 1 / 12) * Real.exp R) * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := by
        calc ‖F (1 + Complex.I * (v : ℂ))‖ * Real.exp (-(1 + Complex.I * (v : ℂ)) * ζ₀).re
            ≤ (C * Real.exp (h_tilde + 1 / 12) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) * Real.exp (R + R * |v|) :=
              mul_le_mul (hF1_bound v) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
          _ = C * Real.exp (h_tilde + 1 / 12) * Real.exp R * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := by
              rw [Real.exp_add (-(1 / 4 : ℝ) * v ^ 2), Real.exp_add R]; ring
      have hnn : 0 ≤ C * Real.exp (h_tilde + 1 / 12) * Real.exp R * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := by positivity
      calc ‖F (1 + Complex.I * (v : ℂ))‖ * Real.exp (-(1 + Complex.I * (v : ℂ)) * ζ₀).re
          ≤ C * Real.exp (h_tilde + 1 / 12) * Real.exp R * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := h1
        _ ≤ (1 + |v|) * (C * Real.exp (h_tilde + 1 / 12) * Real.exp R) * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := by
            have h1v : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
            nlinarith
    · exact (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul hF1_cont).mul
        (Complex.continuous_exp.comp
          ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul continuous_const))).aestronglyMeasurable
    · filter_upwards with v ζ hζ
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp]
      have hζR : ‖ζ‖ ≤ R := by
        have := Metric.mem_ball.mp hζ; rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le ζ ζ₀]
      have h1v : ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ≤ 1 + |v| := by
        calc ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (v : ℂ)‖ := norm_add_le _ _
          _ = 1 + |v| := by rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-(1 + Complex.I * (v : ℂ)) * ζ).re ≤ R + R * |v| := by
        have h1 : (-(1 + Complex.I * (v : ℂ)) * ζ).re = -ζ.re + v * ζ.im := by simp
        rw [h1]
        have ha : -ζ.re ≤ R := by linarith [neg_abs_le ζ.re, Complex.abs_re_le_norm ζ]
        have hb : v * ζ.im ≤ R * |v| := by
          calc v * ζ.im ≤ |v * ζ.im| := le_abs_self _
            _ = |v| * |ζ.im| := abs_mul _ _
            _ ≤ |v| * R := mul_le_mul_of_nonneg_left (le_trans (Complex.abs_im_le_norm ζ) hζR) (abs_nonneg v)
            _ = R * |v| := mul_comm _ _
        linarith
      calc ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ * ‖F (1 + Complex.I * (v : ℂ))‖ * Real.exp (-(1 + Complex.I * (v : ℂ)) * ζ).re
          ≤ (1 + |v|) * (C * Real.exp (h_tilde + 1 / 12) * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) * Real.exp (R + R * |v|) := by
            refine mul_le_mul (mul_le_mul h1v (hF1_bound v) (norm_nonneg _) (by positivity))
              (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity)
        _ = (1 + |v|) * (C * Real.exp (h_tilde + 1 / 12) * Real.exp R) * Real.exp (-(1 / 4 : ℝ) * v ^ 2 + R * |v|) := by
            rw [Real.exp_add (-(1 / 4 : ℝ) * v ^ 2), Real.exp_add R]; ring
    · filter_upwards with v ζ _
      have h1 := ((hasDerivAt_id' ζ).const_mul (-(1 + Complex.I * (v : ℂ)))).cexp.const_mul (F (1 + Complex.I * (v : ℂ)))
      exact h1.congr_deriv (by ring)
  -- `ρC` is real-valued on `ℝ`, so `ρC (τ : ℂ) = (ρ τ : ℂ)`:
  have hρC_real : ∀ τ : ℝ, ρC (τ : ℂ) = (ρ τ : ℂ) := by
    intro τ
    have hsplit : ρC (τ : ℂ) = (Real.exp (-τ) : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) := by
      dsimp only [ρC]
      rw [← mul_assoc, mul_comm (Real.exp (-τ) : ℂ), mul_assoc]
      apply congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [Complex.ofReal_exp, ← mul_assoc, mul_comm (Complex.exp _) (F _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Show `I_τ := ∫ v, F(1 + iv) e^{-ivτ} dv` is real by conjugate symmetry `F(1 - iv) = conj F(1 + iv)`:
    have hF_conj : ∀ v : ℝ, starRingEnd ℂ (F (1 + Complex.I * (v : ℂ))) = F (1 + Complex.I * ((-v : ℝ) : ℂ)) := by
      intro v
      have hm : ∀ (μ : Measure ℝ), Integrable (fun t : ℝ => Real.exp t) μ →
          starRingEnd ℂ (∫ t : ℝ, Complex.exp ((1 + Complex.I * (v : ℂ)) * (t : ℂ)) ∂μ) =
          ∫ t : ℝ, Complex.exp ((1 + Complex.I * ((-v : ℝ) : ℂ)) * (t : ℂ)) ∂μ := fun μ hμ => by
        rw [← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      dsimp only [F]; rw [map_sub, hm μ₁ h1_int1, hm μ₂ h1_int2]
    have him0 : ((2 * Real.pi : ℂ)⁻¹ *
        ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))).im = 0 := by
      have hint : Integrable (fun v : ℝ => F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) volume :=
        hF1_int.norm.mono' ((hF1_cont.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => by rw [norm_mul, Complex.norm_exp]; simp)
      have hconj_eq : starRingEnd ℂ (∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) =
          ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)) := by
        rw [← integral_conj,
          ← integral_neg_eq_self (fun v : ℝ => F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [map_mul, hF_conj v, ← Complex.exp_conj]
        congr 2; simp [Complex.conj_I]
      have hconj_all : starRingEnd ℂ ((2 * Real.pi : ℂ)⁻¹ *
          ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) =
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ v : ℝ, F (1 + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)) := by
        rw [map_mul, hconj_eq]; congr 1
        rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      have h1 := congrArg Complex.im hconj_all
      simp only [Complex.conj_im] at h1
      linarith
    rw [hsplit]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him0, mul_zero]
  -- `∫ φ ρ = ∫ φ ∂μ₁ - ∫ φ ∂μ₂` for every `φ ∈ C_c(ℝ)`:
  have hrep_cc : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ τ : ℝ, φ τ ∂μ₁) - (∫ τ : ℝ, φ τ ∂μ₂) = ∫ τ : ℝ, φ τ * ρ τ := by
    intro φ hφ hsupp
    let ψ : ℝ → ℝ := fun τ => Real.exp (-τ) * φ τ
    have hψ_cont : Continuous ψ := (Real.continuous_exp.comp continuous_neg).mul hφ
    have hψ_supp : HasCompactSupport ψ := hsupp.mul_left
    have h1 := hρ₁_rep ψ hψ_cont hψ_supp
    have hν_eq : ∀ (μ : Measure ℝ), ∫ τ : ℝ, ψ τ ∂(μ.withDensity (fun τ => ENNReal.ofReal (Real.exp τ))) =
        ∫ τ : ℝ, φ τ ∂μ := fun μ => by
      rw [integral_withDensity_eq_integral_toReal_smul (Real.continuous_exp.measurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only [ψ]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hν_eq μ₁, hν_eq μ₂] at h1
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [ψ, ρ]; rw [← hρ₁_eq τ]; ring
  -- `ρ τ ≤ 0` for all `τ ≤ 0`:
  have hρ_neg : ∀ τ ≤ (0 : ℝ), ρ τ ≤ 0 := by
    intro τ₀ hτ₀
    by_contra hpos; push_neg at hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hρ_cont.continuousAt (ρ τ₀ / 2) (by linarith)
    -- Pick `c := τ₀ - δ / 2 < 0` and bump supported in `(τ₀ - 3δ/4, τ₀ - δ/4) ⊆ (-∞, 0]`:
    let b : ContDiffBump (τ₀ - δ / 2) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
    have hb_supp : ∀ τ : ℝ, b τ ≠ 0 → τ ∈ Ioo (τ₀ - δ) τ₀ := by
      intro τ hne
      have hdist : dist τ (τ₀ - δ / 2) < δ / 4 := by
        by_contra hge; push_neg at hge; exact hne (b.zero_of_le_dist hge)
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by linarith, by linarith⟩
    have hμ_le : (∫ τ : ℝ, b τ ∂μ₁) ≤ ∫ τ : ℝ, b τ ∂μ₂ := by
      -- Since `b` is supported in `Iic 0` and `0 ≤ b` and `μ₁ ≤ μ₂` on `Iic 0`:
      have hle_lint : ∫⁻ τ, ENNReal.ofReal (b τ) ∂μ₁ ≤ ∫⁻ τ, ENNReal.ofReal (b τ) ∂μ₂ := by
        have heq_m : ∀ (μ : Measure ℝ), ∫⁻ τ, ENNReal.ofReal (b τ) ∂μ = ∫⁻ τ in Iic (0 : ℝ), ENNReal.ofReal (b τ) ∂μ := fun μ => by
          rw [← lintegral_indicator measurableSet_Iic]
          refine lintegral_congr fun τ => ?_
          by_cases hτ : τ ≤ 0
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
          · rw [Set.indicator_of_notMem (fun h => hτ (Set.mem_Iic.mp h))]
            have h0 : b τ = 0 := by by_contra hne; linarith [(hb_supp τ hne).2]
            simp [h0]
        rw [heq_m μ₁, heq_m μ₂]
        have hres_le : μ₁.restrict (Iic (0 : ℝ)) ≤ μ₂.restrict (Iic (0 : ℝ)) :=
          Measure.le_iff.mpr fun s hs => by
            rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
            exact h_neg (s ∩ Iic 0) (hs.inter measurableSet_Iic) Set.inter_subset_right
        exact lintegral_mono' hres_le le_rfl
      have hint1 : Integrable (fun τ : ℝ => b τ) μ₁ := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hint2 : Integrable (fun τ : ℝ => b τ) μ₂ := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hfin2 : ∫⁻ τ, ENNReal.ofReal (b τ) ∂μ₂ ≠ ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall b.nonneg')]
        exact ENNReal.ofReal_ne_top
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall b.nonneg') hint1.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall b.nonneg') hint2.aestronglyMeasurable]
      exact ENNReal.toReal_mono hfin2 hle_lint
    have hρ_int_pos : 0 < ∫ τ : ℝ, b τ * ρ τ := by
      have hge : (ρ τ₀ / 2) * ∫ τ : ℝ, b τ ≤ ∫ τ : ℝ, b τ * ρ τ := by
        rw [← integral_const_mul]
        refine integral_mono ((b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).const_mul _)
          ((b.continuous.mul hρ_cont).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right) fun τ => ?_
        by_cases h0 : b τ = 0
        · simp [h0]
        · have hmem := hb_supp τ h0
          have hdist : dist τ τ₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
          have := hball hdist; rw [Real.dist_eq, abs_lt] at this
          nlinarith [b.nonneg' τ]
      exact lt_of_lt_of_le (mul_pos (by linarith) b.integral_pos) hge
    have heq := hrep_cc (fun τ => b τ) b.continuous b.hasCompactSupport
    linarith
  -- Weighted `L¹` integrability `∫ e^{u τ} |ρ τ| dτ < ∞` for all `u ≥ 0`:
  have hρ_int_exp : ∀ u ≥ (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ) * |ρ τ|) volume := by
    intro u hu
    have hu1 : Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₁ := by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · simpa using integrable_const (1 : ℝ)
      · exact h_exp1 u hpos
    have hu2 : Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₂ := by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · simpa using integrable_const (1 : ℝ)
      · exact h_exp2 u hpos
    let M : ℝ := (∫ τ : ℝ, Real.exp (u * τ) ∂μ₁) + (∫ τ : ℝ, Real.exp (u * τ) ∂μ₂)
    have hM_nn : 0 ≤ M := add_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (integral_nonneg fun _ => (Real.exp_pos _).le)
    -- For every `n : ℕ`, `∫ τ in Icc (-(n+1)) (n+1), e^{u τ} |ρ τ| ≤ M` via smooth sign approximation!
    have hbox : ∀ n : ℕ, ∫ τ in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), Real.exp (u * τ) * |ρ τ| ≤ M := by
      intro n
      let R : ℝ := (n : ℝ) + 1
      have hR : 0 < R := by positivity
      let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
      -- For `k : ℕ`, let `φ_k(τ) := χ(τ) * e^{u τ} * ρ(τ) / √(ρ(τ)² + 1/(k+1))`:
      have hstep : ∀ k : ℕ,
          ∫ τ in Icc (-R) R, Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + ((k : ℝ) + 1)⁻¹)) ≤ M := by
        intro k
        let εk : ℝ := ((k : ℝ) + 1)⁻¹
        have hεk : 0 < εk := by positivity
        let φk : ℝ → ℝ := fun τ => χ τ * Real.exp (u * τ) * (ρ τ / Real.sqrt (ρ τ ^ 2 + εk))
        have hφk_cont : Continuous φk :=
          (χ.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
            (hρ_cont.div (Real.continuous_sqrt.comp ((hρ_cont.pow 2).add continuous_const))
              fun τ => (Real.sqrt_pos.mpr (by positivity)).ne')
        have hφk_supp : HasCompactSupport φk := (χ.hasCompactSupport.mul_right).mul_right
        have hφk_le : ∀ τ : ℝ, |φk τ| ≤ Real.exp (u * τ) := fun τ => by
          dsimp only [φk]
          rw [abs_mul, abs_mul, abs_of_nonneg (χ.nonneg' τ), abs_of_pos (Real.exp_pos _), abs_div,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
          have h1 : χ τ ≤ 1 := χ.le_one
          have h2 : |ρ τ| / Real.sqrt (ρ τ ^ 2 + εk) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
            calc |ρ τ| = Real.sqrt (ρ τ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt (ρ τ ^ 2 + εk) := Real.sqrt_le_sqrt (by linarith)
          calc χ τ * Real.exp (u * τ) * (|ρ τ| / Real.sqrt (ρ τ ^ 2 + εk))
              ≤ 1 * Real.exp (u * τ) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h2 (by positivity) (by positivity)
            _ = Real.exp (u * τ) := by ring
        have hrep := hrep_cc φk hφk_cont hφk_supp
        have hle_M : ∫ τ : ℝ, φk τ * ρ τ ≤ M := by
          rw [← hrep]
          have h1 : ∫ τ : ℝ, φk τ ∂μ₁ ≤ ∫ τ : ℝ, Real.exp (u * τ) ∂μ₁ :=
            integral_mono (hφk_cont.integrable_of_hasCompactSupport hφk_supp) hu1 fun τ => le_trans (le_abs_self _) (hφk_le τ)
          have h2 : -(∫ τ : ℝ, φk τ ∂μ₂) ≤ ∫ τ : ℝ, Real.exp (u * τ) ∂μ₂ := by
            rw [← integral_neg]
            exact integral_mono (hφk_cont.integrable_of_hasCompactSupport hφk_supp).neg hu2 fun τ =>
              le_trans (neg_le_abs _) (hφk_le τ)
          dsimp only [M]; linarith
        have hnn_int : ∀ τ : ℝ, 0 ≤ φk τ * ρ τ := fun τ => by
          dsimp only [φk]
          have : χ τ * Real.exp (u * τ) * (ρ τ / Real.sqrt (ρ τ ^ 2 + εk)) * ρ τ =
              χ τ * Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + εk)) := by ring
          rw [this]
          exact mul_nonneg (mul_nonneg (χ.nonneg' τ) (Real.exp_pos _).le) (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        have hle_full : ∫ τ in Icc (-R) R, Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + εk)) ≤
            ∫ τ : ℝ, φk τ * ρ τ := by
          have heq_on : Set.EqOn (fun τ : ℝ => Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + εk)))
              (fun τ : ℝ => φk τ * ρ τ) (Icc (-R) R) := fun τ hτ => by
            have hχ1 : χ τ = 1 := χ.one_of_mem_closedBall (by
              rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hτ)
            dsimp only [φk]; rw [hχ1, one_mul]; ring
          rw [setIntegral_congr_fun measurableSet_Icc heq_on]
          exact setIntegral_le_integral ((hφk_cont.mul hρ_cont).integrable_of_hasCompactSupport hφk_supp.mul_right)
            (Filter.Eventually.of_forall hnn_int)
        exact le_trans hle_full hle_M
      -- Let `k → ∞` by dominated convergence on `Icc (-R) R`!
      have hdom : IntegrableOn (fun τ : ℝ => Real.exp (u * τ) * |ρ τ|) (Icc (-R) R) volume :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hρ_cont.abs).continuousOn.integrableOn_Icc
      have hlim : Tendsto (fun k : ℕ => ∫ τ in Icc (-R) R, Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + ((k : ℝ) + 1)⁻¹)))
          atTop (nhds (∫ τ in Icc (-R) R, Real.exp (u * τ) * |ρ τ|)) := by
        refine tendsto_integral_of_dominated_convergence (fun τ => Real.exp (u * τ) * |ρ τ|)
          (fun k => (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            ((hρ_cont.pow 2).div (Real.continuous_sqrt.comp ((hρ_cont.pow 2).add continuous_const))
              fun τ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))).ne')).aestronglyMeasurable))
          hdom
          (fun k => Filter.Eventually.of_forall fun τ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            by_cases h0 : ρ τ = 0
            · simp [h0]
            · have hpos : 0 < Real.sqrt (ρ τ ^ 2) := Real.sqrt_pos.mpr (sq_pos_of_ne_zero h0)
              calc ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + ((k : ℝ) + 1)⁻¹)
                  ≤ ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2) :=
                    div_le_div_of_nonneg_left (sq_nonneg _) hpos (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]))
                _ = |ρ τ| := by rw [Real.sqrt_sq_eq_abs, ← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr h0)])
          (Filter.Eventually.of_forall fun τ => by
            by_cases h0 : ρ τ = 0
            · simp [h0]
            · have hden : Tendsto (fun k : ℕ => Real.sqrt (ρ τ ^ 2 + ((k : ℝ) + 1)⁻¹)) atTop (nhds (Real.sqrt (ρ τ ^ 2 + 0))) := by
                simp_rw [← one_div]
                exact (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              have hq := ((tendsto_const_nhds (x := ρ τ ^ 2)).div hden (by rw [add_zero]; exact (Real.sqrt_pos.mpr (sq_pos_of_ne_zero h0)).ne')).const_mul (Real.exp (u * τ))
              have hval : Real.exp (u * τ) * (ρ τ ^ 2 / Real.sqrt (ρ τ ^ 2 + 0)) = Real.exp (u * τ) * |ρ τ| := by
                rw [add_zero, Real.sqrt_sq_eq_abs, ← sq_abs (ρ τ), sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr h0)]
              rwa [hval] at hq)
      exact le_of_tendsto hlim (Filter.Eventually.of_forall hstep)
    -- Monotone convergence over `Icc (-(n+1)) (n+1) ↑ univ` gives `HasFiniteIntegral`:
    refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hρ_cont.abs).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hsup : (fun τ : ℝ => ‖Real.exp (u * τ) * |ρ τ|‖ₑ) =
        fun τ => ⨆ n : ℕ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator (fun x => ENNReal.ofReal (Real.exp (u * x) * |ρ x|)) τ := by
      ext τ
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine le_antisymm ?_ (iSup_le fun n => by
        by_cases h : τ ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le)
      obtain ⟨N, hN⟩ := exists_nat_gt |τ|
      refine le_iSup_of_le N ?_
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩)]
    have hmeas_int : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (u * x) * |ρ x|)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hρ_cont.abs).measurable.ennreal_ofReal
    rw [hsup, lintegral_iSup (fun n => hmeas_int.indicator measurableSet_Icc)
      (fun m n hmn τ => by
        by_cases hm : τ ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
        · have hn : τ ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
            ⟨by linarith [hm.1, show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn],
             by linarith [hm.2, show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hm]; exact bot_le)]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := M))
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun a : ℝ => Real.exp (u * a) * |ρ a|)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hρ_cont.abs).continuousOn.integrableOn_Icc)
        (Filter.Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hbox n)
  -- `F(w) = ∫ τ, exp(w τ) * ρ(τ)` for all `w` with `0 ≤ w.re` via cutoff `χ_n`:
  have hF_rep : ∀ w : ℂ, 0 ≤ w.re → F w = ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ) := by
    intro w hw
    have hw_int1 : Integrable (fun τ : ℝ => Real.exp (w.re * τ)) μ₁ := by
      rcases eq_or_lt_of_le hw with h0 | hpos
      · simp [← h0]
      · exact h_exp1 w.re hpos
    have hw_int2 : Integrable (fun τ : ℝ => Real.exp (w.re * τ)) μ₂ := by
      rcases eq_or_lt_of_le hw with h0 | hpos
      · simp [← h0]
      · exact h_exp2 w.re hpos
    have hw_int_ρ := hρ_int_exp w.re hw
    let χ : ℕ → ℝ → ℝ := fun n => (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))
    have hχ_lim : ∀ τ : ℝ, Tendsto (fun n : ℕ => χ n τ) atTop (nhds 1) := fun τ => by
      obtain ⟨N, hN⟩ := exists_nat_gt |τ|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hmem : τ ∈ Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      exact (ContDiffBump.one_of_mem_closedBall _ hmem).symm
    have hstep : ∀ n : ℕ,
        (∫ τ : ℝ, (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) ∂μ₁) -
        (∫ τ : ℝ, (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) ∂μ₂) =
        ∫ τ : ℝ, (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ) := fun n => by
      have hre := hrep_cc (fun τ => χ n τ * (Complex.exp (w * (τ : ℂ))).re)
        ((ContDiffBump.continuous _).mul (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
        ((ContDiffBump.hasCompactSupport _).mul_right)
      have him := hrep_cc (fun τ => χ n τ * (Complex.exp (w * (τ : ℂ))).im)
        ((ContDiffBump.continuous _).mul (Complex.continuous_im.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
        ((ContDiffBump.hasCompactSupport _).mul_right)
      have hc1 : Integrable (fun τ : ℝ => (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ))) μ₁ :=
        hw_int1.mono' (((Complex.continuous_ofReal.comp (ContDiffBump.continuous _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun τ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ContDiffBump.nonneg' _ τ), Complex.norm_exp]
            have hre_e : (w * (τ : ℂ)).re = w.re * τ := by simp
            rw [hre_e]; nlinarith [ContDiffBump.le_one (f := (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))) (x := τ), Real.exp_pos (w.re * τ)])
      have hc2 : Integrable (fun τ : ℝ => (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ))) μ₂ :=
        hw_int2.mono' (((Complex.continuous_ofReal.comp (ContDiffBump.continuous _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun τ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ContDiffBump.nonneg' _ τ), Complex.norm_exp]
            have hre_e : (w * (τ : ℂ)).re = w.re * τ := by simp
            rw [hre_e]; nlinarith [ContDiffBump.le_one (f := (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))) (x := τ), Real.exp_pos (w.re * τ)])
      have hcρ : Integrable (fun τ : ℝ => (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)) volume :=
        hw_int_ρ.mono' ((((Complex.continuous_ofReal.comp (ContDiffBump.continuous _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun τ => by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (ContDiffBump.nonneg' _ τ), Complex.norm_exp]
            have hre_e : (w * (τ : ℂ)).re = w.re * τ := by simp
            rw [hre_e, mul_assoc]
            have h1 := ContDiffBump.le_one (f := (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))) (x := τ)
            have h2 : 0 ≤ Real.exp (w.re * τ) * |ρ τ| := by positivity
            nlinarith)
      apply Complex.ext
      · rw [Complex.sub_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hc1, ← Complex.reCLM.integral_comp_comm hc2,
          ← Complex.reCLM.integral_comp_comm hcρ]
        simpa [Complex.reCLM_apply, Complex.mul_re, mul_assoc] using hre
      · rw [Complex.sub_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
          ← Complex.imCLM.integral_comp_comm hc1, ← Complex.imCLM.integral_comp_comm hc2,
          ← Complex.imCLM.integral_comp_comm hcρ]
        simpa [Complex.imCLM_apply, Complex.mul_im, mul_assoc] using him
    have hlim_m : ∀ (μ : Measure ℝ), Integrable (fun τ : ℝ => Real.exp (w.re * τ)) μ →
        Tendsto (fun n : ℕ => ∫ τ : ℝ, (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) ∂μ) atTop
          (nhds (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ)) := fun μ hμ =>
      tendsto_integral_of_dominated_convergence (fun τ => Real.exp (w.re * τ))
        (fun n => ((Complex.continuous_ofReal.comp (ContDiffBump.continuous _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
        hμ
        (fun n => Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ContDiffBump.nonneg' _ τ), Complex.norm_exp]
          have hre_e : (w * (τ : ℂ)).re = w.re * τ := by simp
          rw [hre_e]; nlinarith [ContDiffBump.le_one (f := (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))) (x := τ), Real.exp_pos (w.re * τ)])
        (Filter.Eventually.of_forall fun τ => by
          simpa using ((Complex.continuous_ofReal.tendsto 1).comp (hχ_lim τ)).mul tendsto_const_nhds)
    have hlim_ρ : Tendsto (fun n : ℕ => ∫ τ : ℝ, (χ n τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)) atTop
        (nhds (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ))) :=
      tendsto_integral_of_dominated_convergence (fun τ => Real.exp (w.re * τ) * |ρ τ|)
        (fun n => (((Complex.continuous_ofReal.comp (ContDiffBump.continuous _)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable)
        hw_int_ρ
        (fun n => Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (ContDiffBump.nonneg' _ τ), Complex.norm_exp]
          have hre_e : (w * (τ : ℂ)).re = w.re * τ := by simp
          rw [hre_e, mul_assoc]
          have h1 := ContDiffBump.le_one (f := (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))) (x := τ)
          have h2 : 0 ≤ Real.exp (w.re * τ) * |ρ τ| := by positivity
          nlinarith)
        (Filter.Eventually.of_forall fun τ => by
          simpa using (((Complex.continuous_ofReal.tendsto 1).comp (hχ_lim τ)).mul tendsto_const_nhds).mul tendsto_const_nhds)
    exact tendsto_nhds_unique ((hlim_m μ₁ hw_int1).sub (hlim_m μ₂ hw_int2))
      (hlim_ρ.congr fun n => (hstep n).symm)
  -- `0 ≤ ∫ τ, ρ τ` from `hF_rep 0`:
  have hρ_tot : 0 ≤ ∫ τ : ℝ, ρ τ := by
    have h0 := congrArg Complex.re (hF_rep 0 (le_refl 0))
    simp only [F, zero_mul, Complex.exp_zero, integral_const, Complex.real_smul, mul_one,
      Measure.real_def, Complex.sub_re, Complex.ofReal_re, one_mul] at h0
    have hre : (∫ τ : ℝ, (ρ τ : ℂ)).re = ∫ τ : ℝ, ρ τ := by
      rw [show (∫ τ : ℝ, (ρ τ : ℂ)) = ((∫ τ : ℝ, ρ τ : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
    rw [hre] at h0
    have hle : (μ₂ Set.univ).toReal ≤ (μ₁ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ₁ _) h_tot
    linarith
  exact ⟨ρ, ρC, hρ_cont, hρC_diff, hρC_real, hρ_neg, hρ_tot, hρ_int_exp, hF_rep⟩

/-! ### Step 2: Airy convolution representation `eq:airy-rep` -/

set_option maxHeartbeats 600000 in
lemma airy_converse_airy_rep {ρ_η : ℝ → ℝ} {g : ℝ → ℂ} {h_tilde1 M : ℝ} (hM : 0 ≤ M)
    (hρη_cont : Continuous ρ_η)
    (hρη_int1 : Integrable (fun τ : ℝ => Real.exp τ * |ρ_η τ|) volume)
    (hg_cont : Continuous g)
    (hg_bdd : ∀ y : ℝ, ‖g y‖ ≤ M)
    (hlap_eq : ∀ v : ℝ,
      ∫ τ : ℝ, Complex.exp ((1 + Complex.I * (v : ℂ)) * (τ : ℂ)) * (ρ_η τ : ℂ) =
        Complex.exp ((1 + Complex.I * (v : ℂ)) ^ 3 / 12) *
          ∫ y in Iic h_tilde1, Complex.exp ((1 + Complex.I * (v : ℂ)) * (y : ℂ)) * g y) :
    ∀ τ : ℝ, (ρ_η τ : ℂ) =
      (((4 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        ∫ y in Iic h_tilde1, (Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (τ - y)) : ℂ) * g y := by
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα3 : α ^ 3 = 4 := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hAi_cont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
  -- `∫_ℝ exp(u s) |Ai(α s)| ds < ∞` for every `u > 0`:
  have hAi_exp_int : ∀ u > (0 : ℝ), Integrable (fun s : ℝ => Real.exp (u * s) * |Ai (α * s)|) volume := by
    intro u hu
    have h1 := integrable_exp_mul_abs_Ai (div_pos hu hα_pos)
    have h2 := h1.comp_mul_left' hα_pos.ne'
    refine h2.congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    congr 2; field_simp [hα_pos.ne']
  -- Scaled Airy Laplace transform: `α ∫_ℝ exp(w s) Ai(α s) ds = exp(w³ / 12)` for `w.re > 0`:
  have hAi_lap : ∀ w : ℂ, 0 < w.re →
      (α : ℂ) * ∫ s : ℝ, Complex.exp (w * (s : ℂ)) * (Ai (α * s) : ℂ) = Complex.exp (w ^ 3 / 12) := by
    intro w hw
    have h1 := integral_cexp_mul_Ai (w := w / (α : ℂ)) (by
      rw [Complex.div_ofReal_re]; exact div_pos hw hα_pos)
    have hcov := Measure.integral_comp_mul_left (fun x : ℝ => Complex.exp ((w / (α : ℂ)) * (x : ℂ)) * (Ai x : ℂ)) α
    rw [abs_of_pos (inv_pos.mpr hα_pos)] at hcov
    have hαC_ne : (α : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
    have hrew : ∫ s : ℝ, Complex.exp (w * (s : ℂ)) * (Ai (α * s) : ℂ) =
        ∫ s : ℝ, Complex.exp ((w / (α : ℂ)) * ((α * s : ℝ) : ℂ)) * (Ai (α * s) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      have harg : w * (s : ℂ) = (w / (α : ℂ)) * ((α * s : ℝ) : ℂ) := by push_cast; field_simp [hαC_ne]
      rw [harg]
    rw [hrew, hcov, Complex.real_smul, ← mul_assoc]
    have hcancel : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by push_cast; exact mul_inv_cancel₀ hαC_ne
    rw [hcancel, one_mul, h1]
    congr 1
    have hα3C : (α : ℂ) ^ 3 = 4 := by exact_mod_cast hα3
    rw [div_pow, hα3C]; ring
  let ψ : ℝ → ℂ := fun τ => (α : ℂ) * ∫ y in Iic h_tilde1, (Ai (α * (τ - y)) : ℂ) * g y
  -- Joint integrability of `e^τ |Ai(α(τ - y))| |g(y)|` on `ℝ × (-∞, h̃₁]`:
  have hexp_Iic : IntegrableOn (fun y : ℝ => Real.exp y) (Iic h_tilde1) volume :=
    IntegrableOn.congr_fun (integrableOn_exp_mul_Iic zero_lt_one h_tilde1) (fun y _ => by simp) measurableSet_Iic
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      Real.exp p.1 * |Ai (α * (p.1 - p.2))| * ‖g p.2‖) (volume.prod (volume.restrict (Iic h_tilde1))) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp p.1 * |Ai (α * (p.1 - p.2))| * ‖g p.2‖)
        (volume.prod (volume.restrict (Iic h_tilde1))) :=
      (((Real.continuous_exp.comp continuous_fst).mul
        ((hAi_cont.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).abs)).mul
        (hg_cont.norm.comp continuous_snd)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
    have hinner : ∀ y : ℝ, ∫⁻ τ : ℝ, ‖Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖‖ₑ ≤
        ENNReal.ofReal ((∫ s : ℝ, Real.exp s * |Ai (α * s)|) * M * Real.exp y) := by
      intro y
      have hint_y : Integrable (fun τ : ℝ => Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖) volume := by
        have h := (hAi_exp_int 1 zero_lt_one).comp_sub_right y
        refine ((h.const_mul (Real.exp y)).mul_const ‖g y‖).congr (Filter.Eventually.of_forall fun τ => ?_)
        dsimp only [Function.comp_def]; rw [← mul_assoc, ← Real.exp_add]; congr 3; ring
      have hval_y : ∫ τ : ℝ, Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖ =
          (∫ s : ℝ, Real.exp s * |Ai (α * s)|) * ‖g y‖ * Real.exp y := by
        rw [integral_mul_const, ← integral_sub_right_eq_self (fun τ => Real.exp τ * |Ai (α * (τ - y))|) (-y)]
        have hrew : ∫ τ : ℝ, Real.exp (τ - -y) * |Ai (α * (τ - -y - y))| =
            Real.exp y * ∫ s : ℝ, Real.exp s * |Ai (α * s)| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          have h1 : s - -y = y + s := by ring
          have h2 : y + s - y = s := by ring
          rw [h1, h2, Real.exp_add, mul_assoc]
        rw [hrew]; ring
      have heq_lint : ∫⁻ τ : ℝ, ‖Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖‖ₑ =
          ENNReal.ofReal (∫ τ : ℝ, Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_y (Filter.Eventually.of_forall fun _ => by positivity)]
        refine lintegral_congr fun τ => ?_
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [heq_lint, hval_y]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ ∫ s : ℝ, Real.exp s * |Ai (α * s)| := integral_nonneg fun _ => by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg_bdd y) hnn) (Real.exp_pos _).le
    have hle : ∫⁻ y in Iic h_tilde1, ∫⁻ τ : ℝ, ‖Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖‖ₑ ≤
        ∫⁻ y in Iic h_tilde1, ENNReal.ofReal ((∫ s : ℝ, Real.exp s * |Ai (α * s)|) * M * Real.exp y) :=
      setLIntegral_mono_ae
        ((Real.continuous_exp.measurable.const_mul _).ennreal_ofReal.aemeasurable)
        (Filter.Eventually.of_forall fun y _ => hinner y)
    refine lt_of_le_of_lt hle ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hexp_Iic.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_lt_top
  -- Continuity of `ψ`:
  have hψ_cont : Continuous ψ := by
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun τ₀ => ?_)
    obtain ⟨M_Ai, hM_Ai, hAi_bdd⟩ := exists_bound_abs_Ai
    have hα1 : 1 ≤ α := le_of_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
    let C_b : ℝ := max M_Ai 1 * M
    let bound : ℝ → ℝ := fun y => C_b * Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2)))
    have hbound_int : IntegrableOn bound (Iic h_tilde1) volume := by
      have h1 := integrableOn_exp_mul_Iic (a := 1 / 3) (by norm_num) h_tilde1
      exact IntegrableOn.congr_fun (h1.const_mul (C_b * Real.exp (-(1 / 3 : ℝ) * (τ₀ - 2))))
        (fun y _ => by dsimp only [bound]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Iic
    refine continuousAt_of_dominated (bound := bound)
      (Filter.Eventually.of_forall fun τ =>
        ((Complex.continuous_ofReal.comp (hAi_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul hg_cont).aestronglyMeasurable)
      ?_ hbound_int
      (Filter.Eventually.of_forall fun y =>
        ((Complex.continuous_ofReal.comp (hAi_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))).mul continuous_const).continuousAt)
    filter_upwards [Metric.ball_mem_nhds τ₀ zero_lt_one] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y _
    have hτ_dist : |τ - τ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
    have hτ_ge : τ₀ - 1 < τ := by linarith [(abs_lt.mp hτ_dist).1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : τ₀ - 2 ≤ y
    · have hexp1 : 1 ≤ Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2))) := Real.one_le_exp (by linarith)
      have h1 : |Ai (α * (τ - y))| ≤ max M_Ai 1 := le_trans (hAi_bdd _) (le_max_left _ _)
      calc |Ai (α * (τ - y))| * ‖g y‖ ≤ max M_Ai 1 * M := mul_le_mul h1 (hg_bdd y) (norm_nonneg _) (by positivity)
        _ ≤ C_b * Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2))) := by
            dsimp only [C_b]; nlinarith [show 0 ≤ max M_Ai 1 * M by positivity]
    · push_neg at hy
      have hdiff : 1 ≤ τ - y := by linarith
      have harg1 : 1 ≤ α * (τ - y) := by nlinarith
      have hsr1 : 1 ≤ Real.sqrt (α * (τ - y)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg1
      have hAi_le : |Ai (α * (τ - y))| ≤ Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2))) := by
        calc |Ai (α * (τ - y))|
            ≤ Real.exp (-(2 / 3 : ℝ) * (α * (τ - y)) * Real.sqrt (α * (τ - y))) := abs_Ai_le_exp_of_one_le harg1
          _ ≤ Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2))) := Real.exp_le_exp.mpr (by nlinarith)
      have h1 : |Ai (α * (τ - y))| ≤ max M_Ai 1 * Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2))) := by
        have hge1 : 1 ≤ max M_Ai 1 := le_max_right _ _
        nlinarith [Real.exp_pos ((1 / 3 : ℝ) * (y - (τ₀ - 2)))]
      calc |Ai (α * (τ - y))| * ‖g y‖
          ≤ (max M_Ai 1 * Real.exp ((1 / 3 : ℝ) * (y - (τ₀ - 2)))) * M :=
            mul_le_mul h1 (hg_bdd y) (norm_nonneg _) (by positivity)
        _ = bound y := by dsimp only [bound, C_b]; ring
  -- `e^τ * ψ(τ)` is in `L¹(ℝ)` and its Fourier transform equals `F_η(1 + iv)`:
  have hψ_int1 : Integrable (fun τ : ℝ => (Real.exp τ : ℂ) * ψ τ) volume := by
    have hdom_int : Integrable (fun τ : ℝ => α * ∫ y in Iic h_tilde1, Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖) volume :=
      (hprod_int.integral_prod_left).const_mul α
    refine hdom_int.mono'
      (((Complex.continuous_ofReal.comp Real.continuous_exp).mul hψ_cont).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos τ)]
    dsimp only [ψ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, ← mul_assoc, mul_comm (Real.exp τ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    calc Real.exp τ * ‖∫ y in Iic h_tilde1, (Ai (α * (τ - y)) : ℂ) * g y‖
        ≤ Real.exp τ * ∫ y in Iic h_tilde1, ‖(Ai (α * (τ - y)) : ℂ) * g y‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le
      _ = ∫ y in Iic h_tilde1, Real.exp τ * |Ai (α * (τ - y))| * ‖g y‖ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hfour_eq : ∀ v : ℝ,
      ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ - (Real.exp τ : ℂ) * (ρ_η τ : ℂ)) = 0 := by
    intro v
    let w : ℂ := 1 + Complex.I * (v : ℂ)
    have hprod_v : Integrable (Function.uncurry fun τ y : ℝ =>
        Complex.exp (w * (τ : ℂ)) * (Ai (α * (τ - y)) : ℂ) * g y) (volume.prod (volume.restrict (Iic h_tilde1))) := by
      refine hprod_int.mono' ?_ ?_
      · exact (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
          (Complex.continuous_ofReal.comp (hAi_cont.comp (continuous_const.mul (continuous_fst.sub continuous_snd))))).mul
          (hg_cont.comp continuous_snd)).aestronglyMeasurable
      · filter_upwards with ⟨τ, y⟩
        change ‖Complex.exp (w * (τ : ℂ)) * (Ai (α * (τ - y)) : ℂ) * g y‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (w * (τ : ℂ)).re = τ := by simp [w]
        rw [hre]
    have hψ_lap : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ) =
        Complex.exp (w ^ 3 / 12) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by
      have h1 : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ) =
          (α : ℂ) * ∫ τ : ℝ, ∫ y in Iic h_tilde1, Complex.exp (w * (τ : ℂ)) * (Ai (α * (τ - y)) : ℂ) * g y := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
        dsimp only [ψ]
        rw [← mul_assoc, ← mul_assoc, mul_comm _ (α : ℂ), mul_assoc, mul_assoc]
        apply congrArg ((α : ℂ) * ·)
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
        rw [Complex.ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
        congr 3; dsimp only [w]; ring
      rw [h1, integral_integral_swap hprod_v]
      have hinner : ∀ y : ℝ, ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (Ai (α * (τ - y)) : ℂ) * g y =
          (Complex.exp (w * (y : ℂ)) * g y) * ∫ s : ℝ, Complex.exp (w * (s : ℂ)) * (Ai (α * s) : ℂ) := fun y => by
        rw [← integral_const_mul, ← integral_sub_right_eq_self (fun τ : ℝ => Complex.exp (w * (τ : ℂ)) * (Ai (α * (τ - y)) : ℂ) * g y) (-y)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        dsimp only
        have hsub1 : s - -y = y + s := by ring
        have hsub2 : y + s - y = s := by ring
        rw [hsub1, hsub2]
        have he : Complex.exp (w * ((y + s : ℝ) : ℂ)) = Complex.exp (w * (y : ℂ)) * Complex.exp (w * (s : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      rw [setIntegral_congr_fun measurableSet_Iic (fun y _ => hinner y), integral_mul_const,
        mul_left_comm, hAi_lap w (by simp [w]), mul_comm]
    have hρη_lap : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * (ρ_η τ : ℂ)) =
        Complex.exp (w ^ 3 / 12) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by
      rw [← hlap_eq v]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    have hint1 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ)) volume :=
      hψ_int1.norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((Complex.continuous_ofReal.comp Real.continuous_exp).mul hψ_cont)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by rw [norm_mul, Complex.norm_exp]; simp)
    have hint2 : Integrable (fun τ : ℝ => Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * (ρ_η τ : ℂ))) volume :=
      hρη_int1.mono' (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (Complex.continuous_ofReal.comp hρη_cont))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; simp)
    have hsub : ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ - (Real.exp τ : ℂ) * (ρ_η τ : ℂ)) =
        (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * ψ τ)) -
        (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) * ((Real.exp τ : ℂ) * (ρ_η τ : ℂ))) := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_); ring
    rw [hsub, hψ_lap, hρη_lap, sub_self]
  have hdiff_int : Integrable (fun τ : ℝ => (Real.exp τ : ℂ) * ψ τ - (Real.exp τ : ℂ) * (ρ_η τ : ℂ)) volume := by
    have h2 : Integrable (fun τ : ℝ => (Real.exp τ : ℂ) * (ρ_η τ : ℂ)) volume :=
      hρη_int1.mono' (((Complex.continuous_ofReal.comp Real.continuous_exp).mul
        (Complex.continuous_ofReal.comp hρη_cont)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun τ => by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)])
    exact hψ_int1.sub h2
  have hdiff_zero := continuous_complex_eq_zero_of_fourier_eq_zero
    (((Complex.continuous_ofReal.comp Real.continuous_exp).mul hψ_cont).sub
      ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (Complex.continuous_ofReal.comp hρη_cont)))
    hdiff_int hfour_eq
  intro τ
  have h0 := sub_eq_zero.mp (hdiff_zero τ)
  exact (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos τ).ne' : (Real.exp τ : ℂ) ≠ 0) h0).symm

/-! ### Main Theorem: Theorem 1, Part I (`thm:airy`, Converse) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 1, Part I (`thm:airy`, Converse):**
Let `μ = μ₁ - μ₂` be a finite signed Borel measure on `ℝ` satisfying `μ ≤ 0` on `(-∞, 0]`,
`∫ dμ ≥ 0`, `∫ e^{u τ} |dμ(τ)| < ∞` for all `u > 0`, and
`‖F(w)‖ ≤ C exp(h̃ Re w + Re(w³)/12)` on `{Re w > 0}` with `h̃ < |a₁| = -airyZero 0`.
Then `μ₁ = μ₂`. -/
theorem airy_sign_uncertainty_converse
    (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h_neg : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Iic 0 → μ₁ s ≤ μ₂ s)
    (h_tot : μ₂ Set.univ ≤ μ₁ Set.univ)
    (h_exp1 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₁)
    (h_exp2 : ∀ u > (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ)) μ₂)
    {C h_tilde : ℝ} (hC : 0 ≤ C) (hh : h_tilde < -airyZero 0)
    (h_bound : ∀ w : ℂ, 0 < w.re →
      ‖(∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂‖ ≤
        C * Real.exp (h_tilde * w.re + (w ^ 3).re / 12)) :
    μ₁ = μ₂ := by
  let F : ℂ → ℂ := fun w =>
    (∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₁) - ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) ∂μ₂
  -- Step 1: Extract entire density `ρ, ρC`:
  obtain ⟨ρ, ρC, hρ_cont, hρC_diff, hρC_real, hρ_neg, hρ_tot, hρ_int_exp, hF_rep⟩ :=
    airy_converse_step1_density μ₁ μ₂ h_neg h_tot h_exp1 h_exp2 hC h_bound
  -- Step 2: Causal mollification with `η = (-a₀ - h_tilde) / 2 > 0`:
  let η : ℝ := (-airyZero 0 - h_tilde) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let h_tilde1 : ℝ := h_tilde + η
  have hh1 : h_tilde1 < -airyZero 0 := by dsimp only [h_tilde1, η]; linarith
  obtain ⟨φ, C₄, hφ_cd, hφ_nn, hφ_supp, hφ_int1, hC₄_nn, hΦ_diff, hΦ_bound⟩ :=
    causal_mollifier_exists hη
  let Φ : ℂ → ℂ := fun w => ∫ t : ℝ, Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)
  let ρ_η : ℝ → ℝ := fun τ => ∫ t : ℝ, φ t * ρ (τ + t)
  let ρ_ηC : ℂ → ℂ := fun ζ => ∫ t : ℝ, (φ t : ℂ) * ρC (ζ + (t : ℂ))
  have hφ_csupp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
      by_contra hnot; exact ht (hφ_supp t fun h => hnot ⟨h.1.le, h.2.le⟩)
  -- `ρ_ηC` is entire and extends `ρ_η`:
  have hρηC_real : ∀ τ : ℝ, ρ_ηC (τ : ℂ) = (ρ_η τ : ℂ) := fun τ => by
    dsimp only [ρ_ηC, ρ_η]
    have hrew : (fun t : ℝ => (φ t : ℂ) * ρC ((τ : ℂ) + (t : ℂ))) =
        fun t : ℝ => ((φ t * ρ (τ + t) : ℝ) : ℂ) := by
      ext t; rw [← Complex.ofReal_add, hρC_real, Complex.ofReal_mul]
    rw [hrew]; exact integral_ofReal
  have hρηC_diff : Differentiable ℂ ρ_ηC := by
    intro ζ₀
    -- On `Metric.ball ζ₀ 1`, `‖deriv ρC (ζ + t)‖` is bounded on compact `closedBall ζ₀ 1 + [-η, 0]`:
    have hK_comp : IsCompact (Metric.closedBall ζ₀ (1 + η)) := isCompact_closedBall _ _
    have hd_cont : Continuous (deriv ρC) := (hρC_diff.contDiff (n := 2)).continuous_deriv (by norm_num)
    obtain ⟨M_d, hM_d⟩ := hK_comp.exists_bound_of_continuousOn hd_cont.continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
      (F := fun ζ t => (φ t : ℂ) * ρC (ζ + (t : ℂ)))
      (F' := fun ζ t => (φ t : ℂ) * deriv ρC (ζ + (t : ℂ)))
      (x₀ := ζ₀) (s := Metric.ball ζ₀ 1) (Metric.ball_mem_nhds ζ₀ zero_lt_one)
      (bound := fun t => max M_d 0 * φ t) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
    · filter_upwards with ζ
      exact ((Complex.continuous_ofReal.comp hφ_cd.continuous).mul
        (hρC_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal))).aestronglyMeasurable
    · exact (((Complex.continuous_ofReal.comp hφ_cd.continuous).mul
        (hρC_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal))).integrable_of_hasCompactSupport
          (hφ_csupp.comp_left Complex.ofReal_zero |>.mul_right))
    · exact ((Complex.continuous_ofReal.comp hφ_cd.continuous).mul
        (hd_cont.comp (continuous_const.add Complex.continuous_ofReal))).aestronglyMeasurable
    · filter_upwards with t ζ hζ
      by_cases ht : t ∈ Ioo (-η) 0
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
        have hmem : ζ + (t : ℂ) ∈ Metric.closedBall ζ₀ (1 + η) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : ‖ζ - ζ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          have h2 : ‖(t : ℂ)‖ ≤ η := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨ht.1.le, by linarith [ht.2, hη]⟩
          calc ‖ζ + (t : ℂ) - ζ₀‖ = ‖(ζ - ζ₀) + (t : ℂ)‖ := by congr 1; ring
            _ ≤ ‖ζ - ζ₀‖ + ‖(t : ℂ)‖ := norm_add_le _ _
            _ ≤ 1 + η := by linarith
        have hd_le : ‖deriv ρC (ζ + (t : ℂ))‖ ≤ max M_d 0 := le_trans (hM_d _ hmem) (le_max_left _ _)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd_le (hφ_nn t)
      · rw [hφ_supp t ht, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
    · exact (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_csupp).const_mul _
    · filter_upwards with t ζ _
      have h1 := ((hρC_diff (ζ + (t : ℂ))).hasDerivAt).comp ζ ((hasDerivAt_id' ζ).add_const (t : ℂ))
      exact (h1.const_mul (φ t : ℂ)).congr_deriv (by ring)
  have hρη_cont : Continuous ρ_η := by
    have h1 : Continuous (fun τ : ℝ => (ρ_ηC (τ : ℂ)).re) :=
      Complex.continuous_re.comp (hρηC_diff.continuous.comp Complex.continuous_ofReal)
    exact h1.congr fun τ => by rw [hρηC_real τ, Complex.ofReal_re]
  -- Sign of `ρ_η`: `ρ_η τ ≤ 0` for all `τ ≤ 0`:
  have hρη_neg : ∀ τ ≤ (0 : ℝ), ρ_η τ ≤ 0 := fun τ hτ =>
    integral_nonpos fun t => by
      by_cases ht : t ∈ Ioo (-η) 0
      · exact mul_nonpos_of_nonneg_of_nonpos (hφ_nn t) (hρ_neg (τ + t) (by linarith [ht.2]))
      · rw [hφ_supp t ht, zero_mul]; exact le_rfl
  -- Weighted `L¹` integrability of `ρ_η` and Laplace transform `F_η(w) = F(w) * Φ(w)`:
  have hρη_int_exp : ∀ u ≥ (0 : ℝ), Integrable (fun τ : ℝ => Real.exp (u * τ) * |ρ_η τ|) volume := by
    intro u hu
    -- Joint integrability of `e^{u τ} φ(t) |ρ(τ + t)|`:
    have hjoint : Integrable (fun p : ℝ × ℝ => Real.exp (u * p.1) * φ p.2 * |ρ (p.1 + p.2)|) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (u * p.1) * φ p.2 * |ρ (p.1 + p.2)|) (volume.prod volume) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hφ_cd.continuous.comp continuous_snd)).mul
          ((hρ_cont.comp (continuous_fst.add continuous_snd)).abs)).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
      have hinner : ∀ t : ℝ, ∫⁻ τ : ℝ, ‖Real.exp (u * τ) * φ t * |ρ (τ + t)|‖ₑ =
          ENNReal.ofReal (Real.exp (-u * t) * φ t * ∫ s : ℝ, Real.exp (u * s) * |ρ s|) := by
        intro t
        have hint_t : Integrable (fun τ : ℝ => Real.exp (u * τ) * φ t * |ρ (τ + t)|) volume := by
          have h := (hρ_int_exp u hu).comp_add_right t
          refine (h.const_mul (Real.exp (-u * t) * φ t)).congr (Filter.Eventually.of_forall fun τ => ?_)
          dsimp only [Function.comp_def]
          rw [mul_comm (Real.exp (-u * t)) (φ t), mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
          have : -u * t + u * (τ + t) = u * τ := by ring
          rw [this]; ring
        have hval : ∫ τ : ℝ, Real.exp (u * τ) * φ t * |ρ (τ + t)| =
            Real.exp (-u * t) * φ t * ∫ s : ℝ, Real.exp (u * s) * |ρ s| := by
          rw [← integral_add_right_eq_self (fun s => Real.exp (u * s) * |ρ s|) t, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          have he : Real.exp (-u * t) * Real.exp (u * (τ + t)) = Real.exp (u * τ) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (u * τ) * φ t * |ρ (τ + t)|
              = (Real.exp (-u * t) * Real.exp (u * (τ + t))) * φ t * |ρ (τ + t)| := by rw [he]
            _ = Real.exp (-u * t) * φ t * (Real.exp (u * (τ + t)) * |ρ (τ + t)|) := by ring
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun τ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn t)) (abs_nonneg _))]
        refine lintegral_congr fun τ => ?_
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn t)) (abs_nonneg _))]
      simp_rw [hinner]
      have hint_t : Integrable (fun t : ℝ => Real.exp (-u * t) * φ t * ∫ s : ℝ, Real.exp (u * s) * |ρ s|) volume :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hφ_cd.continuous).mul continuous_const).integrable_of_hasCompactSupport
          ((hφ_csupp.mul_left).mul_right)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn _)) (integral_nonneg fun _ => by positivity))]
      exact ENNReal.ofReal_lt_top
    refine (hjoint.integral_prod_left).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hρη_cont.abs).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [ρ_η]
    calc Real.exp (u * τ) * |∫ t : ℝ, φ t * ρ (τ + t)|
        ≤ Real.exp (u * τ) * ∫ t : ℝ, |φ t * ρ (τ + t)| := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t : ℝ => φ t * ρ (τ + t))
      _ = ∫ t : ℝ, Real.exp (u * τ) * φ t * |ρ (τ + t)| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nn t), mul_assoc]
  have hFη_eq : ∀ w : ℂ, 0 ≤ w.re →
      ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ_η τ : ℂ) = F w * Φ w := by
    intro w hw
    have hprod_w : Integrable (Function.uncurry fun τ t : ℝ =>
        Complex.exp (w * (τ : ℂ)) * (φ t : ℂ) * (ρ (τ + t) : ℂ)) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (w.re * p.1) * φ p.2 * |ρ (p.1 + p.2)|) (volume.prod volume) := by
        have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (w.re * p.1) * φ p.2 * |ρ (p.1 + p.2)|) (volume.prod volume) :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hφ_cd.continuous.comp continuous_snd)).mul
            ((hρ_cont.comp (continuous_fst.add continuous_snd)).abs)).aestronglyMeasurable
        refine ⟨hmeas, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm]
        have hinner : ∀ t : ℝ, ∫⁻ τ : ℝ, ‖Real.exp (w.re * τ) * φ t * |ρ (τ + t)|‖ₑ =
            ENNReal.ofReal (Real.exp (-w.re * t) * φ t * ∫ s : ℝ, Real.exp (w.re * s) * |ρ s|) := fun t => by
          have hint_t : Integrable (fun τ : ℝ => Real.exp (w.re * τ) * φ t * |ρ (τ + t)|) volume := by
            have h := (hρ_int_exp w.re hw).comp_add_right t
            refine (h.const_mul (Real.exp (-w.re * t) * φ t)).congr (Filter.Eventually.of_forall fun τ => ?_)
            dsimp only [Function.comp_def]
            rw [mul_comm (Real.exp (-w.re * t)) (φ t), mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
            have : -w.re * t + w.re * (τ + t) = w.re * τ := by ring
            rw [this]; ring
          have hval : ∫ τ : ℝ, Real.exp (w.re * τ) * φ t * |ρ (τ + t)| =
              Real.exp (-w.re * t) * φ t * ∫ s : ℝ, Real.exp (w.re * s) * |ρ s| := by
            rw [← integral_add_right_eq_self (fun s => Real.exp (w.re * s) * |ρ s|) t, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
            have he : Real.exp (-w.re * t) * Real.exp (w.re * (τ + t)) = Real.exp (w.re * τ) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (w.re * τ) * φ t * |ρ (τ + t)|
                = (Real.exp (-w.re * t) * Real.exp (w.re * (τ + t))) * φ t * |ρ (τ + t)| := by rw [he]
              _ = Real.exp (-w.re * t) * φ t * (Real.exp (w.re * (τ + t)) * |ρ (τ + t)|) := by ring
          rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun τ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn t)) (abs_nonneg _))]
          refine lintegral_congr fun τ => ?_
          rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn t)) (abs_nonneg _))]
        simp_rw [hinner]
        have hint_t : Integrable (fun t : ℝ => Real.exp (-w.re * t) * φ t * ∫ s : ℝ, Real.exp (w.re * s) * |ρ s|) volume :=
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hφ_cd.continuous).mul continuous_const).integrable_of_hasCompactSupport
            ((hφ_csupp.mul_left).mul_right)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_t (Filter.Eventually.of_forall fun _ =>
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nn _)) (integral_nonneg fun _ => by positivity))]
        exact ENNReal.ofReal_lt_top
      refine hdom.mono' ?_ ?_
      · exact (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
          (Complex.continuous_ofReal.comp (hφ_cd.continuous.comp continuous_snd))).mul
          (Complex.continuous_ofReal.comp (hρ_cont.comp (continuous_fst.add continuous_snd)))).aestronglyMeasurable
      · filter_upwards with ⟨τ, t⟩
        change ‖Complex.exp (w * (τ : ℂ)) * (φ t : ℂ) * (ρ (τ + t) : ℂ)‖ ≤ _
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hφ_nn t)]
        have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
        rw [hre]
    have h1 : ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ_η τ : ℂ) =
        ∫ τ : ℝ, ∫ t : ℝ, Complex.exp (w * (τ : ℂ)) * (φ t : ℂ) * (ρ (τ + t) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [← hρηC_real τ]; dsimp only [ρ_ηC]; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← Complex.ofReal_add, hρC_real, mul_assoc]
    rw [h1, integral_integral_swap hprod_w]
    have hinner : ∀ t : ℝ, ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (φ t : ℂ) * (ρ (τ + t) : ℂ) =
        (Complex.exp (-w * (t : ℂ)) * (φ t : ℂ)) * F w := fun t => by
      dsimp only [F]
      rw [hF_rep w hw, ← integral_add_right_eq_self (fun s : ℝ => Complex.exp (w * (s : ℂ)) * (ρ s : ℂ)) t, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      have he : Complex.exp (-w * (t : ℂ)) * Complex.exp (w * ((τ + t : ℝ) : ℂ)) = Complex.exp (w * (τ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (w * (τ : ℂ)) * (φ t : ℂ) * (ρ (τ + t) : ℂ)
          = (Complex.exp (-w * (t : ℂ)) * Complex.exp (w * ((τ + t : ℝ) : ℂ))) * (φ t : ℂ) * (ρ (τ + t) : ℂ) := by rw [he]
        _ = Complex.exp (-w * (t : ℂ)) * (φ t : ℂ) * (Complex.exp (w * ((τ + t : ℝ) : ℂ)) * (ρ (τ + t) : ℂ)) := by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_mul_const, mul_comm]
  have hρη_tot : 0 ≤ ∫ τ : ℝ, ρ_η τ := by
    have h0 := congrArg Complex.re (hFη_eq 0 (le_refl 0))
    have hΦ0 : Φ 0 = 1 := by
      dsimp only [Φ]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [show (∫ t : ℝ, (φ t : ℂ)) = ((∫ t : ℝ, φ t : ℝ) : ℂ) from integral_ofReal, hφ_int1, Complex.ofReal_one]
    have hF0 : (F 0).re = ∫ τ : ℝ, ρ τ := by
      dsimp only [F]; rw [hF_rep 0 (le_refl 0)]; simp only [zero_mul, Complex.exp_zero, one_mul]
      rw [show (∫ τ : ℝ, (ρ τ : ℂ)) = ((∫ τ : ℝ, ρ τ : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
    rw [hΦ0, mul_one, hF0] at h0
    simp only [zero_mul, Complex.exp_zero, one_mul] at h0
    rw [show (∫ τ : ℝ, (ρ_η τ : ℂ)) = ((∫ τ : ℝ, ρ_η τ : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re] at h0
    linarith
  -- Step 2b: Apply `halfplane_laplace_rep` to `G_η(w) := F(w) * Φ(w) * exp(-h_tilde1 * w - w³ / 12)`:
  let G_η : ℂ → ℂ := fun w => F w * Φ w * Complex.exp (-(h_tilde1 : ℂ) * w - w ^ 3 / 12)
  have hF_cont : ContinuousOn F {w : ℂ | 0 ≤ w.re} := by
    intro w₀ hw₀
    have hball_int : Integrable (fun τ : ℝ => (1 + Real.exp ((w₀.re + 1) * τ)) * |ρ τ|) volume := by
      have h0 := hρ_int_exp 0 (le_refl 0)
      have h1 := hρ_int_exp (w₀.re + 1) (by linarith [Set.mem_setOf.mp hw₀])
      exact (h0.add h1).congr (Filter.Eventually.of_forall fun τ => by simp; ring)
    have hcont_w : ContinuousWithinAt (fun w : ℂ => ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)) {w : ℂ | 0 ≤ w.re} w₀ := by
      refine continuousWithinAt_of_dominated (bound := fun τ => (1 + Real.exp ((w₀.re + 1) * τ)) * |ρ τ|)
        (Filter.Eventually.of_forall fun w =>
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable)
        ?_ hball_int
        (Filter.Eventually.of_forall fun τ =>
          ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousWithinAt)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w₀ zero_lt_one), self_mem_nhdsWithin] with w hw_ball hw_ge
      filter_upwards with τ
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
      rw [hre]
      have hw_le : w.re ≤ w₀.re + 1 := by
        have h1 : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
        have h2 := Complex.abs_re_le_norm (w - w₀)
        rw [Complex.sub_re] at h2; linarith [le_abs_self (w.re - w₀.re)]
      have hexp_le : Real.exp (w.re * τ) ≤ 1 + Real.exp ((w₀.re + 1) * τ) := by
        by_cases hτ : 0 ≤ τ
        · have : Real.exp (w.re * τ) ≤ Real.exp ((w₀.re + 1) * τ) := Real.exp_le_exp.mpr (by nlinarith)
          linarith
        · have : Real.exp (w.re * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_setOf.mp hw_ge])
          linarith [Real.exp_pos ((w₀.re + 1) * τ)]
      exact mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    exact hcont_w.congr (fun w hw => hF_rep w hw) (hF_rep w₀ hw₀)
  have hF_holo : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
    intro w₀ hw₀
    have hw₀' : 0 < w₀.re := Set.mem_setOf.mp hw₀
    let r : ℝ := min (w₀.re / 2) 1
    have hr : 0 < r := lt_min (by positivity) zero_lt_one
    have hdom_int : Integrable (fun τ : ℝ => |τ| * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) * |ρ τ|) volume := by
      -- `|τ| ≤ e^{ε τ} + e^{-ε τ}` with `ε = r / 2`, so bounded by `C * (e^{(w₀.re - 3r/2) τ} + e^{(w₀.re + 3r/2) τ}) * |ρ τ|`!
      let δ : ℝ := r / 2
      have hδ : 0 < δ := by positivity
      have ha_nn : 0 ≤ w₀.re - 3 * δ := by
        have : r ≤ w₀.re / 2 := min_le_left _ _
        dsimp only [δ]; linarith
      have h1 := hρ_int_exp (w₀.re - 3 * δ) ha_nn
      have h2 := hρ_int_exp (w₀.re + 3 * δ) (by linarith)
      refine ((h1.add h2).const_mul (3 / δ)).mono'
        (((continuous_abs.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul hρ_cont.abs).aestronglyMeasurable) ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hτ_le : |τ| ≤ (1 / δ) * (Real.exp (δ * τ) + Real.exp (-δ * τ)) := by
        have hpos : δ * |τ| ≤ Real.exp (δ * |τ|) := by linarith [Real.add_one_le_exp (δ * |τ|)]
        have hexp_abs : Real.exp (δ * |τ|) ≤ Real.exp (δ * τ) + Real.exp (-δ * τ) := by
          rcases le_total 0 τ with h | h
          · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-δ * τ)]
          · rw [abs_of_nonpos h, mul_neg, ← neg_mul]; linarith [Real.exp_pos (δ * τ)]
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]; linarith
      have hprod_le : (Real.exp (δ * τ) + Real.exp (-δ * τ)) * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) ≤
          3 * (Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ)) := by
        -- Every cross term `e^{a τ}` has `a ∈ [w₀.re - 3δ, w₀.re + 3δ]`, so `e^{a τ} ≤ e^{(w₀.re - 3δ) τ} + e^{(w₀.re + 3δ) τ}`!
        have hmid : ∀ a : ℝ, w₀.re - 3 * δ ≤ a → a ≤ w₀.re + 3 * δ →
            Real.exp (a * τ) ≤ Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ) := fun a ha1 ha2 => by
          rcases le_total 0 τ with h | h
          · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha2 h), Real.exp_pos ((w₀.re - 3 * δ) * τ)]
          · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha1 h), Real.exp_pos ((w₀.re + 3 * δ) * τ)]
        have hr2 : r = 2 * δ := by dsimp only [δ]; ring
        have e1 : Real.exp (δ * τ) * Real.exp ((w₀.re - r) * τ) = Real.exp ((w₀.re - δ) * τ) := by
          rw [← Real.exp_add]; congr 1; rw [hr2]; ring
        have e2 : Real.exp (δ * τ) * Real.exp ((w₀.re + r) * τ) = Real.exp ((w₀.re + 3 * δ) * τ) := by
          rw [← Real.exp_add]; congr 1; rw [hr2]; ring
        have e3 : Real.exp (-δ * τ) * Real.exp ((w₀.re - r) * τ) = Real.exp ((w₀.re - 3 * δ) * τ) := by
          rw [← Real.exp_add]; congr 1; rw [hr2]; ring
        have e4 : Real.exp (-δ * τ) * Real.exp ((w₀.re + r) * τ) = Real.exp ((w₀.re + δ) * τ) := by
          rw [← Real.exp_add]; congr 1; rw [hr2]; ring
        have hm1 := hmid (w₀.re - δ) (by linarith) (by linarith)
        have hm4 := hmid (w₀.re + δ) (by linarith) (by linarith)
        have hsum_eq : (Real.exp (δ * τ) + Real.exp (-δ * τ)) * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) =
            Real.exp ((w₀.re - δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ) + Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + δ) * τ) := by
          rw [← e1, ← e2, ← e3, ← e4]; ring
        linarith
      have hstep1 : |τ| * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) ≤
          (3 / δ) * (Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ)) := by
        calc |τ| * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ))
            ≤ ((1 / δ) * (Real.exp (δ * τ) + Real.exp (-δ * τ))) * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) :=
              mul_le_mul_of_nonneg_right hτ_le (by positivity)
          _ = (1 / δ) * ((Real.exp (δ * τ) + Real.exp (-δ * τ)) * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ))) := by ring
          _ ≤ (1 / δ) * (3 * (Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ))) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (3 / δ) * (Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ)) := by ring
      have hstep2 := mul_le_mul_of_nonneg_right hstep1 (abs_nonneg (ρ τ))
      have hrew : (3 / δ) * (Real.exp ((w₀.re - 3 * δ) * τ) * |ρ τ| + Real.exp ((w₀.re + 3 * δ) * τ) * |ρ τ|) =
          (3 / δ) * (Real.exp ((w₀.re - 3 * δ) * τ) + Real.exp ((w₀.re + 3 * δ) * τ)) * |ρ τ| := by ring
      dsimp only [Pi.add_apply]; linarith
    have hd_rep : DifferentiableAt ℂ (fun w : ℂ => ∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)) w₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
        (F := fun w τ => Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ))
        (F' := fun w τ => (τ : ℂ) * Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ))
        (x₀ := w₀) (s := Metric.ball w₀ r) (Metric.ball_mem_nhds w₀ hr)
        (bound := fun τ => |τ| * (Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ)) * |ρ τ|)
        ?_ ?_ ?_ ?_ hdom_int ?_).2.differentiableAt
      · filter_upwards with w
        exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable
      · exact (hρ_int_exp w₀.re hw₀'.le).mono'
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun τ => by
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp)
      · exact ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
          (Complex.continuous_ofReal.comp hρ_cont)).aestronglyMeasurable
      · filter_upwards with τ w hw
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (w * (τ : ℂ)).re = w.re * τ := by simp
        rw [hre]
        have hwr : |w.re - w₀.re| < r := by
          have h1 : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          exact lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)) h1
        have hwr1 : w₀.re - r ≤ w.re := by linarith [(abs_lt.mp hwr).1]
        have hwr2 : w.re ≤ w₀.re + r := by linarith [(abs_lt.mp hwr).2]
        have hexp_le : Real.exp (w.re * τ) ≤ Real.exp ((w₀.re - r) * τ) + Real.exp ((w₀.re + r) * τ) := by
          rcases le_total 0 τ with h | h
          · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwr2 h), Real.exp_pos ((w₀.re - r) * τ)]
          · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hwr1 h), Real.exp_pos ((w₀.re + r) * τ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg τ)) (abs_nonneg _)
      · filter_upwards with τ w _
        have h1 := ((hasDerivAt_id' w).mul_const (τ : ℂ)).cexp.mul_const (ρ τ : ℂ)
        exact h1.congr_deriv (by ring)
    have hdiff_F : DifferentiableAt ℂ F w₀ := by
      refine hd_rep.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) Complex.continuous_re).mem_nhds hw₀'] with w hw
      exact hF_rep w (le_of_lt hw)
    exact hdiff_F.differentiableWithinAt
  have hG_holo : DifferentiableOn ℂ G_η {w : ℂ | 0 < w.re} :=
    (hF_holo.mul hΦ_diff.differentiableOn).mul
      ((differentiable_const _ |>.mul differentiable_id |>.sub (differentiable_id.pow 3 |>.div_const 12)).cexp.differentiableOn)
  have hG_cont : ContinuousOn G_η {w : ℂ | 0 ≤ w.re} :=
    (hF_cont.mul hΦ_diff.continuous.continuousOn).mul
      ((Complex.continuous_exp.comp ((continuous_const.mul continuous_id).sub ((continuous_id.pow 3).div_const 12))).continuousOn)
  let M_L1 : ℝ := ∫ τ : ℝ, |ρ τ|
  have hM_L1_nn : 0 ≤ M_L1 := integral_nonneg fun _ => abs_nonneg _
  let C_G : ℝ := max C M_L1 * C₄
  have hG_bound : ∀ (u v : ℝ), 0 ≤ u → ‖G_η ((u : ℂ) + Complex.I * (v : ℂ))‖ ≤ C_G / (1 + |v|) ^ 4 := by
    intro u v hu
    let w : ℂ := (u : ℂ) + Complex.I * (v : ℂ)
    have hw_re : w.re = u := by simp [w]
    dsimp only [G_η]
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre_exp : (-(h_tilde1 : ℂ) * w - w ^ 3 / 12).re = -h_tilde1 * u - (w ^ 3).re / 12 := by
      simp [w]
    rw [hre_exp]
    rcases eq_or_lt_of_le hu with rfl | hpos
    · have hF0 : ‖F w‖ ≤ M_L1 := by
        dsimp only [F]
        rw [hF_rep w (by simp [w])]
        calc ‖∫ τ : ℝ, Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)‖
            ≤ ∫ τ : ℝ, ‖Complex.exp (w * (τ : ℂ)) * (ρ τ : ℂ)‖ := norm_integral_le_integral_norm _
          _ = M_L1 := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
              have : (w * (τ : ℂ)).re = 0 := by simp [w]
              rw [this, Real.exp_zero, one_mul]
      have hw3_re : (w ^ 3).re = 0 := by
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        have : w ^ 3 = Complex.I * ((-v ^ 3 : ℝ) : ℂ) := by
          dsimp only [w]; rw [Complex.ofReal_zero, zero_add, mul_pow, hI3]; push_cast; ring
        rw [this, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
      rw [hw3_re, mul_zero, zero_div, sub_zero, Real.exp_zero, mul_one]
      have hΦ0 := hΦ_bound 0 v (le_refl 0)
      rw [mul_zero, Real.exp_zero, mul_one] at hΦ0
      calc ‖F w‖ * ‖Φ w‖ ≤ M_L1 * (C₄ / (1 + |v|) ^ 4) := mul_le_mul hF0 hΦ0 (norm_nonneg _) hM_L1_nn
        _ ≤ C_G / (1 + |v|) ^ 4 := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C M_L1) hC₄_nn) (by positivity)
    · have hFb := h_bound w (by simp [w, hpos])
      rw [hw_re] at hFb
      have hΦb := hΦ_bound u v hu
      have hexp_cancel : Real.exp (h_tilde * u + (w ^ 3).re / 12) * Real.exp (η * u) *
          Real.exp (-h_tilde1 * u - (w ^ 3).re / 12) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : h_tilde * u + (w ^ 3).re / 12 + η * u + (-h_tilde1 * u - (w ^ 3).re / 12) = 0 := by
          dsimp only [h_tilde1]; ring
        rw [this, Real.exp_zero]
      calc ‖F w‖ * ‖Φ w‖ * Real.exp (-h_tilde1 * u - (w ^ 3).re / 12)
          ≤ (C * Real.exp (h_tilde * u + (w ^ 3).re / 12)) * (C₄ * Real.exp (η * u) / (1 + |v|) ^ 4) *
              Real.exp (-h_tilde1 * u - (w ^ 3).re / 12) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hFb hΦb (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
        _ = (C * C₄ / (1 + |v|) ^ 4) * (Real.exp (h_tilde * u + (w ^ 3).re / 12) * Real.exp (η * u) *
              Real.exp (-h_tilde1 * u - (w ^ 3).re / 12)) := by ring
        _ = C * C₄ / (1 + |v|) ^ 4 := by rw [hexp_cancel, mul_one]
        _ ≤ C_G / (1 + |v|) ^ 4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C M_L1) hC₄_nn) (by positivity)
  obtain ⟨⟨M_g, hM_g, hgt_bdd⟩, ⟨gtilde', hgt_deriv, M_g', hM_g', hgt'_bdd⟩, hgt_zero, hG_lap⟩ :=
    halfplane_laplace_rep (by positivity : 0 ≤ C_G) hG_holo hG_cont hG_bound
  let gtilde : ℝ → ℂ := fun x =>
    (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, G_η (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))
  let g : ℝ → ℂ := fun y => gtilde (y - h_tilde1)
  have hg_cont : Continuous g :=
    (continuous_iff_continuousAt.mpr fun x => (hgt_deriv x).continuousAt).comp (continuous_id.sub continuous_const)
  -- `F_η(w) = exp(w³/12) ∫_{y ≤ h̃₁} e^{wy} g(y) dy` for all `Re w > 0`:
  have hFη_g : ∀ w : ℂ, 0 < w.re →
      F w * Φ w = Complex.exp (w ^ 3 / 12) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by
    intro w hw
    have h1 := hG_lap w hw
    have hshift : ∫ x in Iic (0 : ℝ), Complex.exp (w * (x : ℂ)) * gtilde x =
        Complex.exp (-(h_tilde1 : ℂ) * w) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
        ← integral_sub_right_eq_self (fun y : ℝ => (Iic h_tilde1).indicator (fun y => Complex.exp (-(h_tilde1 : ℂ) * w) * (Complex.exp (w * (y : ℂ)) * g y)) y) (-h_tilde1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change (Iic (0 : ℝ)).indicator (fun x => Complex.exp (w * (x : ℂ)) * gtilde x) x =
        (Iic h_tilde1).indicator (fun y => Complex.exp (-(h_tilde1 : ℂ) * w) * (Complex.exp (w * (y : ℂ)) * g y)) (x - -h_tilde1)
      have hsub : x - -h_tilde1 = x + h_tilde1 := by ring
      rw [hsub]
      by_cases hx : x ≤ 0
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx), Set.indicator_of_mem (Set.mem_Iic.mpr (by linarith))]
        dsimp only [g]; rw [add_sub_cancel_right, ← mul_assoc (Complex.exp (-(h_tilde1 : ℂ) * w)), ← Complex.exp_add]
        have heq : -(h_tilde1 : ℂ) * w + w * ((x + h_tilde1 : ℝ) : ℂ) = w * (x : ℂ) := by push_cast; ring
        rw [heq]
      · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Iic.mp h)),
          Set.indicator_of_notMem (fun h => hx (by linarith [Set.mem_Iic.mp h]))]
    rw [hshift] at h1
    dsimp only [G_η] at h1
    have hcancel : Complex.exp (-(h_tilde1 : ℂ) * w - w ^ 3 / 12) * Complex.exp ((h_tilde1 : ℂ) * w + w ^ 3 / 12) = 1 := by
      rw [← Complex.exp_add]
      have : -(h_tilde1 : ℂ) * w - w ^ 3 / 12 + ((h_tilde1 : ℂ) * w + w ^ 3 / 12) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc F w * Φ w = (F w * Φ w * Complex.exp (-(h_tilde1 : ℂ) * w - w ^ 3 / 12)) * Complex.exp ((h_tilde1 : ℂ) * w + w ^ 3 / 12) := by
          rw [mul_assoc, hcancel, mul_one]
      _ = (Complex.exp (-(h_tilde1 : ℂ) * w) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y) *
            Complex.exp ((h_tilde1 : ℂ) * w + w ^ 3 / 12) := by rw [h1]
      _ = (Complex.exp (-(h_tilde1 : ℂ) * w) * Complex.exp ((h_tilde1 : ℂ) * w + w ^ 3 / 12)) *
            ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by ring
      _ = Complex.exp (w ^ 3 / 12) * ∫ y in Iic h_tilde1, Complex.exp (w * (y : ℂ)) * g y := by
          rw [← Complex.exp_add]; congr 2; ring
  -- Step 2c: Airy representation `eq:airy-rep`:
  have hairy_rep : ∀ τ : ℝ, (ρ_η τ : ℂ) =
      (((4 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * ∫ y in Iic h_tilde1, (Ai ((4 : ℝ) ^ (1 / 3 : ℝ) * (τ - y)) : ℂ) * g y :=
    airy_converse_airy_rep hM_g hρη_cont
      (by simpa using hρη_int_exp 1 zero_le_one) hg_cont (fun y => hgt_bdd (y - h_tilde1))
      (fun v => by rw [hFη_eq _ (by simp), hFη_g _ (by simp)])
  -- Step 3 & 4: For EVERY `h_* ∈ (h_tilde1, -airyZero 0)`, prove `ρ_η (h_* + airyZero 0) = 0`!
  let α : ℝ := (4 : ℝ) ^ (1 / 3 : ℝ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hρη_zero_on : ∀ h_star : ℝ, h_tilde1 < h_star → h_star < -airyZero 0 → ρ_η (h_star + airyZero 0) = 0 := by
    intro h_star hh1_lt hstar_lt
    let δ₀ : ℝ := h_star - h_tilde1
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hh1_lt
    let q : ℝ → ℂ := fun z => g (h_star - z)
    let q' : ℝ → ℂ := fun z => -gtilde' (h_star - z - h_tilde1)
    have hq_zero : ∀ x ≤ δ₀, q x = 0 := fun x hx => by
      by_cases hlt : x < δ₀
      · exact hgt_zero (h_star - x - h_tilde1) (by dsimp only [δ₀] at hlt; linarith)
      · have heq : x = δ₀ := le_antisymm hx (le_of_not_gt hlt)
        subst heq
        -- By continuity of `g`, `g(h_tilde1) = lim_{y ↓ h_tilde1} g(y) = 0`:
        have hlim1 : Tendsto (fun k : ℕ => g (h_tilde1 + 1 / ((k : ℝ) + 1))) atTop (nhds (g h_tilde1)) :=
          (hg_cont.tendsto h_tilde1).comp (by
            simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        have hlim0 : Tendsto (fun k : ℕ => g (h_tilde1 + 1 / ((k : ℝ) + 1))) atTop (nhds 0) :=
          tendsto_const_nhds.congr fun k => by
            dsimp only [g]; rw [add_sub_cancel_left]
            exact (hgt_zero _ (by positivity)).symm
        dsimp only [q]; rw [show h_star - δ₀ = h_tilde1 by dsimp only [δ₀]; ring]
        exact tendsto_nhds_unique hlim1 hlim0
    have hq_deriv : ∀ x : ℝ, HasDerivAt q (q' x) x := fun x => by
      have h1 := (hgt_deriv (h_star - x - h_tilde1)).scomp x (((hasDerivAt_id' x).const_sub h_star).sub_const h_tilde1)
      refine h1.congr_deriv ?_; dsimp only [q']; simp
    -- Continuity of `q'` (wait: `gtilde'` is the derivative of `gtilde`, is `gtilde'` continuous?):
    -- Wait: we only know `gtilde'` from `halfplane_laplace_rep`, which didn't export `Continuous gtilde'`!
    -- Wait: `abel_representation_of_C1` used `hq'_cont : Continuous q'` ONLY for `aestronglyMeasurable` and `intervalIntegrable`!
    -- Even better: `gtilde` is `C¹` AND `gtilde' x = (2π)⁻¹ ∫ v, (-iv) G_η(iv) e^{-ivx} dv` IS continuous, OR
    -- we can just check if `q` is `C¹`? Wait: `gtilde'` from `halfplane_laplace_rep` is EXISTENTIALLY quantified, so we know
    -- `∀ x, HasDerivAt gtilde (gtilde' x) x` — hence `gtilde' = deriv gtilde`!
    -- And `gtilde` is literally `(2π)⁻¹ ∫ v, G_η(iv) e^{-ivx} dv`, whose derivative IS continuous!
    have hgt'_cont : Continuous gtilde' := by
      -- Since `gtilde' x = (2π)⁻¹ ∫ v, (-iv) G_η(iv) e^{-ivx} dv` (by uniqueness of `HasDerivAt`)!
      have hint_v4 : Integrable (fun v : ℝ => |v| * (C_G / (1 + |v|) ^ 4)) volume := by
        have hsq : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        refine (hsq.const_mul (2 * C_G)).mono'
          ((continuous_abs.mul ((continuous_const : Continuous fun _ : ℝ => C_G).div
            (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_abs).pow 4)
            fun v => (pow_pos (by linarith [abs_nonneg v] : (0 : ℝ) < 1 + |v|) 4).ne')).aestronglyMeasurable) ?_
        filter_upwards with v
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : |v| / (1 + |v|) ^ 4 ≤ 2 * (1 + v ^ 2)⁻¹ := by
          have hle1 : |v| ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
          have hle2 : 1 + v ^ 2 ≤ 2 * (1 + |v|) ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
          rw [div_le_iff₀ (by positivity), mul_comm 2, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (1 + |v|)]
        calc |v| * (C_G / (1 + |v|) ^ 4) = C_G * (|v| / (1 + |v|) ^ 4) := by ring
          _ ≤ C_G * (2 * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * C_G * (1 + v ^ 2)⁻¹ := by ring
      have hG0_cont : Continuous (fun v : ℝ => G_η (Complex.I * (v : ℂ))) :=
        hG_cont.comp_continuous (continuous_const.mul Complex.continuous_ofReal) fun v => by simp
      have hgt'_eq : ∀ x : ℝ, gtilde' x =
          (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, (-Complex.I * (v : ℂ)) * G_η (Complex.I * (v : ℂ)) *
            Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)) := fun x => by
        have hd2 : HasDerivAt gtilde ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, (-Complex.I * (v : ℂ)) * G_η (Complex.I * (v : ℂ)) *
            Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))) x := by
          refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
            (F := fun (x : ℝ) (v : ℝ) => G_η (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)))
            (F' := fun (x : ℝ) (v : ℝ) => (-Complex.I * (v : ℂ)) * G_η (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)))
            (x₀ := x) (s := Set.univ) (bound := fun v => |v| * (C_G / (1 + |v|) ^ 4))
            Filter.univ_mem ?_ ?_ ?_ ?_ hint_v4 ?_).2).const_mul (2 * Real.pi : ℂ)⁻¹
          · filter_upwards with y
            exact (hG0_cont.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
          · have hint_4 : Integrable (fun v : ℝ => C_G / (1 + |v|) ^ 4) volume := by
              have hsq : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
              refine (hsq.const_mul (2 * C_G)).mono'
                (((continuous_const : Continuous fun _ : ℝ => C_G).div
                  (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_abs).pow 4)
                  fun v => (pow_pos (by linarith [abs_nonneg v] : (0 : ℝ) < 1 + |v|) 4).ne').aestronglyMeasurable) ?_
              filter_upwards with v
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hge : 1 ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
              have hle2 : 1 + v ^ 2 ≤ 2 * (1 + |v|) ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
              have h1 : 1 / (1 + |v|) ^ 4 ≤ 2 * (1 + v ^ 2)⁻¹ := by
                rw [div_le_iff₀ (by positivity), mul_comm 2, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
                nlinarith [sq_nonneg (1 + |v|)]
              calc C_G / (1 + |v|) ^ 4 = C_G * (1 / (1 + |v|) ^ 4) := by ring
                _ ≤ C_G * (2 * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = 2 * C_G * (1 + v ^ 2)⁻¹ := by ring
            exact hint_4.mono' ((hG0_cont.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun v => by
                rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
                  zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
                simpa using hG_bound 0 v (le_refl 0))
          · exact (((continuous_const.mul Complex.continuous_ofReal).mul hG0_cont).mul
              (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
          · filter_upwards with v y _
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_exp]
            simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re, zero_mul, neg_im, I_im, ofReal_im,
              mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
            exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (abs_nonneg v)
          · filter_upwards with v y _
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (v : ℂ))).cexp.const_mul (G_η (Complex.I * (v : ℂ)))
            exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply]; ring)
        exact (hgt_deriv x).unique hd2
      have hc : Continuous (fun x : ℝ => (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, (-Complex.I * (v : ℂ)) * G_η (Complex.I * (v : ℂ)) *
          Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))) :=
        continuous_const.mul (continuous_of_dominated
          (fun x => (((continuous_const.mul Complex.continuous_ofReal).mul hG0_cont).mul
            (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun v => by
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_exp]
            simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re, zero_mul, neg_im, I_im, ofReal_im,
              mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
            exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (abs_nonneg v))
          hint_v4
          (Filter.Eventually.of_forall fun v =>
            continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      exact hc.congr fun x => (hgt'_eq x).symm
    have hq'_cont : Continuous q' := (hgt'_cont.comp ((continuous_const.sub continuous_id).sub continuous_const)).neg
    have hq'_bdd : ∀ x : ℝ, ‖q' x‖ ≤ M_g' := fun x => by dsimp only [q']; rw [norm_neg]; exact hgt'_bdd _
    obtain ⟨hqt_bdd, hq_abel⟩ := abel_representation_of_C1 hM_g' hq_zero hq_deriv hq'_cont hq'_bdd
    let qtilde : ℝ → ℂ := fun t => ∫ s in Ioo δ₀ t, q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹
    -- For every `ε ∈ (0, 1]`, establish `0 ≥ (e^{ε a₀}/Ai'(a₀)²) ρ_η(h_* + a₀) ≥ (e^{-ε h_*} F_η(ε)).re - C_rem * √ε * e^{-δ₀²/ε}`!
    have hmain_ε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (Real.exp (ε * airyZero 0) / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0) ≥
          (Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ))).re -
            (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε) := by
      intro ε hε hε1
      -- Step 3a: Zero-sum identity `∑_k w_k ρ_η(h_* + a_k) = e^{-ε h_*} F_η(ε) + ∫_{z > δ₀} D(ε, z) q(z) dz`:
      obtain ⟨M_Ai, hM_Ai, hAi_bdd⟩ := exists_bound_abs_Ai
      have hAi_cont : Continuous Ai := Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)
      have hα1 : 1 ≤ α := le_of_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
      have hzero_sum :
          Summable (fun k : ℕ => ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ)) ∧
          ∑' k : ℕ, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ) =
          Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ)) +
            ∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z := by
        -- For each `k`, bound `∫_{y ≤ h̃₁} |Ai(α(h_* + a_k - y))| dy ≤ M_Ai * (-a_k + 1) + 3`:
        have hint_y_k : ∀ k : ℕ,
            IntegrableOn (fun y : ℝ => (Ai (α * (h_star + airyZero k - y)) : ℂ) * g y) (Iic h_tilde1) volume ∧
            ∫ y in Iic h_tilde1, ‖(Ai (α * (h_star + airyZero k - y)) : ℂ) * g y‖ ≤
              M_g * (M_Ai * (-airyZero k + 1) + 3) := by
          intro k
          let B : ℝ := h_star + airyZero k - 1
          have h1 : IntegrableOn (fun y : ℝ => M_Ai * M_g) (Icc B (max h_tilde1 B)) volume :=
            continuousOn_const.integrableOn_Icc
          have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) (Iio B) volume := by
            have := integrableOn_exp_mul_Iic (a := 1 / 3) (by norm_num) B
            refine (IntegrableOn.congr_fun ((this.const_mul (Real.exp (-(1 / 3 : ℝ) * (1 + B)))).mul_const M_g)
              (fun y _ => by rw [← Real.exp_add]; congr 2; ring) measurableSet_Iic).mono_set Iio_subset_Iic_self
          have hdom_int : IntegrableOn (fun y : ℝ =>
              if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) (Iic h_tilde1) volume := by
            have hsub : Iic h_tilde1 ⊆ Iio B ∪ Icc B (max h_tilde1 B) := fun y hy => by
              by_cases h : y < B
              · exact Or.inl h
              · exact Or.inr ⟨le_of_not_gt h, le_trans hy (le_max_left _ _)⟩
            refine (IntegrableOn.union
              (IntegrableOn.congr_fun h2 (fun y hy => by rw [if_neg (not_le.mpr (Set.mem_Iio.mp hy))]) measurableSet_Iio)
              (IntegrableOn.congr_fun h1 (fun y hy => by rw [if_pos hy.1]) measurableSet_Icc)).mono_set hsub
          have hint_k : IntegrableOn (fun y : ℝ => (Ai (α * (h_star + airyZero k - y)) : ℂ) * g y) (Iic h_tilde1) volume := by
            refine hdom_int.mono'
              (((Complex.continuous_ofReal.comp (hAi_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul hg_cont).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Iic] with y _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases hyB : B ≤ y
            · rw [if_pos hyB]; exact mul_le_mul (hAi_bdd _) (hgt_bdd _) (norm_nonneg _) hM_Ai.le
            · rw [if_neg hyB]; push_neg at hyB
              have hdiff : 1 + (B - y) ≤ h_star + airyZero k - y := by dsimp only [B]; linarith
              have harg1 : 1 ≤ α * (h_star + airyZero k - y) := by nlinarith
              have hsr1 : 1 ≤ Real.sqrt (α * (h_star + airyZero k - y)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg1
              have hAi_le : |Ai (α * (h_star + airyZero k - y))| ≤ Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) :=
                le_trans (abs_Ai_le_exp_of_one_le harg1) (Real.exp_le_exp.mpr (by nlinarith))
              exact mul_le_mul hAi_le (hgt_bdd _) (norm_nonneg _) (Real.exp_pos _).le
          refine ⟨hint_k, ?_⟩
          have hle_dom : ∫ y in Iic h_tilde1, ‖(Ai (α * (h_star + airyZero k - y)) : ℂ) * g y‖ ≤
              ∫ y in Iic h_tilde1, (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) := by
            refine setIntegral_mono_on hint_k.norm hdom_int measurableSet_Iic fun y _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases hyB : B ≤ y
            · rw [if_pos hyB]; exact mul_le_mul (hAi_bdd _) (hgt_bdd _) (norm_nonneg _) hM_Ai.le
            · rw [if_neg hyB]; push_neg at hyB
              have hdiff : 1 + (B - y) ≤ h_star + airyZero k - y := by dsimp only [B]; linarith
              have harg1 : 1 ≤ α * (h_star + airyZero k - y) := by nlinarith
              have hsr1 : 1 ≤ Real.sqrt (α * (h_star + airyZero k - y)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg1
              have hAi_le : |Ai (α * (h_star + airyZero k - y))| ≤ Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) :=
                le_trans (abs_Ai_le_exp_of_one_le harg1) (Real.exp_le_exp.mpr (by nlinarith))
              exact mul_le_mul hAi_le (hgt_bdd _) (norm_nonneg _) (Real.exp_pos _).le
          -- Bound the union integral: `≤ ∫_{Iio B} exp(...) * M_g + ∫_{Icc B (max h_tilde1 B)} M_Ai * M_g`:
          have hsub : Iic h_tilde1 ⊆ Iio B ∪ Icc B (max h_tilde1 B) := fun y hy => by
            by_cases h : y < B
            · exact Or.inl h
            · exact Or.inr ⟨le_of_not_gt h, le_trans hy (le_max_left _ _)⟩
          have hdom_union : IntegrableOn (fun y : ℝ =>
              if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g)
              (Iio B ∪ Icc B (max h_tilde1 B)) volume :=
            IntegrableOn.union
              (IntegrableOn.congr_fun h2 (fun y hy => by rw [if_neg (not_le.mpr (Set.mem_Iio.mp hy))]) measurableSet_Iio)
              (IntegrableOn.congr_fun h1 (fun y hy => by rw [if_pos hy.1]) measurableSet_Icc)
          have hle_u : ∫ y in Iic h_tilde1, (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) ≤
              ∫ y in (Iio B ∪ Icc B (max h_tilde1 B)), (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) :=
            setIntegral_mono_set hdom_union
              (Filter.Eventually.of_forall fun y => by
                change 0 ≤ if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g
                split_ifs <;> positivity)
              (Filter.Eventually.of_forall fun y hy => hsub hy)
          have hdisj : Disjoint (Iio B) (Icc B (max h_tilde1 B)) :=
            Set.disjoint_left.mpr fun y hy1 hy2 => not_le.mpr hy1 hy2.1
          rw [setIntegral_union hdisj measurableSet_Icc
            (hdom_union.mono_set Set.subset_union_left) (hdom_union.mono_set Set.subset_union_right)] at hle_u
          have hv1 : ∫ y in Iio B, (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) ≤ 3 * M_g := by
            have heq : ∫ y in Iio B, (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) =
                ∫ y in Iic B, Real.exp (-(1 / 3 : ℝ) * (1 + B)) * Real.exp ((1 / 3 : ℝ) * y) * M_g := by
              have h1' : ∫ y in Iio B, (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) =
                  ∫ y in Iio B, Real.exp (-(1 / 3 : ℝ) * (1 + B)) * Real.exp ((1 / 3 : ℝ) * y) * M_g :=
                setIntegral_congr_fun measurableSet_Iio fun y hy => by
                  rw [if_neg (not_le.mpr (Set.mem_Iio.mp hy)), ← Real.exp_add]; congr 2; ring
              rw [h1', ← integral_Iic_eq_integral_Iio]
            rw [heq, integral_mul_const, integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 3) B]
            have hce : Real.exp (-(1 / 3 : ℝ) * (1 + B)) * Real.exp ((1 / 3 : ℝ) * B) = Real.exp (-(1 / 3 : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hval : Real.exp (-(1 / 3 : ℝ) * (1 + B)) * (Real.exp ((1 / 3 : ℝ) * B) / (1 / 3 : ℝ)) * M_g =
                3 * Real.exp (-(1 / 3 : ℝ)) * M_g := by
              calc _ = 3 * (Real.exp (-(1 / 3 : ℝ) * (1 + B)) * Real.exp ((1 / 3 : ℝ) * B)) * M_g := by ring
                _ = 3 * Real.exp (-(1 / 3 : ℝ)) * M_g := by rw [hce]
            rw [hval]
            have : Real.exp (-(1 / 3 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            nlinarith
          have hv2 : ∫ y in Icc B (max h_tilde1 B), (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) ≤
              M_g * (M_Ai * (-airyZero k + 1)) := by
            have heq : ∫ y in Icc B (max h_tilde1 B), (if B ≤ y then M_Ai * M_g else Real.exp (-(1 / 3 : ℝ) * (1 + (B - y))) * M_g) =
                (max h_tilde1 B - B) * (M_Ai * M_g) := by
              rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => by rw [if_pos hy.1]),
                setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (le_max_right _ _))]
            rw [heq]
            have hlen : max h_tilde1 B - B ≤ -airyZero k + 1 := by
              have h1' : h_tilde1 - B ≤ -airyZero k + 1 := by dsimp only [B]; linarith
              have h2' : (0 : ℝ) ≤ -airyZero k + 1 := by linarith [airyZero_neg k]
              rw [sub_le_iff_le_add]
              exact max_le (by linarith) (by linarith)
            nlinarith [mul_nonneg hM_Ai.le hM_g]
          linarith
        -- Summability of `∫_{y ≤ h̃₁} ‖w_k * α * Ai(α(h_* + a_k - y)) * g(y)‖ dy`:
        have hsum_norm : Summable (fun k : ℕ =>
            ∫ y in Iic h_tilde1, ‖((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) *
              ((α : ℂ) * ((Ai (α * (h_star + airyZero k - y)) : ℂ) * g y))‖) := by
          have hsum_half := summable_airy_weights (ε := ε / 2) (by positivity)
          have hbound_k : ∀ k : ℕ, Real.exp ((ε / 2) * airyZero k) * (α * (M_g * (M_Ai * (-airyZero k + 1) + 3))) ≤
              α * (M_g * (M_Ai * (2 / ε + 1) + 3)) := fun k => by
            have ha : 0 < -airyZero k := neg_pos.mpr (airyZero_neg k)
            have h2 : Real.exp ((ε / 2) * airyZero k) * (-airyZero k) ≤ 2 / ε := by
              have hex := Real.add_one_le_exp ((ε / 2) * (-airyZero k))
              have hneg : Real.exp ((ε / 2) * airyZero k) = (Real.exp ((ε / 2) * (-airyZero k)))⁻¹ := by
                rw [← Real.exp_neg]; congr 1; ring
              rw [hneg, inv_mul_le_iff₀ (Real.exp_pos _)]
              have : (ε / 2) * (-airyZero k) ≤ Real.exp ((ε / 2) * (-airyZero k)) := by linarith
              have h2' := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / ε)
              have hcancel : (2 / ε) * ((ε / 2) * (-airyZero k)) = -airyZero k := by field_simp [hε.ne']
              linarith
            have h3 : Real.exp ((ε / 2) * airyZero k) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have h4 : Real.exp ((ε / 2) * airyZero k) * (M_Ai * (-airyZero k + 1) + 3) ≤ M_Ai * (2 / ε + 1) + 3 := by
              have h4' : Real.exp ((ε / 2) * airyZero k) * (-airyZero k + 1) ≤ 2 / ε + 1 := by
                have : Real.exp ((ε / 2) * airyZero k) * (-airyZero k + 1) =
                    Real.exp ((ε / 2) * airyZero k) * (-airyZero k) + Real.exp ((ε / 2) * airyZero k) := by ring
                linarith
              calc Real.exp ((ε / 2) * airyZero k) * (M_Ai * (-airyZero k + 1) + 3)
                  = M_Ai * (Real.exp ((ε / 2) * airyZero k) * (-airyZero k + 1)) + 3 * Real.exp ((ε / 2) * airyZero k) := by ring
                _ ≤ M_Ai * (2 / ε + 1) + 3 * 1 := by nlinarith
                _ = M_Ai * (2 / ε + 1) + 3 := by ring
            calc Real.exp ((ε / 2) * airyZero k) * (α * (M_g * (M_Ai * (-airyZero k + 1) + 3)))
                = α * (M_g * (Real.exp ((ε / 2) * airyZero k) * (M_Ai * (-airyZero k + 1) + 3))) := by ring
              _ ≤ α * (M_g * (M_Ai * (2 / ε + 1) + 3)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hM_g) hα_pos.le
          refine (hsum_half.mul_right (α * (M_g * (M_Ai * (2 / ε + 1) + 3)))).of_nonneg_of_le
            (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
          have hrew : ∫ y in Iic h_tilde1, ‖((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) *
                ((α : ℂ) * ((Ai (α * (h_star + airyZero k - y)) : ℂ) * g y))‖ =
              (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * α *
                ∫ y in Iic h_tilde1, ‖(Ai (α * (h_star + airyZero k - y)) : ℂ) * g y‖ := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_ne_zero (Ai'_airyZero_ne_zero k))),
              abs_of_pos hα_pos, mul_assoc]
          rw [hrew]
          have hsplit : Real.exp (ε * airyZero k) = Real.exp ((ε / 2) * airyZero k) * Real.exp ((ε / 2) * airyZero k) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * α *
                  ∫ y in Iic h_tilde1, ‖(Ai (α * (h_star + airyZero k - y)) : ℂ) * g y‖
              ≤ (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * α * (M_g * (M_Ai * (-airyZero k + 1) + 3)) :=
                mul_le_mul_of_nonneg_left (hint_y_k k).2 (by positivity)
            _ = (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) *
                  (Real.exp ((ε / 2) * airyZero k) * (α * (M_g * (M_Ai * (-airyZero k + 1) + 3)))) := by rw [hsplit]; ring
            _ ≤ (Real.exp ((ε / 2) * airyZero k) / Ai' (airyZero k) ^ 2) * (α * (M_g * (M_Ai * (2 / ε + 1) + 3))) :=
                mul_le_mul_of_nonneg_left (hbound_k k) (by positivity)
        have hterm_eq : ∀ k : ℕ, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ) =
            ∫ y in Iic h_tilde1, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) *
              ((α : ℂ) * ((Ai (α * (h_star + airyZero k - y)) : ℂ) * g y)) := fun k => by
          rw [hairy_rep (h_star + airyZero k), ← integral_const_mul, ← integral_const_mul]
        have hsumm_lhs : Summable (fun k : ℕ => ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ)) :=
          Summable.of_norm_bounded hsum_norm fun k => by rw [hterm_eq k]; exact norm_integral_le_integral_norm _
        refine ⟨hsumm_lhs, ?_⟩
        have hswap := integral_tsum_of_summable_integral_norm
          (fun k => ((hint_y_k k).1.const_mul (α : ℂ)).const_mul ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ)) hsum_norm
        simp_rw [hterm_eq]
        rw [hswap]
        -- Inside the integral, `∑'_k w_k α Ai(α(h_* + a_k - y)) g(y) = (S_airy ε (h_* - y) : ℂ) * g y`:
        have htsum_y : ∀ y ∈ Iic h_tilde1,
            ∑' k : ℕ, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) *
              ((α : ℂ) * ((Ai (α * (h_star + airyZero k - y)) : ℂ) * g y)) =
            (S_airy ε (h_star - y) : ℂ) * g y := fun y _ => by
          have h1 : ∀ k : ℕ, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) *
                ((α : ℂ) * ((Ai (α * (h_star + airyZero k - y)) : ℂ) * g y)) =
              (((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * Ai (α * (airyZero k + (h_star - y))) : ℝ) : ℂ) *
                ((α : ℂ) * g y) := fun k => by
            push_cast; have : h_star + airyZero k - y = airyZero k + (h_star - y) := by ring
            rw [this]; ring
          simp_rw [h1]
          rw [tsum_mul_right, ← Complex.ofReal_tsum]
          dsimp only [S_airy]; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Iic htsum_y]
        -- Split `S_airy ε (h_* - y) = exp(-ε(h_* - y) + ε³/12) + D_airy ε (h_* - y)`:
        have hint_e : IntegrableOn (fun y : ℝ => (Real.exp (-ε * (h_star - y) + ε ^ 3 / 12) : ℂ) * g y) (Iic h_tilde1) volume := by
          have h1 := integrableOn_exp_mul_Iic hε h_tilde1
          refine (h1.const_mul (Real.exp (-ε * h_star + ε ^ 3 / 12) * M_g)).mono'
            (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).mul hg_cont).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with y _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have he : Real.exp (-ε * (h_star - y) + ε ^ 3 / 12) = Real.exp (-ε * h_star + ε ^ 3 / 12) * Real.exp (ε * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          calc Real.exp (-ε * h_star + ε ^ 3 / 12) * Real.exp (ε * y) * ‖g y‖
              ≤ Real.exp (-ε * h_star + ε ^ 3 / 12) * Real.exp (ε * y) * M_g :=
                mul_le_mul_of_nonneg_left (hgt_bdd _) (by positivity)
            _ = Real.exp (-ε * h_star + ε ^ 3 / 12) * M_g * Real.exp (ε * y) := by ring
        have hint_D_y : IntegrableOn (fun y : ℝ => (D_airy ε (h_star - y) : ℂ) * g y) (Iic h_tilde1) volume := by
          obtain ⟨C_ε, hC_ε, hD_le⟩ := abs_D_airy_le hε
          have h1 := integrableOn_exp_mul_Iic (by positivity : 0 < ε / 4) h_tilde1
          have hD_meas : Measurable (D_airy ε) := by
            unfold D_airy S_airy
            refine (measurable_const.mul ?_).sub (Real.continuous_exp.measurable.comp (by fun_prop))
            exact Measurable.tsum fun k => measurable_const.mul (hAi_cont.measurable.comp (by fun_prop))
          refine (h1.const_mul (C_ε * Real.exp (-(ε / 4) * h_star) * M_g)).mono'
            (((Complex.continuous_ofReal.measurable.comp (hD_meas.comp (measurable_const.sub measurable_id))).mul hg_cont.measurable).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hpos : 0 ≤ h_star - y := by linarith [Set.mem_Iic.mp hy]
          have he : Real.exp (-ε * (h_star - y) / 4) = Real.exp (-(ε / 4) * h_star) * Real.exp ((ε / 4) * y) := by
            rw [← Real.exp_add]; congr 1; ring
          calc |D_airy ε (h_star - y)| * ‖g y‖
              ≤ (C_ε * Real.exp (-ε * (h_star - y) / 4)) * M_g :=
                mul_le_mul (hD_le _ hpos) (hgt_bdd _) (norm_nonneg _) (by positivity)
            _ = C_ε * Real.exp (-(ε / 4) * h_star) * M_g * Real.exp ((ε / 4) * y) := by rw [he]; ring
        have hsplit_int : ∫ y in Iic h_tilde1, (S_airy ε (h_star - y) : ℂ) * g y =
            (∫ y in Iic h_tilde1, (Real.exp (-ε * (h_star - y) + ε ^ 3 / 12) : ℂ) * g y) +
            (∫ y in Iic h_tilde1, (D_airy ε (h_star - y) : ℂ) * g y) := by
          rw [← integral_add hint_e hint_D_y]
          refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
          dsimp only [D_airy]; push_cast; ring
        rw [hsplit_int]
        have hpart1 : ∫ y in Iic h_tilde1, (Real.exp (-ε * (h_star - y) + ε ^ 3 / 12) : ℂ) * g y =
            Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ)) := by
          rw [hFη_g (ε : ℂ) (by simpa using hε), ← mul_assoc, ← Complex.exp_add, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
          rw [Complex.ofReal_exp, ← mul_assoc (Complex.exp (-(ε : ℂ) * (h_star : ℂ) + (ε : ℂ) ^ 3 / 12)), ← Complex.exp_add]
          have heq : ((-ε * (h_star - y) + ε ^ 3 / 12 : ℝ) : ℂ) = -(ε : ℂ) * (h_star : ℂ) + (ε : ℂ) ^ 3 / 12 + (ε : ℂ) * (y : ℂ) := by
            push_cast; ring
          rw [heq]
        have hpart2 : ∫ y in Iic h_tilde1, (D_airy ε (h_star - y) : ℂ) * g y =
            ∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z := by
          rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
            ← integral_indicator measurableSet_Ioi,
            ← integral_sub_left_eq_self (fun z => (Ioi δ₀).indicator (fun z => (D_airy ε z : ℂ) * q z) z) volume h_star]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : y < h_tilde1
          · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hy),
              Set.indicator_of_mem (Set.mem_Ioi.mpr (by dsimp only [δ₀]; linarith))]
            dsimp only [q]; rw [sub_sub_cancel]
          · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Iio.mp h)),
              Set.indicator_of_notMem (fun h => hy (by dsimp only [δ₀] at h; linarith [Set.mem_Ioi.mp h]))]
        rw [hpart1, hpart2]
      -- Step 3b: Abel duality `∫_{z > δ₀} D(ε, z) q(z) dz = -2 ∫_{t > δ₀} qtilde(t) R(ε, t) dt` and `airy_heat_kernel_bound`!
      have hrem_norm : ‖∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z‖ ≤
          (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε) := by
        obtain ⟨C_ε, hC_ε, hD_le⟩ := abs_D_airy_le hε
        have hD_meas : Measurable (D_airy ε) := by
          unfold D_airy S_airy
          refine (measurable_const.mul ?_).sub (Real.continuous_exp.measurable.comp (by fun_prop))
          exact Measurable.tsum fun k => measurable_const.mul (hAi_cont.measurable.comp (by fun_prop))
        -- Measurability of `qtilde`:
        have hqt_meas : Measurable qtilde := by
          have h1 : ∀ t : ℝ, qtilde t = ∫ s : ℝ, (Ioo δ₀ t).indicator (fun s => q' s * ((Real.sqrt (t - s) : ℝ) : ℂ)⁻¹) s :=
            fun t => (integral_indicator measurableSet_Ioo).symm
          simp_rw [funext h1]
          refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_))
          have hset : MeasurableSet {p : ℝ × ℝ | δ₀ < p.2 ∧ p.2 < p.1} :=
            (isOpen_lt continuous_const continuous_snd).measurableSet.inter (isOpen_lt continuous_snd continuous_fst).measurableSet
          have hite : Measurable (fun p : ℝ × ℝ =>
              if δ₀ < p.2 ∧ p.2 < p.1 then q' p.2 * ((Real.sqrt (p.1 - p.2) : ℝ) : ℂ)⁻¹ else 0) :=
            Measurable.ite hset
              ((hq'_cont.measurable.comp measurable_snd).mul
                ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
                  (measurable_fst.sub measurable_snd))).inv))
              measurable_const
          have hfun : (Function.uncurry fun x => (Ioo δ₀ x).indicator fun s => q' s * ((Real.sqrt (x - s) : ℝ) : ℂ)⁻¹) =
              (fun p : ℝ × ℝ => if δ₀ < p.2 ∧ p.2 < p.1 then q' p.2 * ((Real.sqrt (p.1 - p.2) : ℝ) : ℂ)⁻¹ else 0) := by
            ext ⟨t, s⟩
            dsimp only [Function.uncurry]
            by_cases h : δ₀ < s ∧ s < t
            · rw [if_pos h, Set.indicator_of_mem h]
            · rw [if_neg h, Set.indicator_of_notMem h]
          rw [hfun]; exact hite
        let J : ℝ × ℝ → ℂ := fun p =>
          if p.2 < p.1 then (D_airy ε p.1 : ℂ) * qtilde p.2 * ((Real.sqrt (p.1 - p.2) : ℝ) : ℂ)⁻¹ else 0
        -- Joint integrability of `J` on `Ioi δ₀ × Ioi δ₀` via Tonelli:
        have hJ_int : Integrable J ((volume.restrict (Ioi δ₀)).prod (volume.restrict (Ioi δ₀))) := by
          have hJ_meas : AEStronglyMeasurable J ((volume.restrict (Ioi δ₀)).prod (volume.restrict (Ioi δ₀))) := by
            have hopen : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst |>.measurableSet
            refine (Measurable.ite hopen ?_ measurable_const).aestronglyMeasurable
            exact ((Complex.continuous_ofReal.measurable.comp (hD_meas.comp measurable_fst)).mul
              (hqt_meas.comp measurable_snd)).mul
              ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
                (measurable_fst.sub measurable_snd))).inv)
          refine ⟨hJ_meas, ?_⟩
          rw [HasFiniteIntegral, lintegral_prod_symm _ hJ_meas.enorm]
          -- For each `t > δ₀`, `∫_{z > t} |D_airy ε z| / √(z - t) dz ≤ C_ε e^{-ε t / 4} √(4π / ε)`:
          have hinner_t : ∀ t ∈ Ioi δ₀, ∫⁻ z in Ioi δ₀, ‖J (z, t)‖ₑ ≤
              ENNReal.ofReal ((2 * M_g' * C_ε * Real.sqrt (4 * Real.pi / ε)) * (Real.sqrt t * Real.exp (-(ε / 4) * t))) := by
            intro t ht
            have ht0 : 0 < t := lt_trans hδ₀ ht
            -- `∫_{s > 0} e^{-(ε/4) s} / √s ds = √(4π / ε)`:
            have hgamma4 : ∫ s in Ioi (0 : ℝ), Real.exp (-(ε / 4) * s) / Real.sqrt s = Real.sqrt (4 * Real.pi / ε) := by
              have hcov : ∫ s in Ioi (0 : ℝ), Real.exp (-(ε / 4) * s) / Real.sqrt s =
                  ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-(ε / 4) * u ^ 2) := by
                have himg : (fun u : ℝ => u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
                  ext s; simp only [Set.mem_image, Set.mem_Ioi]
                  exact ⟨fun ⟨u, hu, h⟩ => h ▸ sq_pos_of_pos hu, fun hs => ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩⟩
                conv_lhs => rw [← himg]
                rw [integral_image_eq_integral_abs_deriv_smul (f' := fun u : ℝ => 2 * u) measurableSet_Ioi
                  (fun u _ => ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt)
                  (fun u hu v hv huv => by
                    have h1 := congrArg Real.sqrt huv
                    rwa [Real.sqrt_sq (Set.mem_Ioi.mp hu).le, Real.sqrt_sq (Set.mem_Ioi.mp hv).le] at h1)]
                refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
                have hu' : 0 < u := Set.mem_Ioi.mp hu
                rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * u), Real.sqrt_sq hu'.le]
                field_simp [hu'.ne']
              rw [hcov, integral_const_mul]
              have heven : ∫ u in Ioi (0 : ℝ), Real.exp (-(ε / 4) * u ^ 2) =
                  (1 / 2) * ∫ u : ℝ, Real.exp (-(ε / 4) * u ^ 2) := by
                have hfull := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (integrable_exp_neg_mul_sq (by positivity : 0 < ε / 4))
                have hcompl : ∫ u in (Ioi (0 : ℝ))ᶜ, Real.exp (-(ε / 4) * u ^ 2) =
                    ∫ u in Ioi (0 : ℝ), Real.exp (-(ε / 4) * u ^ 2) := by
                  rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
                    ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
                  dsimp only
                  by_cases hu : 0 < u
                  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr (neg_lt_zero.mpr hu)),
                      Set.indicator_of_mem (Set.mem_Ioi.mpr hu), neg_sq]
                  · rw [Set.indicator_of_notMem (fun h => hu (neg_lt_zero.mp (Set.mem_Iio.mp h))),
                      Set.indicator_of_notMem (fun h => hu (Set.mem_Ioi.mp h))]
                linarith
              rw [heven, integral_gaussian (ε / 4)]
              have : Real.pi / (ε / 4) = 4 * Real.pi / ε := by ring
              rw [this]; ring
            have hsr_int1 : IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Ioc 0 1) volume :=
              intervalIntegral.integrableOn_deriv_of_nonneg (continuous_const.mul Real.continuous_sqrt).continuousOn
                (fun s hs => (((hasDerivAt_id s).sqrt hs.1.ne').const_mul 2).congr_deriv
                  (by dsimp only [id]; field_simp [(Real.sqrt_pos.mpr hs.1).ne']))
                (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
            have hdom_s : IntegrableOn (fun s : ℝ => Real.exp (-(ε / 4) * s) / Real.sqrt s) (Ioi 0) volume := by
              have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
              rw [hunion, integrableOn_union]
              constructor
              · refine hsr_int1.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
                  Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hs.1), div_eq_mul_inv]
                have : Real.exp (-(ε / 4) * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
                nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg s)]
              · refine (integrableOn_exp_mul_Ioi (a := -(ε / 4)) (by linarith) 1).mono'
                  (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
                    Real.continuous_sqrt.measurable).aestronglyMeasurable) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                have hs1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Set.mem_Ioi.mp hs).le
                rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hs]))]
                exact div_le_self (Real.exp_pos _).le hs1
            have hle_lint : ∫⁻ z in Ioi δ₀, ‖J (z, t)‖ₑ ≤
                ∫⁻ z in Ioi t, ENNReal.ofReal (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) *
                  (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t))) := by
              rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_mono fun z => ?_
              by_cases hzt : t < z
              · have hzδ : δ₀ < z := lt_trans ht hzt
                rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hzδ), Set.indicator_of_mem (Set.mem_Ioi.mpr hzt)]
                dsimp only [J]; rw [if_pos hzt, ← ofReal_norm_eq_enorm, norm_mul, norm_mul, norm_inv,
                  Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr hzt))]
                refine ENNReal.ofReal_le_ofReal ?_
                have hqt_le : ‖qtilde t‖ ≤ 2 * M_g' * Real.sqrt t :=
                  le_trans (hqt_bdd t (Set.mem_Ioi.mp ht).le) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
                have he : Real.exp (-ε * z / 4) = Real.exp (-(ε / 4) * t) * Real.exp (-(ε / 4) * (z - t)) := by
                  rw [← Real.exp_add]; congr 1; ring
                have h1 := mul_le_mul (hD_le z (by linarith)) hqt_le (norm_nonneg _) (by positivity)
                have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.sqrt_nonneg (z - t)))
                rw [he] at h2
                calc |D_airy ε z| * ‖qtilde t‖ * (Real.sqrt (z - t))⁻¹
                    ≤ C_ε * (Real.exp (-(ε / 4) * t) * Real.exp (-(ε / 4) * (z - t))) * (2 * M_g' * Real.sqrt t) * (Real.sqrt (z - t))⁻¹ := h2
                  _ = C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) * (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t)) := by ring
              · by_cases hzδ : δ₀ < z
                · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hzδ)]
                  dsimp only [J]; rw [if_neg hzt, eNorm_zero]; exact bot_le
                · rw [Set.indicator_of_notMem (fun h => hzδ (Set.mem_Ioi.mp h))]; exact bot_le
            refine le_trans hle_lint ?_
            have hshift_z : ∫⁻ z in Ioi t, ENNReal.ofReal (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) *
                  (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t))) =
                ENNReal.ofReal (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) *
                  ∫ s in Ioi (0 : ℝ), Real.exp (-(ε / 4) * s) / Real.sqrt s) := by
              rw [← lintegral_indicator measurableSet_Ioi,
                ← lintegral_add_right_eq_self (fun z => (Ioi t).indicator (fun z => ENNReal.ofReal
                  (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) * (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t)))) z) t]
              have hrew : (fun s : ℝ => (Ioi t).indicator (fun z => ENNReal.ofReal
                  (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) * (Real.exp (-(ε / 4) * (z - t)) / Real.sqrt (z - t)))) (s + t)) =
                  (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal
                    (C_ε * Real.exp (-(ε / 4) * t) * (2 * M_g' * Real.sqrt t) * (Real.exp (-(ε / 4) * s) / Real.sqrt s))) := by
                ext s
                by_cases hs : 0 < s
                · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : t < s + t)),
                    Set.indicator_of_mem (Set.mem_Ioi.mpr hs), add_sub_cancel_right]
                · rw [Set.indicator_of_notMem (fun h => hs (by linarith [Set.mem_Ioi.mp h])),
                    Set.indicator_of_notMem (fun h => hs (Set.mem_Ioi.mp h))]
              rw [hrew, lintegral_indicator measurableSet_Ioi,
                ← ofReal_integral_eq_lintegral_ofReal (hdom_s.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity),
                integral_const_mul]
            rw [hshift_z, hgamma4]
            exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
          have hint_outer : IntegrableOn (fun t : ℝ => Real.sqrt t * Real.exp (-(ε / 4) * t)) (Ioi δ₀) volume := by
            -- `√t ≤ 1 + t ≤ 1 + (8/ε) e^{(ε/8) t}`, so `√t e^{-(ε/4) t} ≤ (1 + 8/ε) e^{-(ε/8) t}`!
            have hbase := integrableOn_exp_mul_Ioi (a := -(ε / 8)) (by linarith) δ₀
            refine (hbase.const_mul (1 + 8 / ε)).mono'
              ((Real.continuous_sqrt.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := lt_trans hδ₀ ht
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hsr_le : Real.sqrt t ≤ 1 + t := by
              by_cases ht1 : t ≤ 1
              · have : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
                linarith
              · push_neg at ht1
                have : Real.sqrt t ≤ t := by
                  calc Real.sqrt t ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                    _ = t := Real.sqrt_sq ht0.le
                linarith
            have ht_exp : t ≤ (8 / ε) * Real.exp ((ε / 8) * t) := by
              have hex := Real.add_one_le_exp ((ε / 8) * t)
              have h1 : (ε / 8) * t ≤ Real.exp ((ε / 8) * t) := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / ε)
              have hc : (8 / ε) * ((ε / 8) * t) = t := by field_simp [hε.ne']
              linarith
            have h1_exp : (1 : ℝ) ≤ Real.exp ((ε / 8) * t) := Real.one_le_exp (by positivity)
            have he_split : Real.exp ((ε / 8) * t) * Real.exp (-(ε / 4) * t) = Real.exp (-(ε / 8) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.sqrt t * Real.exp (-(ε / 4) * t)
                ≤ (1 + (8 / ε) * Real.exp ((ε / 8) * t)) * Real.exp (-(ε / 4) * t) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ ≤ ((1 + 8 / ε) * Real.exp ((ε / 8) * t)) * Real.exp (-(ε / 4) * t) :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
              _ = (1 + 8 / ε) * Real.exp (-(ε / 8) * t) := by rw [mul_assoc, he_split]
          have hle_all : ∫⁻ t in Ioi δ₀, ∫⁻ z in Ioi δ₀, ‖J (z, t)‖ₑ ≤
              ∫⁻ t in Ioi δ₀, ENNReal.ofReal (2 * M_g' * C_ε * Real.sqrt (4 * Real.pi / ε) * (Real.sqrt t * Real.exp (-(ε / 4) * t))) :=
            setLIntegral_mono_ae
              (((Real.continuous_sqrt.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable.const_mul _).ennreal_ofReal.aemeasurable)
              (Filter.Eventually.of_forall hinner_t)
          refine lt_of_le_of_lt hle_all ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_outer.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity)]
          exact ENNReal.ofReal_lt_top
        -- Swap `∫_{z > δ₀}` and `∫_{t > δ₀}` via `integral_integral_swap` and evaluate inner integral via `abel_D_airy`!
        have habel_eq : ∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z =
            (-2 : ℂ) * ∫ t in Ioi δ₀, qtilde t * (airyHeatRem ε t : ℂ) := by
          have hlhs : ∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z =
              (Real.pi : ℂ)⁻¹ * ∫ z in Ioi δ₀, ∫ t in Ioi δ₀, J (z, t) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
            rw [hq_abel z hz, ← mul_assoc, mul_comm (D_airy ε z : ℂ) (Real.pi : ℂ)⁻¹, mul_assoc, ← integral_const_mul]
            apply congrArg ((Real.pi : ℂ)⁻¹ * ·)
            have heq_t : Set.EqOn (fun t : ℝ => J (z, t))
                ((Ioo δ₀ z).indicator fun t => (D_airy ε z : ℂ) * (qtilde t * ((Real.sqrt (z - t) : ℝ) : ℂ)⁻¹)) (Ioi δ₀) := by
              intro t ht
              dsimp only [J]
              by_cases htz : t < z
              · rw [if_pos htz, Set.indicator_of_mem (show t ∈ Ioo δ₀ z from ⟨Set.mem_Ioi.mp ht, htz⟩), mul_assoc]
              · rw [if_neg htz, Set.indicator_of_notMem (fun h => htz (Set.mem_Ioo.mp h).2)]
            rw [setIntegral_congr_fun measurableSet_Ioi heq_t, setIntegral_indicator measurableSet_Ioo,
              Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
          rw [hlhs, integral_integral_swap (f := fun z t => J (z, t)) hJ_int, ← integral_const_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have heq_z : Set.EqOn (fun z : ℝ => J (z, t))
              ((Ioi t).indicator fun z => qtilde t * (((D_airy ε z / Real.sqrt (z - t) : ℝ) : ℂ))) (Ioi δ₀) := by
            intro z _
            dsimp only [J]
            by_cases htz : t < z
            · rw [if_pos htz, Set.indicator_of_mem (Set.mem_Ioi.mpr htz)]
              push_cast; rw [div_eq_mul_inv]; ring
            · rw [if_neg htz, Set.indicator_of_notMem (fun h => htz (Set.mem_Ioi.mp h))]
          rw [setIntegral_congr_fun measurableSet_Ioi heq_z, setIntegral_indicator measurableSet_Ioi,
            Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp ht).le), integral_const_mul,
            show (∫ a in Ioi t, ((D_airy ε a / Real.sqrt (a - t) : ℝ) : ℂ)) =
              ((∫ a in Ioi t, D_airy ε a / Real.sqrt (a - t) : ℝ) : ℂ) from integral_ofReal]
          have habel_t := abel_D_airy hε (lt_trans hδ₀ ht)
          calc (Real.pi : ℂ)⁻¹ * (qtilde t * ((∫ z in Ioi t, D_airy ε z / Real.sqrt (z - t) : ℝ) : ℂ))
              = 2 * (qtilde t * (((2 * Real.pi)⁻¹ * ∫ z in Ioi t, D_airy ε z / Real.sqrt (z - t) : ℝ) : ℂ)) := by
                push_cast; ring
            _ = 2 * (qtilde t * -(airyHeatRem ε t : ℂ)) := by rw [habel_t, Complex.ofReal_neg]
            _ = -2 * (qtilde t * (airyHeatRem ε t : ℂ)) := by ring
        rw [habel_eq, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
        -- Bound `2 * ‖∫_{t > δ₀} qtilde t * R(ε, t) dt‖` using `airy_heat_kernel_bound`!
        have hint_gauss_deriv : IntegrableOn (fun t : ℝ => (2 * t / ε) * Real.exp (-(t ^ 2) / ε)) (Ioi δ₀) volume ∧
            ∫ t in Ioi δ₀, (2 * t / ε) * Real.exp (-(t ^ 2) / ε) = Real.exp (-(δ₀ ^ 2) / ε) := by
          let G : ℝ → ℝ := fun t => -Real.exp (-(t ^ 2) / ε)
          have hG_deriv : ∀ t : ℝ, HasDerivAt G ((2 * t / ε) * Real.exp (-(t ^ 2) / ε)) t := fun t => by
            have h1 := (((hasDerivAt_pow 2 t).neg).div_const ε).exp.neg
            refine h1.congr_deriv ?_
            have hneg : (-fun x : ℝ => x ^ 2) t / ε = -(t ^ 2) / ε := by dsimp only [Pi.neg_apply]
            rw [hneg]; field_simp [hε.ne']; ring
          have hG_lim : Tendsto G atTop (nhds 0) := by
            have h1 : Tendsto (fun t : ℝ => -(t ^ 2) / ε) atTop atBot := by
              have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
              have hdiv : Tendsto (fun t : ℝ => t ^ 2 / ε) atTop atTop := hsq.atTop_div_const hε
              exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun t => (neg_div ε (t ^ 2)).symm
            simpa [G] using (Real.tendsto_exp_atBot.comp h1).neg
          have hint_g : IntegrableOn (fun t : ℝ => (2 * t / ε) * Real.exp (-(t ^ 2) / ε)) (Ioi δ₀) volume :=
            integrableOn_Ioi_deriv_of_nonneg (hG_deriv δ₀).continuousAt.continuousWithinAt
              (fun t _ => hG_deriv t) (fun t ht => by have : 0 < t := lt_trans hδ₀ ht; positivity) hG_lim
          refine ⟨hint_g, ?_⟩
          have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hG_deriv δ₀).continuousAt.continuousWithinAt
            (fun t _ => hG_deriv t) hint_g hG_lim
          simpa [G] using hftc
        let C_k : ℝ := M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀) * Real.sqrt ε
        have hdom_t : ∀ t ∈ Ioi δ₀, ‖qtilde t * (airyHeatRem ε t : ℂ)‖ ≤
            C_k * ((2 * t / ε) * Real.exp (-(t ^ 2) / ε)) := by
          intro t ht
          have ht0 : 0 < t := lt_trans hδ₀ ht
          have hhb := airy_heat_kernel_bound hε ht0
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hhb.1]
          have hqt_le : ‖qtilde t‖ ≤ 2 * M_g' * Real.sqrt t :=
            le_trans (hqt_bdd t (Set.mem_Ioi.mp ht).le) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
          have hsr_le : Real.sqrt t ≤ t / Real.sqrt δ₀ := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hδ₀)]
            calc Real.sqrt t * Real.sqrt δ₀ ≤ Real.sqrt t * Real.sqrt t :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Set.mem_Ioi.mp ht).le) (Real.sqrt_nonneg _)
              _ = t := Real.mul_self_sqrt ht0.le
          have hexp_12 : Real.exp (-(t ^ 2) / ε + ε ^ 3 / 12) ≤ Real.exp (1 / 12) * Real.exp (-(t ^ 2) / ε) := by
            rw [Real.exp_add, mul_comm]; refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            have : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
            linarith
          have hR_le : airyHeatRem ε t ≤ (2 * Real.sqrt (Real.pi * ε))⁻¹ * (Real.exp (1 / 12) * Real.exp (-(t ^ 2) / ε)) :=
            le_trans hhb.2 (mul_le_mul_of_nonneg_left hexp_12 (by positivity))
          calc ‖qtilde t‖ * airyHeatRem ε t
              ≤ (2 * M_g' * (t / Real.sqrt δ₀)) * ((2 * Real.sqrt (Real.pi * ε))⁻¹ * (Real.exp (1 / 12) * Real.exp (-(t ^ 2) / ε))) :=
                mul_le_mul (le_trans hqt_le (mul_le_mul_of_nonneg_left hsr_le (by positivity))) hR_le hhb.1 (by positivity)
            _ ≤ C_k * ((2 * t / ε) * Real.exp (-(t ^ 2) / ε)) := by
                dsimp only [C_k]
                rw [Real.sqrt_mul Real.pi_pos.le]
                have hsrε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
                have h2eq : (2 * M_g' * (t / Real.sqrt δ₀)) *
                    ((2 * (Real.sqrt Real.pi * Real.sqrt ε))⁻¹ * (Real.exp (1 / 12) * Real.exp (-(t ^ 2) / ε))) =
                    (1 / 2) * (M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀) * Real.sqrt ε *
                      ((2 * t / ε) * Real.exp (-(t ^ 2) / ε))) := by
                  field_simp [hε.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hδ₀).ne', (Real.sqrt_pos.mpr hε).ne']
                  nlinarith [hsrε]
                rw [h2eq]
                have hnn : 0 ≤ M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀) * Real.sqrt ε *
                    ((2 * t / ε) * Real.exp (-(t ^ 2) / ε)) := by positivity
                linarith
        have hint_qtR : IntegrableOn (fun t : ℝ => qtilde t * (airyHeatRem ε t : ℂ)) (Ioi δ₀) volume := by
          have hR_meas : Measurable (airyHeatRem ε) := by
            unfold airyHeatRem K_free K_Dir
            refine (measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))).sub ?_
            exact Measurable.tsum fun k => ((measurable_const.mul (hAi_cont.measurable.comp (by fun_prop))).mul
              (hAi_cont.measurable.comp (by fun_prop)))
          refine (hint_gauss_deriv.1.const_mul C_k).mono'
            ((hqt_meas.mul (Complex.continuous_ofReal.measurable.comp hR_meas)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hdom_t t ht
        calc 2 * ‖∫ t in Ioi δ₀, qtilde t * (airyHeatRem ε t : ℂ)‖
            ≤ 2 * ∫ t in Ioi δ₀, ‖qtilde t * (airyHeatRem ε t : ℂ)‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) zero_le_two
          _ ≤ 2 * ∫ t in Ioi δ₀, C_k * ((2 * t / ε) * Real.exp (-(t ^ 2) / ε)) :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_qtR.norm (hint_gauss_deriv.1.const_mul C_k)
                measurableSet_Ioi hdom_t) zero_le_two
          _ = 2 * (C_k * Real.exp (-(δ₀ ^ 2) / ε)) := by rw [integral_const_mul, hint_gauss_deriv.2]
          _ = (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε) := by
              dsimp only [C_k]; ring
      -- Step 3c: Isolate `k = 0` term from `hzero_sum`:
      have hre_sum := congrArg Complex.re hzero_sum.2
      have htsum_re : (∑' k : ℕ, ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ)).re =
          ∑' k : ℕ, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * ρ_η (h_star + airyZero k) := by
        have hrew : (fun k : ℕ => ((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2 : ℝ) : ℂ) * (ρ_η (h_star + airyZero k) : ℂ)) =
            fun k : ℕ => (((Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * ρ_η (h_star + airyZero k) : ℝ) : ℂ) := by
          ext k; push_cast; rfl
        rw [hrew, ← Complex.ofReal_tsum, Complex.ofReal_re]
      rw [htsum_re, Complex.add_re] at hre_sum
      have hterm_nonpos : ∀ k : ℕ, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * ρ_η (h_star + airyZero k) ≤ 0 := fun k => by
        have ha_le : airyZero k ≤ airyZero 0 := airyZero_strictAnti.antitone (Nat.zero_le k)
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hρη_neg _ (by linarith))
      have hsum_real : Summable (fun k : ℕ => (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * ρ_η (h_star + airyZero k)) := by
        have h1 := hzero_sum.1.norm
        refine Summable.of_norm_bounded h1 fun k => ?_
        rw [Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hk0_ge : ∑' k : ℕ, (Real.exp (ε * airyZero k) / Ai' (airyZero k) ^ 2) * ρ_η (h_star + airyZero k) ≤
          (Real.exp (ε * airyZero 0) / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0) := by
        have hsplit := hsum_real.tsum_eq_zero_add
        rw [hsplit]
        have htail : ∑' k : ℕ, (Real.exp (ε * airyZero (k + 1)) / Ai' (airyZero (k + 1)) ^ 2) * ρ_η (h_star + airyZero (k + 1)) ≤ 0 :=
          tsum_nonpos fun k => hterm_nonpos (k + 1)
        linarith
      have hrem_re : -(2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε) ≤
          (∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z).re := by
        have h1 := neg_abs_le (∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z).re
        have h2 := Complex.abs_re_le_norm (∫ z in Ioi δ₀, (D_airy ε z : ℂ) * q z)
        linarith
      linarith
    -- Step 4: Let `ε ↓ 0` in `hmain_ε`!
    have hle0 : (1 / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (sq_nonneg _)) (hρη_neg _ (by linarith))
    have hge0 : 0 ≤ (1 / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0) := by
      have hlim_lhs : Tendsto (fun ε : ℝ => (Real.exp (ε * airyZero 0) / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0))
          (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0))) := by
        have hc : Continuous (fun ε : ℝ => (Real.exp (ε * airyZero 0) / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0)) :=
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const _).mul continuous_const
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim_rhs : Tendsto (fun ε : ℝ =>
          (Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ))).re -
            (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε))
          (nhdsWithin 0 (Ioi 0)) (nhds (∫ τ : ℝ, ρ_η τ)) := by
        have hFη_lim : Tendsto (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ)))
            (nhdsWithin 0 (Ioi 0)) (nhds (F 0 * Φ 0)) := by
          have h1 : Tendsto (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (h_star : ℂ))) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
            have hc : Continuous (fun ε : ℝ => Complex.exp (-(ε : ℂ) * (h_star : ℂ))) :=
              Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun ε : ℝ => F (ε : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (F 0)) := by
            have h := (hF_cont 0 (by simp)).tendsto
            have hmap : Tendsto (fun ε : ℝ => (ε : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhdsWithin (0 : ℂ) {w : ℂ | 0 ≤ w.re}) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
                (by filter_upwards [self_mem_nhdsWithin] with ε hε; simp [(Set.mem_Ioi.mp hε).le])
            exact h.comp hmap
          have h3 : Tendsto (fun ε : ℝ => Φ (ε : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (Φ 0)) :=
            ((hΦ_diff.continuous.comp Complex.continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using h1.mul (h2.mul h3)
        have hre_lim : Tendsto (fun ε : ℝ => (Complex.exp (-(ε : ℂ) * (h_star : ℂ)) * (F (ε : ℂ) * Φ (ε : ℂ))).re)
            (nhdsWithin 0 (Ioi 0)) (nhds (∫ τ : ℝ, ρ_η τ)) := by
          have hval : (F 0 * Φ 0).re = ∫ τ : ℝ, ρ_η τ := by
            rw [← hFη_eq 0 (le_refl 0)]; simp only [zero_mul, Complex.exp_zero, one_mul]
            rw [show (∫ τ : ℝ, (ρ_η τ : ℂ)) = ((∫ τ : ℝ, ρ_η τ : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re]
          rw [← hval]
          exact (Complex.continuous_re.tendsto _).comp hFη_lim
        have hrem_lim : Tendsto (fun ε : ℝ =>
            (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε * Real.exp (-(δ₀ ^ 2) / ε))
            (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          refine squeeze_zero_norm' (a := fun ε : ℝ => (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε) ?_ ?_
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            have hε0 : 0 < ε := Set.mem_Ioi.mp hε
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hexp1 : Real.exp (-(δ₀ ^ 2) / ε) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg δ₀)) hε0.le)
            nlinarith [show 0 ≤ (2 * M_g' * Real.exp (1 / 12) / (Real.sqrt Real.pi * Real.sqrt δ₀)) * Real.sqrt ε by positivity]
          · simpa using tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
        simpa using hre_lim.sub hrem_lim
      have hge := le_of_tendsto_of_tendsto hlim_rhs hlim_lhs (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact hmain_ε ε hε.1 hε.2.le)
      exact le_trans hρη_tot hge
    have h0 : (1 / Ai' (airyZero 0) ^ 2) * ρ_η (h_star + airyZero 0) = 0 := le_antisymm hle0 hge0
    exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero one_ne_zero (pow_ne_zero 2 (Ai'_airyZero_ne_zero 0)))
  -- Step 4b: Identity theorem on `ρ_ηC` ⇒ `ρ_ηC ≡ 0` ⇒ `F(iv) * Φ(iv) = 0` ⇒ `F(iv) = 0` ⇒ `μ₁ = μ₂`!
  have hρηC_zero : ∀ ζ : ℂ, ρ_ηC ζ = 0 := by
    let x₀ : ℝ := (h_tilde1 + (-airyZero 0)) / 2 + airyZero 0
    have hfreq : ∃ᶠ ζ in nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ, ρ_ηC ζ = 0 := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨t, ht_open, hx₀t, hsub⟩ := hs
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ht_open _ hx₀t
      let δ : ℝ := min (r / 2) ((-airyZero 0 - h_tilde1) / 4)
      have hδ : 0 < δ := lt_min (by positivity) (by linarith)
      let x₁ : ℝ := x₀ + δ
      refine ⟨(x₁ : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : x₁ - x₀ = δ := by dsimp only [x₁]; ring
        rw [this, abs_of_pos hδ]; linarith [min_le_left (r / 2) ((-airyZero 0 - h_tilde1) / 4)]
      · intro heq; have := congrArg Complex.re heq; simp [x₁] at this; linarith
      · rw [hρηC_real x₁]
        have h1 : x₁ = ((h_tilde1 + (-airyZero 0)) / 2 + δ) + airyZero 0 := by dsimp only [x₁, x₀]; ring
        rw [h1, hρη_zero_on _ (by linarith) (by linarith [min_le_right (r / 2) ((-airyZero 0 - h_tilde1) / 4)]),
          Complex.ofReal_zero]
    have hAn : AnalyticOnNhd ℂ ρ_ηC Set.univ := hρηC_diff.differentiableOn.analyticOnNhd isOpen_univ
    exact fun ζ => hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _) hfreq (Set.mem_univ ζ)
  have hF_iv_zero : ∀ v : ℝ, F (Complex.I * (v : ℂ)) = 0 := by
    intro v₀
    by_contra hne
    -- Since `v ↦ F(iv)` is continuous and `F(iv₀) ≠ 0`, `F(iv) ≠ 0` on a neighborhood of `v₀`,
    -- so `Φ(iv) = 0` on a neighborhood of `v₀`, hence `Φ ≡ 0` by identity theorem, contradicting `Φ(0) = 1`!
    have hF_iv_cont : Continuous (fun v : ℝ => F (Complex.I * (v : ℂ))) :=
      hF_cont.comp_continuous (continuous_const.mul Complex.continuous_ofReal) fun v => by simp
    obtain ⟨δ, hδ, hne_ball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hF_iv_cont) v₀ hne
    have hΦ_zero_on : ∀ v ∈ Metric.ball v₀ δ, Φ (Complex.I * (v : ℂ)) = 0 := by
      intro v hv
      have hprod0 : F (Complex.I * (v : ℂ)) * Φ (Complex.I * (v : ℂ)) = 0 := by
        rw [← hFη_eq (Complex.I * (v : ℂ)) (by simp)]
        have h0 : ∀ τ : ℝ, (ρ_η τ : ℂ) = 0 := fun τ => by rw [← hρηC_real τ, hρηC_zero]
        simp [h0]
      exact (mul_eq_zero.mp hprod0).resolve_left (hne_ball hv)
    have hfreq : ∃ᶠ w in nhdsWithin (Complex.I * (v₀ : ℂ)) {Complex.I * (v₀ : ℂ)}ᶜ, Φ w = 0 := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨t, ht_open, hmem, hsub⟩ := hs
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ht_open _ hmem
      let d : ℝ := min (r / 2) (δ / 2)
      have hd : 0 < d := lt_min (by positivity) (by positivity)
      refine ⟨Complex.I * ((v₀ + d : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq]
        have hdiff : Complex.I * ((v₀ + d : ℝ) : ℂ) - Complex.I * (v₀ : ℂ) = Complex.I * (d : ℂ) := by push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
        linarith [min_le_left (r / 2) (δ / 2)]
      · intro heq; have := congrArg Complex.im heq; simp at this; linarith
      · exact hΦ_zero_on (v₀ + d) (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
          linarith [min_le_right (r / 2) (δ / 2)])
    have hAn : AnalyticOnNhd ℂ Φ Set.univ := hΦ_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hΦ0_zero : Φ 0 = 0 :=
      hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _) hfreq (Set.mem_univ 0)
    have hΦ0_one : Φ 0 = 1 := by
      dsimp only [Φ]; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [show (∫ t : ℝ, (φ t : ℂ)) = ((∫ t : ℝ, φ t : ℝ) : ℂ) from integral_ofReal, hφ_int1, Complex.ofReal_one]
    exact one_ne_zero (hΦ0_one.symm.trans hΦ0_zero)
  exact measure_eq_of_fourier_eq_zero μ₁ μ₂ hF_iv_zero

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

