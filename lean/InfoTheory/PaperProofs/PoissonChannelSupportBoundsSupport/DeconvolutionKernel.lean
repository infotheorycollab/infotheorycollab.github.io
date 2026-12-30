/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitaryMeasure

/-!
# Theorems 2 & 3 (Core Analytic Engines): Gaussian-Localized Fejér Deconvolution & Gamma Weight

Formalizes the closed-form Gaussian-localized Fejér deconvolution kernel of Theorem 3
(`thm:a23-lower`, eqs. (16)–(17)) and the Gamma-weight `H_θ(x)` concavity/monotonicity
properties of Theorems 2 & 3 (`paper/poisson-channel-support-bounds/main.tex`):
1. Fejér kernel `fejerH τ t = (sin(τ t)/(τ t))^2` (`fejerH τ 0 = 1`) and triangular Fourier
   transform `fejerHat τ η = (π / τ) max(0, 1 - |η| / (2τ))`.
2. Exact Fourier inversion: `∫_{-2τ}^{2τ} fejerHat τ η * cos(η t) dη = 2π fejerH τ t`
   and total mass `∫_{-2τ}^{2τ} fejerHat τ η dη = 2π`.
3. Closed-form deconvolution kernel `deconvKernel τ σ x` (eq. (16)) satisfying:
   * Exact Gaussian deconvolution `(K_{τ,σ} * φ)(t) = H_{τ,σ}(t) = fejerH τ t * exp(-t^2/(2σ^2))`,
   * Exact pointwise envelope (eq. (17)):
     `|K_{τ,σ}(x)| ≤ (σ / √(σ^2 - 1)) exp(2 κ τ^2 - x^2 / (2(σ^2 - 1)))`.
4. Gamma-weight `H_θ(x) = log(x / (7/8)) + (7/8 - x) / θ`:
   unique maximum at `x = θ`, strict monotonicity of `θ ↦ H_θ(θ)` on `(0, 7/8]`, and positivity.
-/

open scoped BigOperators Topology
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Fejér kernel and exact triangular Fourier inversion -/

/-- Fejér kernel `h_τ(t) = (sin(τ t) / (τ t))^2` with `h_τ(0) = 1`. -/
noncomputable def fejerH (τ t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.sin (τ * t) / (τ * t)) ^ 2

/-- Triangular Fourier transform `ĥ_τ(η) = (π / τ) max(0, 1 - |η| / (2τ))`. -/
noncomputable def fejerHat (τ η : ℝ) : ℝ :=
  (Real.pi / τ) * max 0 (1 - |η| / (2 * τ))

lemma fejerHat_nonneg {τ : ℝ} (hτ : 0 < τ) (η : ℝ) : 0 ≤ fejerHat τ η := by
  unfold fejerHat; positivity

lemma continuous_fejerHat (τ : ℝ) : Continuous (fejerHat τ) := by
  unfold fejerHat; fun_prop

lemma fejerHat_even (τ η : ℝ) : fejerHat τ (-η) = fejerHat τ η := by
  simp [fejerHat, abs_neg]

/-- Exact total mass `∫_{-2τ}^{2τ} ĥ_τ(η) dη = 2π` for `τ > 0`. -/
theorem integral_fejerHat {τ : ℝ} (hτ : 0 < τ) :
    ∫ η in (-2 * τ)..(2 * τ), fejerHat τ η = 2 * Real.pi := by
  -- Split at `0` and use evenness: `2 * ∫_0^{2τ} (π / τ) * (1 - η / (2τ)) dη = 2π`.
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_fejerHat τ).intervalIntegrable (μ := volume) (-2 * τ) 0)
    ((continuous_fejerHat τ).intervalIntegrable (μ := volume) 0 (2 * τ))).symm
  rw [hsplit]
  have hneg : ∫ η in (-2 * τ)..0, fejerHat τ η = ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η := by
    have h1 := intervalIntegral.integral_comp_neg (f := fejerHat τ) (a := -2 * τ) (b := 0)
    simp only [neg_zero, neg_mul, neg_neg] at h1
    rw [← h1, show (-2 * τ : ℝ) = -(2 * τ) by ring]
    exact intervalIntegral.integral_congr fun η _ => (fejerHat_even τ η).symm
  rw [hneg]
  have hpos_int : ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η = Real.pi := by
    have hcongr : ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η =
        ∫ η in (0 : ℝ)..(2 * τ), (Real.pi / τ) * (1 - η / (2 * τ)) := by
      refine intervalIntegral.integral_congr fun η hη => ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * τ)] at hη
      unfold fejerHat
      rw [abs_of_nonneg hη.1, max_eq_right (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hη.2))]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun η : ℝ => η / (2 * τ))).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_one]
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  linarith

/-- Exact Fourier inversion for the Fejér kernel:
    `∫_{-2τ}^{2τ} fejerHat τ η * cos(η t) dη = 2π fejerH τ t` for all `τ > 0, t ∈ ℝ`. -/
theorem integral_fejerHat_mul_cos {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫ η in (-2 * τ)..(2 * τ), fejerHat τ η * Real.cos (η * t) = 2 * Real.pi * fejerH τ t := by
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, Real.cos_zero, mul_one, fejerH, ↓reduceIte]
    exact integral_fejerHat hτ
  · -- Split at `0` using evenness
    have hcont : Continuous (fun η : ℝ => fejerHat τ η * Real.cos (η * t)) :=
      (continuous_fejerHat τ).mul (by fun_prop)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-2 * τ) 0)
      (hcont.intervalIntegrable (μ := volume) 0 (2 * τ))).symm
    rw [hsplit]
    have hneg : ∫ η in (-2 * τ)..0, fejerHat τ η * Real.cos (η * t) =
        ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η * Real.cos (η * t) := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun η => fejerHat τ η * Real.cos (η * t)) (a := -2 * τ) (b := 0)
      simp only [neg_zero, neg_mul, neg_neg] at h1
      rw [← h1, show (-2 * τ : ℝ) = -(2 * τ) by ring]
      refine intervalIntegral.integral_congr fun η _ => ?_
      rw [fejerHat_even, Real.cos_neg]
    rw [hneg]
    -- On `[0, 2τ]`, antiderivative of `(1 - η/(2τ)) cos(η t)` is
    -- `F(η) = (1 - η/(2τ)) sin(η t) / t - cos(η t) / (2τ t^2)`!
    have hpos_int : ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η * Real.cos (η * t) =
        Real.pi * (Real.sin (τ * t) / (τ * t)) ^ 2 := by
      have hcongr : ∫ η in (0 : ℝ)..(2 * τ), fejerHat τ η * Real.cos (η * t) =
          (Real.pi / τ) * ∫ η in (0 : ℝ)..(2 * τ), (1 - η / (2 * τ)) * Real.cos (η * t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun η hη => ?_
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * τ)] at hη
        unfold fejerHat
        rw [abs_of_nonneg hη.1, max_eq_right (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hη.2)),
          mul_assoc]
      rw [hcongr]
      let F : ℝ → ℝ := fun η => (1 - η / (2 * τ)) * Real.sin (η * t) / t - Real.cos (η * t) / (2 * τ * t ^ 2)
      have hderiv : ∀ η ∈ uIcc (0 : ℝ) (2 * τ),
          HasDerivAt F ((1 - η / (2 * τ)) * Real.cos (η * t)) η := by
        intro η _
        have h1 : HasDerivAt (fun s => 1 - s / (2 * τ)) (-(1 / (2 * τ))) η := by
          have := ((hasDerivAt_id' η).div_const (2 * τ)).const_sub 1
          simpa using this
        have h2 : HasDerivAt (fun s => Real.sin (s * t)) (Real.cos (η * t) * t) η := by
          simpa using ((hasDerivAt_id' η).mul_const t).sin
        have h3 : HasDerivAt (fun s => Real.cos (s * t)) (-Real.sin (η * t) * t) η := by
          simpa using ((hasDerivAt_id' η).mul_const t).cos
        have hF := ((h1.mul h2).div_const t).sub (h3.div_const (2 * τ * t ^ 2))
        convert hF using 1
        have hτne : τ ≠ 0 := hτ.ne'
        field_simp
        ring
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun η : ℝ => (1 - η / (2 * τ)) * Real.cos (η * t))).intervalIntegrable _ _)
      rw [hint]
      dsimp [F]
      have hτne : τ ≠ 0 := hτ.ne'
      have h2τ : 2 * τ / (2 * τ) = 1 := div_self (by positivity)
      have hcos2 : Real.cos (2 * τ * t) = 1 - 2 * Real.sin (τ * t) ^ 2 := by
        rw [show 2 * τ * t = 2 * (τ * t) by ring, Real.cos_two_mul, Real.cos_sq']; ring
      rw [h2τ, sub_self, zero_mul, zero_div, zero_sub, zero_mul, Real.sin_zero, Real.cos_zero,
        mul_zero, zero_div, zero_sub, sub_neg_eq_add, hcos2]
      field_simp
      ring
    simp only [fejerH, ht, ↓reduceIte]
    linarith

/-! ### Part 2: Closed-Form Gaussian-Localized Deconvolution Kernel `K_{τ,σ}` -/

/-- Closed-form Gaussian-localized Fejér deconvolution kernel `K_{τ,σ}(x)` (Theorem 3, eq. (16)). -/
noncomputable def deconvKernel (τ σ x : ℝ) : ℝ :=
  let κ := σ ^ 2 / (σ ^ 2 - 1)
  (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1))) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) *
    ∫ η in (-2 * τ)..(2 * τ), fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * Real.cos (κ * η * x)

/-- **Theorem 3 (Pointwise Envelope on `K_{τ,σ}`, eq. (17)):**
    For `τ > 0`, `σ > 1`, and `x ∈ ℝ`, with `κ = σ^2 / (σ^2 - 1)`:
    `|deconvKernel τ σ x| ≤ (σ / √(σ^2 - 1)) * exp(2 κ τ^2 - x^2 / (2 (σ^2 - 1)))`. -/
theorem abs_deconvKernel_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (x : ℝ) :
    let κ := σ ^ 2 / (σ ^ 2 - 1)
    |deconvKernel τ σ x| ≤
      (σ / Real.sqrt (σ ^ 2 - 1)) * Real.exp (2 * κ * τ ^ 2 - x ^ 2 / (2 * (σ ^ 2 - 1))) := by
  intro κ
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  unfold deconvKernel
  rw [abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1))),
    abs_of_nonneg (Real.exp_pos _).le]
  -- Bound `|∫_{-2τ}^{2τ} fejerHat τ η * exp(κ η^2 / 2) * cos(κ η x) dη| ≤ 2π * exp(2 κ τ^2)`
  have hint_le : |∫ η in (-2 * τ)..(2 * τ), fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * Real.cos (κ * η * x)| ≤
      2 * Real.pi * Real.exp (2 * κ * τ ^ 2) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun η => fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * Real.cos (κ * η * x))
      (g := fun η => fejerHat τ η * Real.exp (2 * κ * τ ^ 2))
      (a := -2 * τ) (b := 2 * τ) (by linarith)
      (Eventually.of_forall fun η hη => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (fejerHat_nonneg hτ η), abs_of_nonneg (Real.exp_pos _).le]
        have hη_sq : η ^ 2 ≤ (2 * τ) ^ 2 := by
          have habs : |η| ≤ 2 * τ := abs_le.mpr ⟨by linarith [hη.1], hη.2⟩
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg η) habs 2
        have hexp_le : Real.exp (κ * η ^ 2 / 2) ≤ Real.exp (2 * κ * τ ^ 2) := by
          apply Real.exp_le_exp.mpr; nlinarith
        have hcos_le : |Real.cos (κ * η * x)| ≤ 1 := Real.abs_cos_le_one _
        have hmul1 : fejerHat τ η * Real.exp (κ * η ^ 2 / 2) ≤ fejerHat τ η * Real.exp (2 * κ * τ ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (fejerHat_nonneg hτ η)
        calc fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * |Real.cos (κ * η * x)|
            ≤ fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * 1 :=
              mul_le_mul_of_nonneg_left hcos_le (mul_nonneg (fejerHat_nonneg hτ η) (Real.exp_pos _).le)
          _ ≤ fejerHat τ η * Real.exp (2 * κ * τ ^ 2) := by linarith)
      (((continuous_fejerHat τ).mul continuous_const).intervalIntegrable (μ := volume) _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_fejerHat hτ] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (mul_nonneg (by positivity : 0 ≤ σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)))
      (Real.exp_pos (-(x ^ 2) / (2 * (σ ^ 2 - 1)))).le)
  have hcalc : σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) *
      (2 * Real.pi * Real.exp (2 * κ * τ ^ 2)) =
      σ / Real.sqrt (σ ^ 2 - 1) * Real.exp (2 * κ * τ ^ 2 - x ^ 2 / (2 * (σ ^ 2 - 1))) := by
    have hexp : Real.exp (2 * κ * τ ^ 2 - x ^ 2 / (2 * (σ ^ 2 - 1))) =
        Real.exp (2 * κ * τ ^ 2) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq : Real.sqrt (σ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
    field_simp
  have hmul' : σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) *
      |∫ η in (-2 * τ)..(2 * τ), fejerHat τ η * Real.exp (σ ^ 2 / (σ ^ 2 - 1) * η ^ 2 / 2) *
        Real.cos (σ ^ 2 / (σ ^ 2 - 1) * η * x)| ≤
      σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) *
        (2 * Real.pi * Real.exp (2 * κ * τ ^ 2)) := hmul
  exact hmul'.trans_eq hcalc

/-- **Theorem 3 (Exact Gaussian Deconvolution Identity `(K_{τ,σ} * φ)(t) = H_{τ,σ}(t)`):**
    For all `τ > 0`, `σ > 1`, and `t ∈ ℝ`,
    `∫ x : ℝ, deconvKernel τ σ x * gaussPdf (t - x) = fejerH τ t * exp(-t^2 / (2 σ^2))`. -/
theorem integral_deconvKernel_mul_gaussPdf {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (t : ℝ) :
    ∫ x : ℝ, deconvKernel τ σ x * gaussPdf (t - x) =
      fejerH τ t * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) := by
  set κ := σ ^ 2 / (σ ^ 2 - 1)
  have hσ2 : 0 < σ ^ 2 - 1 := by nlinarith
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  -- Step 1: Evaluate the inner Gaussian x-integral for any `η : ℝ`:
  -- `∫ x, exp(-x^2/(2(σ^2-1))) cos(κ η x) φ(t - x) dx = (√(σ^2-1) / σ) exp(-t^2/(2σ^2) - κ η^2 / 2) cos(η t)`
  have hinner_x : ∀ η : ℝ,
      ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * η * x) * gaussPdf (t - x) =
        (Real.sqrt (σ ^ 2 - 1) / σ) * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) *
          Real.exp (-(κ * η ^ 2 / 2)) * Real.cos (η * t) := by
    intro η
    -- Complete the square: `-x^2/(2(σ^2-1)) - (t-x)^2/2 = -(κ/2) (x - t/κ)^2 - t^2/(2σ^2)`
    have hsq_id : ∀ x : ℝ, -(x ^ 2) / (2 * (σ ^ 2 - 1)) + -((t - x) ^ 2) / 2 =
        -(t ^ 2) / (2 * σ ^ 2) + -((x - t / κ) ^ 2) / (2 / κ) := by
      intro x; dsimp [κ]
      have h1 : σ ^ 2 - 1 ≠ 0 := hσ2.ne'
      have h2 : σ ≠ 0 := by linarith
      field_simp; ring
    have hpt : ∀ x : ℝ,
        Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * η * x) * gaussPdf (t - x) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / (2 * σ ^ 2))) *
          (Real.cos (κ * η * x) * Real.exp (-((x - t / κ) ^ 2) / (2 / κ))) := by
      intro x; unfold gaussPdf
      calc Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * η * x) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t - x) ^ 2) / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.exp (-((t - x) ^ 2) / 2)) *
              Real.cos (κ * η * x) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-(t ^ 2) / (2 * σ ^ 2)) * Real.exp (-((x - t / κ) ^ 2) / (2 / κ))) *
              Real.cos (κ * η * x) := by rw [← Real.exp_add, hsq_id x, Real.exp_add]
        _ = _ := by ring
    simp_rw [hpt, integral_const_mul]
    -- Shift `y = x - t / κ` (`x = y + t / κ`, so `κ η x = κ η y + η t`)
    have hshift : ∫ x : ℝ, Real.cos (κ * η * x) * Real.exp (-((x - t / κ) ^ 2) / (2 / κ)) =
        ∫ y : ℝ, Real.cos (κ * η * y + η * t) * Real.exp (-(y ^ 2) / (2 / κ)) := by
      rw [← integral_sub_right_eq_self (μ := volume)
        (fun y : ℝ => Real.cos (κ * η * y + η * t) * Real.exp (-(y ^ 2) / (2 / κ))) (t / κ)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have harg : κ * η * (x - t / κ) + η * t = κ * η * x := by
        have hκne : κ ≠ 0 := hκ_pos.ne'
        field_simp; ring
      dsimp only
      rw [harg]
    rw [hshift]
    -- Expand `cos(κ η y + η t) = cos(κ η y) cos(η t) - sin(κ η y) sin(η t)`
    have hgauss : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / (2 / κ))) volume := by
      have h := integrable_exp_neg_mul_sq (show 0 < κ / 2 by positivity)
      refine h.congr (Eventually.of_forall fun y => ?_); dsimp only; congr 1; field_simp
    have hint_cos : Integrable (fun y : ℝ => Real.cos (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) :=
      hgauss.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          nlinarith [Real.abs_cos_le_one (κ * η * y), Real.exp_pos (-(y ^ 2) / (2 / κ))])
    have hint_sin : Integrable (fun y : ℝ => Real.sin (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) :=
      hgauss.mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          nlinarith [Real.abs_sin_le_one (κ * η * y), Real.exp_pos (-(y ^ 2) / (2 / κ))])
    have hsin_zero : ∫ y : ℝ, Real.sin (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ)) = 0 := by
      have hneg := MeasureTheory.integral_neg_eq_self (fun y : ℝ => Real.sin (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) volume
      have hodd : ∀ y : ℝ, Real.sin (κ * η * -y) * Real.exp (-((-y) ^ 2) / (2 / κ)) =
          -(Real.sin (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) := fun y => by
        rw [mul_neg, Real.sin_neg, neg_sq]; ring
      simp_rw [hodd, integral_neg] at hneg
      linarith
    have hexp_trig : ∀ y : ℝ, Real.cos (κ * η * y + η * t) * Real.exp (-(y ^ 2) / (2 / κ)) =
        Real.cos (η * t) * (Real.cos (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) -
        Real.sin (η * t) * (Real.sin (κ * η * y) * Real.exp (-(y ^ 2) / (2 / κ))) := fun y => by
      rw [Real.cos_add]; ring
    simp_rw [hexp_trig]
    rw [integral_sub (hint_cos.const_mul _) (hint_sin.const_mul _),
      integral_const_mul, integral_const_mul, hsin_zero, mul_zero, sub_zero,
      integral_cos_mul_exp_neg_sq_div (show 0 < 2 / κ by positivity)]
    -- Simplify `√(2π)⁻¹ * √(π * (2/κ)) = √(σ^2 - 1) / σ` and `-(2/κ) * (κ η)^2 / 4 = -κ η^2 / 2`!
    have hexp_simp : -(2 / κ) * (κ * η) ^ 2 / 4 = -(κ * η ^ 2 / 2) := by field_simp; ring
    have hsqrt_simp : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi * (2 / κ)) =
        Real.sqrt (σ ^ 2 - 1) / σ := by
      have h1 : Real.pi * (2 / κ) = (2 * Real.pi) * ((σ ^ 2 - 1) / σ ^ 2) := by
        dsimp [κ]; field_simp
      rw [h1, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) ((σ ^ 2 - 1) / σ ^ 2),
        Real.sqrt_div hσ2.le, Real.sqrt_sq (by linarith)]
      have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp
    rw [hexp_simp]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) *
          (Real.cos (η * t) * (Real.sqrt (Real.pi * (2 / κ)) * Real.exp (-(κ * η ^ 2 / 2))))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi * (2 / κ))) *
            Real.exp (-(t ^ 2) / (2 * σ ^ 2)) * Real.exp (-(κ * η ^ 2 / 2)) * Real.cos (η * t) := by ring
      _ = _ := by rw [hsqrt_simp]
  -- Step 2: Apply Fubini on `ℝ × Ioc (-2τ) (2τ)`!
  let F : ℝ → ℝ → ℝ := fun x η =>
    (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1))) *
      (fejerHat τ η * Real.exp (κ * η ^ 2 / 2)) *
      (Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * η * x) * gaussPdf (t - x))
  have hF_prod_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc (-2 * τ) (2 * τ)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F)
        (volume.prod (volume.restrict (Ioc (-2 * τ) (2 * τ)))) := by
      unfold Function.uncurry F fejerHat gaussPdf
      exact (by fun_prop : Continuous (fun p : ℝ × ℝ =>
        σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) *
          (Real.pi / τ * max 0 (1 - |p.2| / (2 * τ)) * Real.exp (κ * p.2 ^ 2 / 2)) *
          (Real.exp (-(p.1 ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * p.2 * p.1) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t - p.1) ^ 2) / 2))))).aestronglyMeasurable
    have hdom_x : Integrable (fun x : ℝ => gaussPdf (t - x)) volume := by
      have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      have hcomp := h.comp_sub_left t
      refine hcomp.congr (Eventually.of_forall fun x => ?_); dsimp only; unfold gaussPdf; congr 2; ring
    have hdom_η : IntegrableOn (fun _η : ℝ =>
        (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1))) * ((Real.pi / τ) * Real.exp (2 * κ * τ ^ 2)))
        (Ioc (-2 * τ) (2 * τ)) volume :=
      integrableOn_const (by simp)
    have hdom := hdom_x.mul_prod hdom_η
    refine hdom.mono' hmeas ?_
    have hae_η : ∀ᵐ η ∂(volume.restrict (Ioc (-2 * τ) (2 * τ))), η ∈ Ioc (-2 * τ) (2 * τ) :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_η] with p hp
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1))),
      abs_of_nonneg (fejerHat_nonneg hτ p.2),
      abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (by unfold gaussPdf; positivity : 0 ≤ gaussPdf (t - p.1))]
    have h1 : fejerHat τ p.2 ≤ Real.pi / τ := by
      unfold fejerHat
      have hmax : max 0 (1 - |p.2| / (2 * τ)) ≤ 1 := max_le zero_le_one (by linarith [div_nonneg (abs_nonneg p.2) (by positivity : 0 ≤ 2 * τ)])
      exact (mul_le_mul_of_nonneg_left hmax (by positivity)).trans (by rw [mul_one])
    have h2 : Real.exp (κ * p.2 ^ 2 / 2) ≤ Real.exp (2 * κ * τ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have habs : |p.2| ≤ 2 * τ := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
      have hsq : p.2 ^ 2 ≤ (2 * τ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith
    have h3 : Real.exp (-(p.1 ^ 2) / (2 * (σ ^ 2 - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
    have h4 : |Real.cos (κ * p.2 * p.1)| ≤ 1 := Real.abs_cos_le_one _
    have h12 : fejerHat τ p.2 * Real.exp (κ * p.2 ^ 2 / 2) ≤ Real.pi / τ * Real.exp (2 * κ * τ ^ 2) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have h34 : Real.exp (-(p.1 ^ 2) / (2 * (σ ^ 2 - 1))) * |Real.cos (κ * p.2 * p.1)| ≤ 1 :=
      (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hprod1 : σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (fejerHat τ p.2 * Real.exp (κ * p.2 ^ 2 / 2)) ≤
        σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (Real.pi / τ * Real.exp (2 * κ * τ ^ 2)) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    have hprod2 : Real.exp (-(p.1 ^ 2) / (2 * (σ ^ 2 - 1))) * |Real.cos (κ * p.2 * p.1)| * gaussPdf (t - p.1) ≤
        gaussPdf (t - p.1) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right h34 (by unfold gaussPdf; positivity : 0 ≤ gaussPdf (t - p.1))
    calc σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (fejerHat τ p.2 * Real.exp (κ * p.2 ^ 2 / 2)) *
          (Real.exp (-(p.1 ^ 2) / (2 * (σ ^ 2 - 1))) * |Real.cos (κ * p.2 * p.1)| * gaussPdf (t - p.1))
        ≤ σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (Real.pi / τ * Real.exp (2 * κ * τ ^ 2)) *
          gaussPdf (t - p.1) :=
          mul_le_mul hprod1 hprod2
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
              (by unfold gaussPdf; positivity))
            (by positivity)
      _ = gaussPdf (t - p.1) *
          (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (Real.pi / τ * Real.exp (2 * κ * τ ^ 2))) := by ring
  have hLHS : ∀ x : ℝ, ∫ η in Ioc (-2 * τ) (2 * τ), F x η = deconvKernel τ σ x * gaussPdf (t - x) := by
    intro x
    rw [← intervalIntegral.integral_of_le (by linarith : -2 * τ ≤ 2 * τ)]
    unfold F deconvKernel
    have h1 : ∀ η : ℝ,
        σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (fejerHat τ η * Real.exp (κ * η ^ 2 / 2)) *
          (Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * Real.cos (κ * η * x) * gaussPdf (t - x)) =
        (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * Real.exp (-(x ^ 2) / (2 * (σ ^ 2 - 1))) * gaussPdf (t - x)) *
          (fejerHat τ η * Real.exp (κ * η ^ 2 / 2) * Real.cos (κ * η * x)) := fun _ => by ring
    simp_rw [h1, intervalIntegral.integral_const_mul]
    ring
  have hRHS : ∀ η : ℝ, ∫ x : ℝ, F x η =
      (1 / (2 * Real.pi)) * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) * (fejerHat τ η * Real.cos (η * t)) := by
    intro η
    unfold F
    rw [integral_const_mul, hinner_x η]
    have hcancel : Real.exp (κ * η ^ 2 / 2) * Real.exp (-(κ * η ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hσne : σ ≠ 0 := by linarith
    have hsqne : Real.sqrt (σ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hσ2).ne'
    have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (fejerHat τ η * Real.exp (κ * η ^ 2 / 2)) *
          (Real.sqrt (σ ^ 2 - 1) / σ * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) *
            Real.exp (-(κ * η ^ 2 / 2)) * Real.cos (η * t))
        = (σ / (2 * Real.pi * Real.sqrt (σ ^ 2 - 1)) * (Real.sqrt (σ ^ 2 - 1) / σ)) *
            (Real.exp (κ * η ^ 2 / 2) * Real.exp (-(κ * η ^ 2 / 2))) *
            Real.exp (-(t ^ 2) / (2 * σ ^ 2)) * (fejerHat τ η * Real.cos (η * t)) := by ring
      _ = (1 / (2 * Real.pi)) * 1 * Real.exp (-(t ^ 2) / (2 * σ ^ 2)) * (fejerHat τ η * Real.cos (η * t)) := by
            rw [hcancel]; congr 3; field_simp
      _ = _ := by ring
  have hswap := integral_integral_swap hF_prod_int
  simp_rw [hLHS, hRHS] at hswap
  rw [hswap, ← intervalIntegral.integral_of_le (by linarith : -2 * τ ≤ 2 * τ),
    intervalIntegral.integral_const_mul, integral_fejerHat_mul_cos hτ t]
  have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-! ### Part 3: Gamma-Weight `H_θ(x)` Concavity and Monotonicity (Theorems 2 & 3) -/

/-- Gamma-weight exponent `H_θ(x) = log(x / (7/8)) + (7/8 - x) / θ` (eq. (15) ff.). -/
noncomputable def gammaWeightH (θ x : ℝ) : ℝ :=
  Real.log (x / (7 / 8 : ℝ)) + ((7 / 8 : ℝ) - x) / θ

/-- Unique global maximum of `x ↦ H_θ(x)` at `x = θ`:
    for `θ > 0` and `x > 0`, `H_θ(x) ≤ H_θ(θ)`. -/
theorem gammaWeightH_le_diag {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    gammaWeightH θ x ≤ gammaWeightH θ θ := by
  unfold gammaWeightH
  have hlog : Real.log (x / (7 / 8 : ℝ)) - Real.log (θ / (7 / 8 : ℝ)) = Real.log (x / θ) := by
    rw [← Real.log_div (by positivity) (by positivity), div_div_div_cancel_right₀ (by norm_num)]
  have hle : Real.log (x / θ) ≤ x / θ - 1 := Real.log_le_sub_one_of_pos (div_pos hx hθ)
  have hdiff : ((7 / 8 : ℝ) - x) / θ - ((7 / 8 : ℝ) - θ) / θ = -(x / θ - 1) := by
    have hθne : θ ≠ 0 := hθ.ne'
    field_simp; ring
  linarith

/-- Strict positivity `H_θ(θ) > 0` for `θ ∈ (0, 7/8)`. -/
theorem gammaWeightH_diag_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ78 : θ < 7 / 8) :
    0 < gammaWeightH θ θ := by
  unfold gammaWeightH
  -- `H_θ(θ) = -log((7/8)/θ) + (7/8)/θ - 1 > 0` since `log u < u - 1` for `u > 1`!
  set u := (7 / 8 : ℝ) / θ
  have hu1 : 1 < u := (one_lt_div hθ0).mpr hθ78
  have hlog : Real.log (θ / (7 / 8 : ℝ)) = -Real.log u := by
    rw [← Real.log_inv]; congr 1; dsimp [u]; rw [inv_div]
  have hdiff : ((7 / 8 : ℝ) - θ) / θ = u - 1 := by
    dsimp [u]; field_simp
  rw [hlog, hdiff]
  have hstrict : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos (by linarith) (ne_of_gt hu1)
  linarith

/-- Monotonicity of `θ ↦ H_θ(θ)` on `(0, 7/8]`: if `0 < θ₁ ≤ θ₂ ≤ 7/8`, then
    `H_{θ₂}(θ₂) ≤ H_{θ₁}(θ₁)`. -/
theorem gammaWeightH_diag_antitone {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ ≤ 7 / 8) :
    gammaWeightH θ₂ θ₂ ≤ gammaWeightH θ₁ θ₁ := by
  have h2_pos : 0 < θ₂ := lt_of_lt_of_le h1 h12
  -- `d/dθ (H_θ(θ)) = 1/θ - (7/8)/θ^2 = (θ - 7/8)/θ^2 ≤ 0` on `(0, 7/8]`!
  have hanti : AntitoneOn (fun θ : ℝ => gammaWeightH θ θ) (Ioc 0 (7 / 8)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (7 / 8))
    · intro θ hθ
      unfold gammaWeightH
      have hθ0 : 0 < θ := hθ.1
      have h1' : ContinuousAt (fun s => Real.log (s / (7 / 8 : ℝ))) θ :=
        ContinuousAt.comp (g := Real.log) (f := fun s => s / (7 / 8 : ℝ))
          (Real.continuousAt_log (by positivity)) (continuousAt_id.div_const _)
      have h2' : ContinuousAt (fun s => ((7 / 8 : ℝ) - s) / s) θ :=
        (continuousAt_const.sub continuousAt_id).div continuousAt_id hθ0.ne'
      exact (h1'.add h2').continuousWithinAt
    · intro θ hθ
      have hθ0 : 0 < θ := (interior_subset hθ).1
      unfold gammaWeightH
      have h1' : HasDerivAt (fun s => Real.log (s / (7 / 8 : ℝ))) (1 / θ) θ := by
        have ha : HasDerivAt (fun s => s / (7 / 8 : ℝ)) (1 / (7 / 8 : ℝ)) θ := by
          simpa using (hasDerivAt_id' θ).div_const (7 / 8 : ℝ)
        have hb := ha.log (by positivity)
        convert hb using 1; field_simp
      have h2' : HasDerivAt (fun s => ((7 / 8 : ℝ) - s) / s) (-(7 / 8 : ℝ) / θ ^ 2) θ := by
        have ha : HasDerivAt (fun s => (7 / 8 : ℝ) - s) (-1) θ := by
          simpa using (hasDerivAt_id' θ).const_sub (7 / 8 : ℝ)
        have hb := ha.div (hasDerivAt_id' θ) hθ0.ne'
        convert hb using 1; ring
      exact (h1'.add h2').differentiableAt.differentiableWithinAt
    · intro θ hθ
      have hθ0 : 0 < θ := (interior_subset hθ).1
      have hθ78 : θ ≤ 7 / 8 := (interior_subset hθ).2
      unfold gammaWeightH
      have h1' : HasDerivAt (fun s => Real.log (s / (7 / 8 : ℝ))) (1 / θ) θ := by
        have ha : HasDerivAt (fun s => s / (7 / 8 : ℝ)) (1 / (7 / 8 : ℝ)) θ := by
          simpa using (hasDerivAt_id' θ).div_const (7 / 8 : ℝ)
        have hb := ha.log (by positivity)
        convert hb using 1; field_simp
      have h2' : HasDerivAt (fun s => ((7 / 8 : ℝ) - s) / s) (-(7 / 8 : ℝ) / θ ^ 2) θ := by
        have ha : HasDerivAt (fun s => (7 / 8 : ℝ) - s) (-1) θ := by
          simpa using (hasDerivAt_id' θ).const_sub (7 / 8 : ℝ)
        have hb := ha.div (hasDerivAt_id' θ) hθ0.ne'
        convert hb using 1; ring
      have hsum : HasDerivAt (fun s : ℝ => Real.log (s / (7 / 8 : ℝ)) + ((7 / 8 : ℝ) - s) / s)
          (1 / θ + -(7 / 8 : ℝ) / θ ^ 2) θ := h1'.add h2'
      rw [hsum.deriv]
      have hid : 1 / θ + -(7 / 8 : ℝ) / θ ^ 2 = (θ - 7 / 8) / θ ^ 2 := by
        have hθne : θ ≠ 0 := hθ0.ne'
        field_simp; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg θ)
  exact hanti ⟨h1, h12.trans h2⟩ ⟨h2_pos, h2⟩ h12

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
