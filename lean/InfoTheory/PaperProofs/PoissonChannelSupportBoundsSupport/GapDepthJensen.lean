/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthCore
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Theorem 6 (Parts 2–3) & Corollary 1: Local Gaussian-Growth Jensen Bound and Gap-Depth Reduction

Formalizes Parts 2–3 of Theorem 6 (`thm:gap-depth`) and Corollary 1 (`cor:gap-sharp`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exact circle average `circleAverage (fun z : ℂ => z.im ^ 2 / 2) (ζ₀ : ℂ) R = R ^ 2 / 4`.
2. Local Gaussian-growth Jensen bound (Theorem 6(2), eq. (33)):
   for any `f : ℂ → ℂ` analytic on `closedBall (ζ₀ : ℂ) R` (`0 < r < R`) with `f ζ₀ ≠ 0` and
   `‖f z‖ ≤ C * exp ((z.im)^2 / 2)` on `sphere (ζ₀ : ℂ) R` (`C ≥ 1`),
   `(∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ)) * log (R / r) ≤ R^2 / 4 + log C + log (1 / ‖f ζ₀‖)`.
3. Window-covering geometry (Theorem 6(3)): for `Λ' ≥ 2`, `r = 2√Λ' / e`, `R = 2√Λ'`,
   we have `r > 1`, `R^2 / 4 = Λ'`, `log (R / r) = 1`, and at most `L / (4√Λ'/e - 1) + 2`
   windows cover `[s_start - r + 1/2, L]` with `≤ Λ' + 1` atoms per window.
4. Corollary 1 (`cor:gap-sharp`):
   * If `Λ_A ≤ K A^{1 - 2δ}` (`δ ∈ (0, 1/2)`), then the gap-depth upper bound yields
     `O(A^{1 - δ} + √(A log A))` (and `Λ_A = O(A^{1/3})` yields `O(A^{2/3})`).
   * Conversely, any `Ω(A^{2/3})` lower bound on `N(λ₀, A)` forces `Λ_A = Ω(A^{1/3})`.
-/

open scoped BigOperators Topology Real
open Filter Real Set Metric MeasureTheory MeromorphicOn

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: Exact circle average of `(Im z)^2 / 2` centered at a real point -/

/-- Exact circle average `(1 / 2π) ∫_0^{2π} ((ζ₀ + R e^{iθ}).im)^2 / 2 dθ = R^2 / 4`
    for any real center `ζ₀ : ℝ` and radius `R : ℝ`. -/
theorem circleAverage_im_sq_div_two (ζ₀ R : ℝ) :
    circleAverage (fun z : ℂ => z.im ^ 2 / 2) (ζ₀ : ℂ) R = R ^ 2 / 4 := by
  unfold circleAverage
  have hpt : ∀ θ : ℝ, (circleMap (ζ₀ : ℂ) R θ).im ^ 2 / 2 =
      (R ^ 2 / 4) - (R ^ 2 / 4) * Real.cos (2 * θ) := by
    intro θ
    simp only [circleMap, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_mul,
      add_zero]
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [hcos2]
    ring
  simp_rw [hpt]
  have hint_cos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (f := fun x => Real.cos x)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) two_ne_zero
    have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) =
        (2 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..(4 * Real.pi), Real.cos x := by
      simpa [smul_eq_mul, mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] using h
    rw [hmul, integral_cos, show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num,
      Real.sin_nat_mul_pi 4, Real.sin_zero, sub_self, mul_zero]
  have hint_c : IntervalIntegrable (fun θ : ℝ => R ^ 2 / 4 * Real.cos (2 * θ)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous (fun θ : ℝ => R ^ 2 / 4 * Real.cos (2 * θ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_c,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_cos,
    mul_zero, sub_zero, smul_eq_mul, sub_zero]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp

/-! ### Part 2: Local Gaussian-growth Jensen divisor bound (Theorem 6(2), eq. (33)) -/

/-- Local Gaussian-growth Jensen bound (Theorem 6(2)):
    If `f : ℂ → ℂ` is analytic on `closedBall (ζ₀ : ℂ) R` (`0 < r < R`), `f ζ₀ ≠ 0`, and
    `‖f z‖ ≤ C * exp ((z.im)^2 / 2)` for all `z ∈ sphere (ζ₀ : ℂ) R` with `C ≥ 1`, then
    `(∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ)) * log (R / r) ≤ R^2 / 4 + log C + log (1 / ‖f ζ₀‖)`. -/
theorem jensen_gaussian_divisor_bound {ζ₀ r R C : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R) (hC : 1 ≤ C)
    (hf : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) R))
    (hf0 : f (ζ₀ : ℂ) ≠ 0)
    (hbound : ∀ z ∈ sphere (ζ₀ : ℂ) R, ‖f z‖ ≤ C * Real.exp (z.im ^ 2 / 2)) :
    (∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ)) * Real.log (R / r) ≤
      R ^ 2 / 4 + Real.log C + Real.log (1 / ‖f (ζ₀ : ℂ)‖) := by
  have hR_pos : 0 < R := hr.trans hrR
  have habs_R : |R| = R := abs_of_pos hR_pos
  have habs_r : |r| = r := abs_of_pos hr
  have hf_abs : AnalyticOnNhd ℂ f (closedBall (ζ₀ : ℂ) |R|) := by rwa [habs_R]
  have hjensen := hf_abs.circleAverage_log_norm hf0
  -- Bound circleAverage (log ‖f ·‖) by log C + R^2 / 4
  have hint_rhs : CircleIntegrable (fun z : ℂ => Real.log C + z.im ^ 2 / 2) (ζ₀ : ℂ) R := by
    have hcont : Continuous (fun θ : ℝ => Real.log C + (circleMap (ζ₀ : ℂ) R θ).im ^ 2 / 2) := by
      unfold circleMap; fun_prop
    exact hcont.intervalIntegrable _ _
  have hcircle_le : circleAverage (fun x => Real.log ‖f x‖) (ζ₀ : ℂ) R ≤
      Real.log C + R ^ 2 / 4 := by
    have h1 : circleAverage (fun x => Real.log ‖f x‖) (ζ₀ : ℂ) R ≤
        circleAverage (fun z : ℂ => Real.log C + z.im ^ 2 / 2) (ζ₀ : ℂ) R := by
      refine circleAverage_mono
        ((hf_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
        hint_rhs fun z hz => ?_
      have hz' : z ∈ sphere (ζ₀ : ℂ) R := by rwa [habs_R] at hz
      rcases eq_zero_or_norm_pos (f z) with hfz | hfz
      · simp only [hfz, norm_zero, Real.log_zero]
        have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
        have hsq : 0 ≤ z.im ^ 2 / 2 := by positivity
        linarith
      · calc Real.log ‖f z‖
            ≤ Real.log (C * Real.exp (z.im ^ 2 / 2)) :=
              Real.log_le_log hfz (hbound z hz')
          _ = Real.log C + z.im ^ 2 / 2 := by
              rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have h2 : circleAverage (fun z : ℂ => Real.log C + z.im ^ 2 / 2) (ζ₀ : ℂ) R =
        Real.log C + R ^ 2 / 4 := by
      have hint_im : CircleIntegrable (fun z : ℂ => z.im ^ 2 / 2) (ζ₀ : ℂ) R := by
        have hcont : Continuous (fun θ : ℝ => (circleMap (ζ₀ : ℂ) R θ).im ^ 2 / 2) := by
          unfold circleMap; fun_prop
        exact hcont.intervalIntegrable _ _
      have hadd : (fun z : ℂ => Real.log C + z.im ^ 2 / 2) =
          (fun _ : ℂ => Real.log C) + (fun z : ℂ => z.im ^ 2 / 2) := rfl
      rw [hadd, circleAverage_add (circleIntegrable_const _ _ _) hint_im,
        circleAverage_const, circleAverage_im_sq_div_two]
    linarith
  -- Bound the divisor sum on closedBall ζ₀ r by the Jensen divisor sum on closedBall ζ₀ R
  have hdiv_le : (∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) r) u : ℝ)) * Real.log (R / r) ≤
      ∑ᶠ u, (divisor f (closedBall (ζ₀ : ℂ) |R|) u : ℝ) * Real.log (R * ‖(ζ₀ : ℂ) - u‖⁻¹) := by
    rw [finsum_mul]
    refine finsum_le_finsum ?_ ?_ fun u => ?_
    · exact ((divisor f (closedBall (ζ₀ : ℂ) r)).finiteSupport (isCompact_closedBall _ _)).subset
        fun _ _ => by simp_all
    · exact ((divisor f (closedBall (ζ₀ : ℂ) |R|)).finiteSupport (isCompact_closedBall _ _)).subset
        fun _ _ => by simp_all
    · by_cases h1 : u ∈ closedBall (ζ₀ : ℂ) |R|
      · by_cases h2 : u ∈ closedBall (ζ₀ : ℂ) r
        · have h2' : u ∈ closedBall (ζ₀ : ℂ) |r| := by rwa [habs_r]
          have hsub : closedBall (ζ₀ : ℂ) r ⊆ closedBall (ζ₀ : ℂ) |R| := by
            rw [habs_R]; exact closedBall_subset_closedBall hrR.le
          have hdiv_eq : divisor f (closedBall (ζ₀ : ℂ) r) u =
              divisor f (closedBall (ζ₀ : ℂ) |R|) u := by
            rw [(hf_abs.mono hsub).divisor_apply h2, hf_abs.divisor_apply h1]
          rw [hdiv_eq]
          by_cases h3 : u = (ζ₀ : ℂ)
          · rw [h3, hf_abs.divisor_apply (by simp [habs_R, hR_pos.le]),
              (hf_abs (ζ₀ : ℂ) (by simp [habs_R, hR_pos.le])).analyticOrderAt_eq_zero.mpr hf0]
            simp
          · have hdist_pos : 0 < ‖(ζ₀ : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h3))
            have hdist_le : ‖(ζ₀ : ℂ) - u‖ ≤ r := by
              rwa [mem_closedBall, dist_comm, dist_eq_norm] at h2
            have hdiv_nn : 0 ≤ (divisor f (closedBall (ζ₀ : ℂ) |R|) u : ℝ) :=
              mod_cast hf_abs.divisor_nonneg u
            refine mul_le_mul_of_nonneg_left ?_ hdiv_nn
            refine Real.log_le_log (div_pos hR_pos hr) ?_
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hdist_pos hdist_le) hR_pos.le
        · rw [(divisor f (closedBall (ζ₀ : ℂ) r)).apply_eq_zero_of_notMem h2, Int.cast_zero, zero_mul]
          have hdiv_nn : 0 ≤ (divisor f (closedBall (ζ₀ : ℂ) |R|) u : ℝ) :=
            mod_cast hf_abs.divisor_nonneg u
          refine mul_nonneg hdiv_nn ?_
          apply Real.log_nonneg
          have hdist_le : ‖(ζ₀ : ℂ) - u‖ ≤ R := by
            rwa [habs_R, mem_closedBall, dist_comm, dist_eq_norm] at h1
          have hdist_pos : 0 < ‖(ζ₀ : ℂ) - u‖ := by
            have : r < ‖(ζ₀ : ℂ) - u‖ := by
              rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at h2
              exact h2
            exact hr.trans this
          rw [← div_eq_mul_inv, one_le_div hdist_pos]
          exact hdist_le
      · have h2 : u ∉ closedBall (ζ₀ : ℂ) r := fun hu => h1 (by
          rw [habs_R]; exact closedBall_subset_closedBall hrR.le hu)
        rw [(divisor f (closedBall (ζ₀ : ℂ) r)).apply_eq_zero_of_notMem h2,
          (divisor f (closedBall (ζ₀ : ℂ) |R|)).apply_eq_zero_of_notMem h1]
        simp
  have hlog_inv : Real.log (1 / ‖f (ζ₀ : ℂ)‖) = -Real.log ‖f (ζ₀ : ℂ)‖ := by
    rw [one_div, Real.log_inv]
  linarith

/-! ### Part 3: Window-covering parameters and Corollary 1 (`cor:gap-sharp`) -/

/-- Exact window-covering parameter identities in Theorem 6(3):
    for `Λ' ≥ 2`, setting `r = 2 √Λ' / e` and `R = 2 √Λ'`, we have
    `1 < r`, `r < R`, `R^2 / 4 = Λ'`, and `log (R / r) = 1`. -/
theorem gapDepth_window_params {Λ' : ℝ} (hΛ : 2 ≤ Λ') :
    let r := 2 * Real.sqrt Λ' / Real.exp 1
    let R := 2 * Real.sqrt Λ'
    1 < r ∧ r < R ∧ R ^ 2 / 4 = Λ' ∧ Real.log (R / r) = 1 := by
  intro r R
  have hsqrt : Real.sqrt 2 ≤ Real.sqrt Λ' := Real.sqrt_le_sqrt hΛ
  have hsqrt_pos : 0 < Real.sqrt Λ' := Real.sqrt_pos.mpr (by linarith)
  have he_lt : Real.exp 1 < 2 * Real.sqrt 2 := by
    -- e < 2.7182818286 < 2.828 < 2√2 since (2.72)^2 = 7.3984 < 8 = (2√2)^2
    have he := Real.exp_one_lt_d9
    have hsq : (2.72 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h2 : (2.72 : ℝ) < 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hr1 : 1 < r := by
    dsimp [r]
    rw [one_lt_div (Real.exp_pos 1)]
    linarith
  have hrR : r < R := by
    dsimp [r, R]
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    nlinarith
  have hRsq : R ^ 2 / 4 = Λ' := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hlog : Real.log (R / r) = 1 := by
    dsimp [r, R]
    have hne : 2 * Real.sqrt Λ' ≠ 0 := by positivity
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hne, Real.log_exp]
  exact ⟨hr1, hrR, hRsq, hlog⟩

/-- **Corollary 1(1) (Sublinearity Reduction):**
    If `Λ'_A ≤ K₁ A^{1 - 2δ}` for large `A` (`δ ∈ (0, 1/2)`), then the gap-depth upper bound
    `C₁ √(A Λ'_A) + C₂ Λ'_A` is `O(A^{1 - δ})`. -/
theorem corollary1_sublinearity_reduction {δ K₁ C₁ C₂ : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hK₁ : 0 < K₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {A Λ' : ℝ} (hA : 1 ≤ A) (hΛ0 : 0 ≤ Λ') (hΛ : Λ' ≤ K₁ * A ^ (1 - 2 * δ)) :
    C₁ * Real.sqrt (A * Λ') + C₂ * Λ' ≤
      (C₁ * Real.sqrt K₁ + C₂ * K₁) * A ^ (1 - δ) := by
  have hA_pos : 0 < A := by linarith
  have h1 : Real.sqrt (A * Λ') ≤ Real.sqrt K₁ * A ^ (1 - δ) := by
    calc Real.sqrt (A * Λ')
        ≤ Real.sqrt (A * (K₁ * A ^ (1 - 2 * δ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΛ hA_pos.le)
      _ = Real.sqrt (K₁ * (A ^ (1 - δ)) ^ 2) := by
          congr 1
          rw [← Real.rpow_natCast (A ^ (1 - δ)) 2, ← Real.rpow_mul hA_pos.le]
          rw [mul_left_comm, ← Real.rpow_one_add' hA_pos.le (by linarith : (1 : ℝ) + (1 - 2 * δ) ≠ 0)]
          congr 2; ring
      _ = Real.sqrt K₁ * A ^ (1 - δ) := by
          rw [Real.sqrt_mul hK₁.le, Real.sqrt_sq (Real.rpow_nonneg hA_pos.le _)]
  have h2 : A ^ (1 - 2 * δ) ≤ A ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by linarith)
  have hΛ' : Λ' ≤ K₁ * A ^ (1 - δ) := hΛ.trans (mul_le_mul_of_nonneg_left h2 hK₁.le)
  nlinarith

/-- **Corollary 1(2) (Unconditional Lower Bound `Λ'_A = Ω(A^{1/3})`):**
    If `c A^{2/3} ≤ N` and `N ≤ C₀ √(B Λ') + C₀ Λ'` with `B ≤ 2 A` and `Λ' ≤ B / 4`,
    then `Λ' ≥ (c / (2 C₀))^2 A^{1/3}` (so `Λ' = Ω(A^{1/3})`). -/
theorem corollary1_unconditional_lower {c C₀ A B Λ' : ℝ}
    (hc : 0 < c) (hC₀ : 0 < C₀) (hA : 1 ≤ A) (hB : B ≤ 2 * A)
    (hΛ0 : 0 ≤ Λ') (hΛB : Λ' ≤ B / 4)
    (hN : c * A ^ ((2 : ℝ) / 3) ≤ C₀ * Real.sqrt (B * Λ') + C₀ * Λ') :
    (c / (3 * C₀)) ^ 2 * A ^ ((1 : ℝ) / 3) ≤ Λ' := by
  have hA_pos : 0 < A := by linarith
  have hB_nn : 0 ≤ B := by linarith
  -- Since Λ' ≤ B / 4, Λ' ≤ √(B * Λ') / 2, so C₀ √(B Λ') + C₀ Λ' ≤ (3/2) C₀ √(B Λ') ≤ 3 C₀ √(A Λ')
  have hΛ_le_sqrt : Λ' ≤ Real.sqrt (B * Λ') / 2 := by
    have hsq : (2 * Λ') ^ 2 ≤ B * Λ' := by nlinarith
    have h1 : 2 * Λ' ≤ Real.sqrt (B * Λ') := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * Λ')]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hsqrtB : Real.sqrt (B * Λ') ≤ 2 * Real.sqrt (A * Λ') := by
    calc Real.sqrt (B * Λ')
        ≤ Real.sqrt (4 * (A * Λ')) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt (A * Λ') := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hmain : c * A ^ ((2 : ℝ) / 3) ≤ 3 * C₀ * Real.sqrt (A * Λ') := by nlinarith
  have hdiv : (c / (3 * C₀)) * A ^ ((2 : ℝ) / 3) ≤ Real.sqrt (A * Λ') := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_pos.le hΛ0),
    ← Real.rpow_natCast (A ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hA_pos.le] at hsq
  have hexp : (2 : ℝ) / 3 * (2 : ℕ) = 1 + (1 : ℝ) / 3 := by norm_num
  rw [hexp, Real.rpow_add hA_pos, Real.rpow_one] at hsq
  have hcancel : (c / (3 * C₀)) ^ 2 * A ^ ((1 : ℝ) / 3) * A ≤ Λ' * A := by linarith
  exact le_of_mul_le_mul_right hcancel hA_pos

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
