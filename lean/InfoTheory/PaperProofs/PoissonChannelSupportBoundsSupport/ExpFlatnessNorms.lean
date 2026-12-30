/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessEnergy

/-!
# Theorem 2 (Part 3): Exact Pointwise Conjugation & Plancherel Norm Comparison

Formalizes eqs. (14) and (19) of `paper/poisson-channel-support-bounds/main.tex`:
1. Exact pointwise conjugation `W_-(y) = A(y) (T_{α_-} ν_θ)(y - k)` and
   `W_+(y) = A(y) (T_{α_+} ν_θ)(y + k)` on `0.01 B ≤ y ≤ 4 B` (`WMinus_WPlus_eq_conj`).
2. Elementary tail bounds on `y < 0.01 B` and `y > 4 B` for `W_±`.
3. Plancherel norm comparison (`WMinus_norm_sq_le`, `WPlus_norm_sq_le`):
   `‖W_±‖_{ℓ²}² ≤ (5/4) √(4π) ‖F_0‖_{L²}² + C₂ B⁵`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Exact Pointwise Conjugation for `W_±` on `0.01 B ≤ y ≤ 4 B` -/

lemma integral_withDensity_ofReal_mul {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g f : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ᵐ u ∂μ, 0 ≤ g u)
    (hf_meas : Measurable f) :
    ∫ u : ℝ, f u ∂(μ.withDensity (fun u => ENNReal.ofReal (g u))) =
      ∫ u : ℝ, g u * f u ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hg_meas.ennreal_ofReal)]
  · refine integral_congr_ae ?_
    filter_upwards [hg_nn] with u hu
    rw [ENNReal.toReal_ofReal hu, smul_eq_mul]
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

lemma measurable_poissonPmf (y : ℕ) : Measurable (fun u : ℝ => poissonPmf u y) := by
  unfold poissonPmf; fun_prop

/-- Exact conjugation identity for `W_-(y)` and `W_+(y)` on `0.01 B ≤ y ≤ 4 B` (eq. (14)). -/
theorem WMinus_WPlus_eq_conj (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A)
    {y : ℕ} (hy1 : (1 / 100 : ℝ) * (A + lam₀) ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ 4 * (A + lam₀)) :
    let B := A + lam₀
    let k := gammaWeightK B
    let γ := gammaParam θ B
    let αm := 1 - γ / 2
    let αp := 1 + γ / 2
    let Ay := Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
      (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
      (Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k))
    WMinus hρ opt θ y =
      Ay * (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) (y - k) -
            weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) (y - k)) ∧
    WPlus hρ opt θ y =
      Ay * (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) (y + k) -
            weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) (y + k)) := by
  intro B k γ αm αp Ay
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hθ_pos : 0 < θ := by linarith
  have hratios := gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hy1 hy2
  have hky : k ≤ y := hratios.1.1.le
  have hγ_pos : 0 < γ := hratios.1.2.2.1
  have hγ_lt2 : γ < 2 := by linarith [hratios.1.2.2.2]
  have hmatched : matchedOutputWeight θ B y = gammaOutputWeight (gammaNormC θ B) γ k y := by
    unfold matchedOutputWeight
    rw [if_neg (not_lt.mpr hy1), if_pos hy2]
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hk_pos : 0 < k := by
    have hB13 : (1000 : ℝ) ≤ B ^ (1 / 3 : ℝ) := by
      have h1 : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2; exact h2
    exact Nat.floor_pos.mpr (by linarith)
  have hy_pos : 0 < y := lt_of_lt_of_le hk_pos hky
  have hconj_m : ∀ u : ℝ, 0 ≤ u →
      Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) * poissonPmf u y =
        Ay * Real.sqrt (centralBinomWeight (y - k)) *
          (Real.sqrt (canonGammaInput θ B u) * poissonPmf (αm * u) (y - k)) := by
    intro u hu
    rw [hmatched]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have h0y : poissonPmf 0 y = 0 := by unfold poissonPmf; rw [zero_pow hy_pos.ne']; simp
      have h0c : canonGammaInput θ B 0 = 0 := by
        unfold canonGammaInput gammaInputWeight; rw [zero_pow (by omega)]; simp
      rw [h0y, h0c, Real.sqrt_zero, zero_mul, mul_zero, mul_zero]
    · have hc := (gamma_weight_poisson_conjugation (C_θ := gammaNormC θ B) (γ_θ := γ) (u := u)
        (gammaNormC_pos hB_pos) hγ_pos hγ_lt2 hu_pos hky).1
      dsimp only [canonGammaInput]
      linarith only [hc, show Ay * Real.sqrt (centralBinomWeight (y - k)) *
        (Real.sqrt (gammaInputWeight (gammaNormC θ B) γ k u) * poissonPmf (αm * u) (y - k)) =
        Ay * Real.sqrt (centralBinomWeight (y - k)) * poissonPmf (αm * u) (y - k) *
          Real.sqrt (gammaInputWeight (gammaNormC θ B) γ k u) by ring]
  have hconj_p : ∀ u : ℝ, 0 ≤ u →
      Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) *
          (canonGammaInput θ B u * poissonPmf u y) =
        Ay * Real.sqrt (centralBinomWeight (y + k)) *
          (Real.sqrt (canonGammaInput θ B u) * poissonPmf (αp * u) (y + k)) := by
    intro u hu
    rw [hmatched]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have h0c : canonGammaInput θ B 0 = 0 := by
        unfold canonGammaInput gammaInputWeight; rw [zero_pow (by omega)]; simp
      rw [h0c, Real.sqrt_zero, zero_mul, zero_mul, mul_zero, mul_zero]
    · have hc := (gamma_weight_poisson_conjugation (C_θ := gammaNormC θ B) (γ_θ := γ) (u := u)
        (gammaNormC_pos hB_pos) hγ_pos hγ_lt2 hu_pos hky).2
      dsimp only [canonGammaInput]
      linarith only [hc, show Real.sqrt (centralBinomWeight y / gammaOutputWeight (gammaNormC θ B) γ k y) *
          (gammaInputWeight (gammaNormC θ B) γ k u * poissonPmf u y) =
        Real.sqrt (centralBinomWeight y / gammaOutputWeight (gammaNormC θ B) γ k y) *
          gammaInputWeight (gammaNormC θ B) γ k u * poissonPmf u y by ring,
        show Ay * Real.sqrt (centralBinomWeight (y + k)) *
          (Real.sqrt (gammaInputWeight (gammaNormC θ B) γ k u) * poissonPmf (αp * u) (y + k)) =
        Ay * Real.sqrt (centralBinomWeight (y + k)) * poissonPmf (αp * u) (y + k) *
          Real.sqrt (gammaInputWeight (gammaNormC θ B) γ k u) by ring]
  have hmeas_chi : Measurable (canonGammaInput θ B) := measurable_canonGammaInput θ B
  have hmeas_sqrt : Measurable (fun u => Real.sqrt (canonGammaInput θ B u)) := hmeas_chi.sqrt
  have haux_m : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Iio 0) = 0 →
      Real.sqrt (matchedOutputWeight θ B y * centralBinomWeight y) * (∫ u, poissonPmf u y ∂μ) =
        Ay * weightedPoissonMeasureOp αm (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) (y - k) := by
    intro μ _ hμ
    have hnn : ∀ᵐ u ∂μ, 0 ≤ u := by rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ
    unfold weightedPoissonMeasureOp
    rw [integral_withDensity_ofReal_mul (f := fun u => poissonPmf (αm * u) (y - k)) hmeas_sqrt
      (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      ((measurable_poissonPmf (y - k)).comp (measurable_const.mul measurable_id))]
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (hnn.mono fun u hu => hconj_m u hu)
  have haux_p : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Iio 0) = 0 →
      Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) *
          (∫ u, poissonPmf u y ∂(μ.withDensity (fun u => ENNReal.ofReal (canonGammaInput θ B u)))) =
        Ay * weightedPoissonMeasureOp αp (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) (y + k) := by
    intro μ _ hμ
    have hnn : ∀ᵐ u ∂μ, 0 ≤ u := by rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ
    rw [integral_withDensity_ofReal_mul (f := fun u => poissonPmf u y) hmeas_chi
      (hnn.mono fun u hu => canonGammaInput_nonneg hB_pos hu)
      (measurable_poissonPmf y)]
    unfold weightedPoissonMeasureOp
    rw [integral_withDensity_ofReal_mul (f := fun u => poissonPmf (αp * u) (y + k)) hmeas_sqrt
      (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      ((measurable_poissonPmf (y + k)).comp (measurable_const.mul measurable_id))]
    rw [← integral_const_mul, ← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (hnn.mono fun u hu => hconj_p u hu)
  constructor
  · unfold WMinus rhoBulkHalf rescaledInputHalf
    rw [mul_sub, haux_m _ hμ1, haux_m _ hμ2, ← mul_sub]
  · unfold WPlus rhoBulkFull rescaledInputFull rhoBulkHalf rescaledInputHalf
    rw [mul_sub, haux_p _ hμ1, haux_p _ hμ2, ← mul_sub]

/-! ## 2. Elementary Bounds on `gammaWeightH θ θ` and Boundary Tails -/

/-- For `θ ∈ [1/4, 3/4]`, `gammaWeightH θ θ ≤ 5 / 4`. -/
lemma gammaWeightH_diag_le {θ : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) :
    gammaWeightH θ θ ≤ 5 / 4 := by
  unfold gammaWeightH
  have hθ_pos : 0 < θ := by linarith
  set t : ℝ := 4 * θ
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have ht3 : t ≤ 3 := by dsimp [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hlogt : Real.log t ≤ (7 / 2 : ℝ) * (1 - 1 / t) := by
    have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt ht_pos.le]; ring
    have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
    have hrt_ge1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
    have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hdiff : 2 * (Real.sqrt t - 1) ≤ (7 / 2 : ℝ) * (1 - 1 / t) := by
      have hfactor : (7 / 2 : ℝ) * (1 - 1 / t) - 2 * (Real.sqrt t - 1) =
          (Real.sqrt t - 1) * (7 * Real.sqrt t + 7 - 4 * t) / (2 * t) := by
        field_simp; nlinarith [hrt_sq]
      rw [← sub_nonneg, hfactor]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hsplit : Real.log (θ / (7 / 8 : ℝ)) + (7 / 8 - θ) / θ =
      Real.log (2 / 7 : ℝ) + 5 / 2 + (Real.log t - (7 / 2 : ℝ) * (1 - 1 / t)) := by
    have hrat : θ / (7 / 8 : ℝ) = (2 / 7 : ℝ) * t := by dsimp [t]; ring
    rw [hrat, Real.log_mul (by positivity) ht_pos.ne']
    dsimp [t]; field_simp; ring
  have hlog27 : Real.log (2 / 7 : ℝ) ≤ -(5 / 4 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
    have he := Real.exp_one_lt_d9
    have he5 : Real.exp 5 < (7 / 2 : ℝ) ^ 4 := by
      have h1 : Real.exp 1 < 2.7183 := by linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
    by_contra hlt; push_neg at hlt
    have h4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
  linarith

/-- Stirling-style lower bound `y! ≥ (y / e)^y` for all `y : ℕ`. -/
lemma nat_factorial_ge_div_exp_pow (y : ℕ) : ((y : ℝ) / Real.exp 1) ^ y ≤ (y.factorial : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy
  · simp
  · have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ y by positivity) (y + 1)
    have hterm : (y : ℝ) ^ y / (y.factorial : ℝ) ≤ ∑ i ∈ Finset.range (y + 1), (y : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (y : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self y))
    have hle : (y : ℝ) ^ y / (y.factorial : ℝ) ≤ Real.exp (y : ℝ) := hterm.trans hsum
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos y))] at hle
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    linarith

/-- On `y < 0.01 B`, `p_u(y) * χ_θ(u) ≤ 1` for all `u ≥ 0`, `θ ∈ [1/4, 3/4]`, `B ≥ 10^9`. -/
lemma poissonPmf_mul_canonGammaInput_le_one_of_lt {θ B u : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ B) (hu : 0 ≤ u) {y : ℕ} (hy : (y : ℝ) < (1 / 100 : ℝ) * B) :
    poissonPmf u y * canonGammaInput θ B u ≤ 1 := by
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hk_pos : 0 < gammaWeightK B := by
      have hB13 : (1000 : ℝ) ≤ B ^ (1 / 3 : ℝ) := by
        have h1 : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2; exact h2
      exact Nat.floor_pos.mpr (by linarith)
    unfold canonGammaInput gammaInputWeight
    rw [zero_pow (by omega)]; simp
  · by_cases hu_small : u ≤ (2 / 100 : ℝ) * B
    · have hH_neg : gammaWeightH θ (u / B) ≤ 0 := by
        unfold gammaWeightH
        have hlog : Real.log (u / B / (7 / 8 : ℝ)) ≤ Real.log (2 / 100 / (7 / 8 : ℝ)) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ((div_le_iff₀ hB_pos).mpr hu_small) (by norm_num))
        have hlin : (7 / 8 - u / B) / θ ≤ 7 / 2 := by
          have h1 : (7 / 8 - u / B) / θ ≤ (7 / 8 : ℝ) / θ :=
            div_le_div_of_nonneg_right (by linarith [div_pos hu_pos hB_pos]) hθ_pos.le
          have h2 : (7 / 8 : ℝ) / θ ≤ (7 / 8 : ℝ) / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hθ1
          linarith
        have hlog_ub : Real.log (2 / 100 / (7 / 8 : ℝ)) ≤ -(7 / 2 : ℝ) := by
          rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)]
          have he := Real.exp_one_lt_d9
          have he7 : Real.exp 7 < (175 / 4 : ℝ) ^ 2 := by
            have h1 : Real.exp 1 < 2.7183 := by linarith
            have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 7 ≠ 0)
            rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
          by_contra hlt; push_neg at hlt
          have h2 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
        linarith
      rw [canonGammaInput_eq_exp_H hθ_pos hB_pos hu_pos]
      have hchi_le1 : Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ (u / B)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hH_neg)
      calc poissonPmf u y * Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ (u / B))
          ≤ 1 * 1 := mul_le_mul (poissonPmf_le_one hu y) hchi_le1 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    · push Not at hu_small
      have hpmf : poissonPmf u y ≤ Real.exp (-(2 / 25 : ℝ) * u) := by
        rcases Nat.eq_zero_or_pos y with rfl | hy_pos
        · unfold poissonPmf; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          exact Real.exp_le_exp.mpr (by linarith)
        · have hfac := nat_factorial_ge_div_exp_pow y
          have hy_rpos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
          have h1 : poissonPmf u y ≤ Real.exp (-u) * (u * Real.exp 1 / (y : ℝ)) ^ y := by
            unfold poissonPmf
            rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos y))]
            calc u ^ y = (u * Real.exp 1 / (y : ℝ)) ^ y * ((y : ℝ) / Real.exp 1) ^ y := by
                  rw [← mul_pow]; congr 1; field_simp [Real.exp_ne_zero]
              _ ≤ (u * Real.exp 1 / (y : ℝ)) ^ y * (y.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_left hfac (by positivity)
          have h2 : (u * Real.exp 1 / (y : ℝ)) ^ y = Real.exp ((y : ℝ) * (1 + Real.log (u / (y : ℝ)))) := by
            rw [← Real.exp_log (by positivity : 0 < (u * Real.exp 1 / (y : ℝ)) ^ y),
              Real.log_pow, show u * Real.exp 1 / (y : ℝ) = (u / (y : ℝ)) * Real.exp 1 by ring,
              Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
            congr 1; ring
          rw [h2, ← Real.exp_add] at h1
          refine h1.trans (Real.exp_le_exp.mpr ?_)
          set x : ℝ := u / (y : ℝ)
          have hx2 : 2 < x := by dsimp [x]; rw [lt_div_iff₀ hy_rpos]; linarith
          have hx_pos : 0 < x := by linarith
          have hlogx : Real.log x ≤ 2 * (Real.sqrt x - 1) := by
            rw [show Real.log x = 2 * Real.log (Real.sqrt x) by rw [Real.log_sqrt hx_pos.le]; ring]
            linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]
          have hrt2 : Real.sqrt 2 < Real.sqrt x := Real.sqrt_lt_sqrt (by norm_num) hx2
          have hrt_le : (2 * Real.sqrt x - 1) / x ≤ 23 / 25 := by
            rw [div_le_iff₀ hx_pos]
            have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
            have hrt_gt : (7 / 5 : ℝ) < Real.sqrt x := by
              have h1 : (7 / 5 : ℝ) ^ 2 < 2 := by norm_num
              have h2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
                exact Real.sqrt_lt_sqrt (by positivity) h1
              linarith
            nlinarith [sq_nonneg (Real.sqrt x - 25 / 23)]
          have hyx : (y : ℝ) * x = u := mul_div_cancel₀ u hy_rpos.ne'
          have hmul : (y : ℝ) * (1 + Real.log x) ≤ (23 / 25 : ℝ) * u := by
            calc (y : ℝ) * (1 + Real.log x)
                ≤ (y : ℝ) * (2 * Real.sqrt x - 1) := mul_le_mul_of_nonneg_left (by linarith) hy_rpos.le
              _ = u * ((2 * Real.sqrt x - 1) / x) := by rw [← hyx]; field_simp
              _ ≤ u * (23 / 25 : ℝ) := mul_le_mul_of_nonneg_left hrt_le hu_pos.le
              _ = (23 / 25 : ℝ) * u := by ring
          linarith
      have hchi : canonGammaInput θ B u ≤ Real.exp (2 * (gammaWeightK B : ℝ) * (5 / 4 : ℝ)) :=
        (canonGammaInput_le_exp_diag hθ_pos hB_pos hu).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (gammaWeightH_diag_le hθ1 hθ2) (by positivity)))
      have hk_le : (gammaWeightK B : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) :=
        Nat.floor_le (by positivity)
      have hB13_le : B ^ (1 / 3 : ℝ) ≤ B / 1000000 := by
        have h1 : (1000000 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
          have ha : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
          have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 2 / 3 by norm_num)
          rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at hb
          norm_num at hb ⊢; linarith
        rw [le_div_iff₀ (by positivity)]
        calc B ^ (1 / 3 : ℝ) * 1000000 ≤ B ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = B ^ ((1 / 3 : ℝ) + 2 / 3) := (Real.rpow_add hB_pos _ _).symm
          _ = B := by norm_num
      calc poissonPmf u y * canonGammaInput θ B u
          ≤ Real.exp (-(2 / 25 : ℝ) * u) * Real.exp (2 * (gammaWeightK B : ℝ) * (5 / 4 : ℝ)) :=
            mul_le_mul hpmf hchi (canonGammaInput_nonneg hB_pos hu) (Real.exp_pos _).le
        _ = Real.exp (-(2 / 25 : ℝ) * u + 2 * (gammaWeightK B : ℝ) * (5 / 4 : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero

/-- On `y > 4 B` and `0 ≤ u ≤ B`, the Poisson PMF decays like `exp(-y / 3)`. -/
lemma poissonPmf_hi_tail_le {B u : ℝ} (hB : 0 < B) (hu0 : 0 ≤ u) (huB : u ≤ B)
    {y : ℕ} (hy : 4 * B < (y : ℝ)) :
    poissonPmf u y ≤ Real.exp (-(y : ℝ) / 3) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hfac := nat_factorial_ge_div_exp_pow y
  have h1 : poissonPmf u y ≤ (u * Real.exp 1 / (y : ℝ)) ^ y := by
    unfold poissonPmf
    rw [mul_div_assoc]
    calc Real.exp (-u) * (u ^ y / (y.factorial : ℝ))
        ≤ 1 * (u ^ y / (y.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
      _ = u ^ y / (y.factorial : ℝ) := one_mul _
      _ ≤ (u * Real.exp 1 / (y : ℝ)) ^ y := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos y))]
          calc u ^ y = (u * Real.exp 1 / (y : ℝ)) ^ y * ((y : ℝ) / Real.exp 1) ^ y := by
                rw [← mul_pow]; congr 1; field_simp [Real.exp_ne_zero]
            _ ≤ (u * Real.exp 1 / (y : ℝ)) ^ y * (y.factorial : ℝ) :=
                mul_le_mul_of_nonneg_left hfac (by positivity)
  have hrat : u * Real.exp 1 / (y : ℝ) ≤ Real.exp 1 / 4 := by
    rw [div_le_div_iff₀ hy_pos (by norm_num)]; nlinarith [Real.exp_pos 1]
  have he4 : Real.exp 1 / 4 ≤ Real.exp (-(1 / 3 : ℝ)) := by
    rw [div_le_iff₀ (by norm_num), Real.exp_neg]
    have hstep : Real.exp (4 / 3 : ℝ) ≤ 4 := by
      have he := Real.exp_one_lt_d9
      have he4' : Real.exp 4 < 64 := by
        have h1 : Real.exp 1 < 2.72 := by linarith
        have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
        rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
      by_contra hlt; push_neg at hlt
      have h3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-(1 / 3 : ℝ))).le
    rw [← Real.exp_add] at hmul
    have h1 : -(1 / 3 : ℝ) + 4 / 3 = 1 := by norm_num
    rw [h1, Real.exp_neg] at hmul
    linarith
  calc poissonPmf u y ≤ (u * Real.exp 1 / (y : ℝ)) ^ y := h1
    _ ≤ (Real.exp 1 / 4) ^ y := pow_le_pow_left₀ (by positivity) hrat y
    _ ≤ (Real.exp (-(1 / 3 : ℝ))) ^ y := pow_le_pow_left₀ (by positivity) he4 y
    _ = Real.exp (-(y : ℝ) / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma centralBinomWeight_le_succ (y : ℕ) : centralBinomWeight y ≤ (y : ℝ) + 1 := by
  induction y with
  | zero => simp [centralBinomWeight]
  | succ n ih =>
    rw [centralBinomWeight_succ]
    have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    calc centralBinomWeight n * (2 * (n : ℝ) + 2)
        ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ (((n + 1 : ℕ) : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- On `y > 4 B` and `0 ≤ u ≤ B`, the weighted high-tail term for `W_+` decays like `exp(-y / 10)`. -/
lemma sqrt_ratio_mul_poissonPmf_hi_tail {θ B u : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ B) (hu0 : 0 ≤ u) (huB : u ≤ B) {y : ℕ} (hy : 4 * B < (y : ℝ)) :
    Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) *
        (poissonPmf u y * canonGammaInput θ B u) ≤ Real.exp (-(y : ℝ) / 10) := by
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hmatched : matchedOutputWeight θ B y = Real.exp (-(y : ℝ) / 4) := by
    unfold matchedOutputWeight
    rw [if_neg (by linarith), if_neg (not_le.mpr hy)]
  have hw_le : Real.sqrt (centralBinomWeight y) ≤ Real.exp ((y : ℝ) / 20) := by
    have hw : centralBinomWeight y ≤ 2 * (y : ℝ) := by
      have h1 := centralBinomWeight_le_succ y; linarith
    have hrt : Real.sqrt (centralBinomWeight y) ≤ 2 * (y : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hw
      have hy1 : (1 : ℝ) ≤ 2 * (y : ℝ) := by linarith
      exact h1.trans (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    have hexp : 2 * (y : ℝ) ≤ Real.exp ((y : ℝ) / 20) := by
      -- `exp(t) ≥ t^2 / 2` for `t = y / 20 ≥ 2 * 10^8`!
      have ht : 200 ≤ (y : ℝ) / 20 := by linarith
      have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (y : ℝ) / 20 by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      nlinarith
    exact hrt.trans hexp
  have hchi : canonGammaInput θ B u ≤ Real.exp ((y : ℝ) / 20) := by
    have h1 : canonGammaInput θ B u ≤ Real.exp (2 * (gammaWeightK B : ℝ) * (5 / 4 : ℝ)) :=
      (canonGammaInput_le_exp_diag hθ_pos hB_pos hu0).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (gammaWeightH_diag_le hθ1 hθ2) (by positivity)))
    have hk_le : (gammaWeightK B : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hB13 : B ^ (1 / 3 : ℝ) ≤ B := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ B) (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hpmf := poissonPmf_hi_tail_le hB_pos hu0 huB hy
  rw [hmatched, Real.sqrt_div (centralBinomWeight_pos y).le, Real.sqrt_eq_rpow (Real.exp _),
    ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
  calc Real.sqrt (centralBinomWeight y) * Real.exp (-(-(y : ℝ) / 4 * (1 / 2 : ℝ))) *
          (poissonPmf u y * canonGammaInput θ B u)
      ≤ Real.exp ((y : ℝ) / 20) * Real.exp ((y : ℝ) / 8) *
          (Real.exp (-(y : ℝ) / 3) * Real.exp ((y : ℝ) / 20)) := by
        have heq : -(-(y : ℝ) / 4 * (1 / 2 : ℝ)) = (y : ℝ) / 8 := by ring
        rw [heq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le)
          (mul_le_mul hpmf hchi (canonGammaInput_nonneg hB_pos hu0) (Real.exp_pos _).le)
          (mul_nonneg (poissonPmf_nonneg hu0 y) (canonGammaInput_nonneg hB_pos hu0))
          (by positivity)
    _ = Real.exp ((y : ℝ) / 20 + (y : ℝ) / 8 + (-(y : ℝ) / 3) + (y : ℝ) / 20) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(y : ℝ) / 10) := Real.exp_le_exp.mpr (by linarith)

/-! ## 3. Total Mass Bounds for `rhoBulk` and `opt.rescaledInput` -/

/-- Total mass of `rhoBulk hρ lam₀ B` is at most `240 * √B` for `B ≥ 1`. -/
lemma rhoBulk_univ_le (hρ : DigammaInfDivInput) {lam₀ B : ℝ} (hlam : 0 ≤ lam₀) (hB : 1 ≤ B) :
    (rhoBulk hρ lam₀ B univ).toReal ≤ 240 * Real.sqrt B := by
  set N : ℕ := Nat.ceil (2 * Real.sqrt B)
  have hsub : Icc lam₀ B ⊆ ⋃ j ∈ Finset.range (N + 1), unitCell j := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hlam hu.1
    set j : ℕ := Nat.floor (2 * Real.sqrt u)
    have hj_lt : j < N + 1 := by
      have h1 : (j : ℝ) ≤ 2 * Real.sqrt u := Nat.floor_le (by positivity)
      have h2 : 2 * Real.sqrt u ≤ 2 * Real.sqrt B := by gcongr; exact hu.2
      have h3 : (j : ℝ) ≤ (N : ℝ) := h1.trans (h2.trans (Nat.le_ceil _))
      have h4 : j ≤ N := by exact_mod_cast h3
      omega
    refine Set.mem_biUnion (Finset.mem_range.mpr hj_lt) ⟨hu0, ?_, ?_⟩
    · exact Nat.floor_le (by positivity)
    · exact Nat.lt_floor_add_one (2 * Real.sqrt u)
  have hmeas : rhoBulk hρ lam₀ B univ ≤ ENNReal.ofReal (Real.exp 4 * ((N + 1 : ℕ) : ℝ)) := by
    rw [rhoBulk, Measure.restrict_apply_univ]
    calc digammaMeasure hρ (Icc lam₀ B)
        ≤ digammaMeasure hρ (⋃ j ∈ Finset.range (N + 1), unitCell j) :=
          measure_mono hsub
      _ ≤ ∑ j ∈ Finset.range (N + 1), digammaMeasure hρ (unitCell j) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp 4) :=
          Finset.sum_le_sum fun j _ => digammaMeasure_unitCell_le hρ j
      _ = ENNReal.ofReal (Real.exp 4 * ((N + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
            ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast]
  have htoReal : (rhoBulk hρ lam₀ B univ).toReal ≤ Real.exp 4 * ((N + 1 : ℕ) : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hN_le : (N : ℝ) ≤ 2 * Real.sqrt B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hrt_ge1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have he4 : Real.exp 4 ≤ 60 := by
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 < 2.72 := by linarith
    have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
  push_cast at htoReal
  nlinarith [Real.exp_pos 4]

/-- Total mass of `opt.rescaledInput` is at most `12 * √(A + lam₀)` for `A + lam₀ ≥ 1`. -/
lemma rescaledInput_univ_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB1 : 1 ≤ A + lam₀)
    (opt : ShamaiOptimizer lam₀ A) :
    (opt.rescaledInput univ).toReal ≤ 12 * Real.sqrt (A + lam₀) := by
  set B : ℝ := A + lam₀
  have hmass : opt.rescaledInput univ = ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A)) := by
    unfold ShamaiOptimizer.rescaledInput
    have hsum : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀)) univ =
        ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * ∑ i ∈ s, opt.w.pmf i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, Finset.sum_insert ha,
          Measure.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one, mul_add,
          ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg a))
            (mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => opt.w.nonneg i))]
    rw [hsum Finset.univ, opt.w.sum_one, mul_one]
  rw [hmass, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  set N : ℕ := Nat.ceil (2 * Real.sqrt B)
  have hcover : ∀ i : Fin opt.k, ∃ j ∈ Finset.range (N + 1), opt.pts i + lam₀ ∈ unitCell j := by
    intro i
    have hu0 : 0 ≤ opt.pts i + lam₀ := add_nonneg (opt.pts_mem i).1 hlam
    have huB : opt.pts i + lam₀ ≤ B := by dsimp [B]; linarith [(opt.pts_mem i).2]
    set j : ℕ := Nat.floor (2 * Real.sqrt (opt.pts i + lam₀))
    have hj_lt : j < N + 1 := by
      have h1 : (j : ℝ) ≤ 2 * Real.sqrt (opt.pts i + lam₀) := Nat.floor_le (by positivity)
      have h2 : 2 * Real.sqrt (opt.pts i + lam₀) ≤ 2 * Real.sqrt B := by gcongr
      have h3 : (j : ℝ) ≤ (N : ℝ) := h1.trans (h2.trans (Nat.le_ceil _))
      have h4 : j ≤ N := by exact_mod_cast h3
      omega
    refine ⟨j, Finset.mem_range.mpr hj_lt, hu0, ?_, ?_⟩
    · exact Nat.floor_le (by positivity)
    · exact Nat.lt_floor_add_one _
  have hsum_one : (1 : ℝ) ≤ ∑ j ∈ Finset.range (N + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j), opt.w.pmf i := by
    calc (1 : ℝ) = ∑ i : Fin opt.k, opt.w.pmf i := opt.w.sum_one.symm
      _ ≤ ∑ i : Fin opt.k, ∑ j ∈ Finset.range (N + 1),
            if opt.pts i + lam₀ ∈ unitCell j then opt.w.pmf i else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨j, hj, hmem⟩ := hcover i
          have hsingle := Finset.single_le_sum
            (f := fun j : ℕ => if opt.pts i + lam₀ ∈ unitCell j then opt.w.pmf i else 0)
            (fun j _ => by split_ifs <;> [exact opt.w.nonneg i; exact le_rfl]) hj
          rwa [if_pos hmem] at hsingle
      _ = ∑ j ∈ Finset.range (N + 1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j), opt.w.pmf i := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter]
  have hmul : Real.exp (dtpcCapNats lam₀ A A) ≤ ((N + 1 : ℕ) : ℝ) * Real.exp 1 := by
    calc Real.exp (dtpcCapNats lam₀ A A)
        ≤ Real.exp (dtpcCapNats lam₀ A A) * ∑ j ∈ Finset.range (N + 1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j), opt.w.pmf i :=
          le_mul_of_one_le_right (Real.exp_pos _).le hsum_one
      _ = ∑ j ∈ Finset.range (N + 1), Real.exp (dtpcCapNats lam₀ A A) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j), opt.w.pmf i :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _j ∈ Finset.range (N + 1), Real.exp 1 :=
          Finset.sum_le_sum fun j _ => opt.rootCellMass_le hlam hA j
      _ = ((N + 1 : ℕ) : ℝ) * Real.exp 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hN_le : (N : ℝ) ≤ 2 * Real.sqrt B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hrt_ge1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  push_cast at hmul
  nlinarith [Real.exp_pos 1]

/-! ## 4. Plancherel Norm Comparison for `W_-` and `W_+` (eq. (19)) -/

set_option maxHeartbeats 600000 in
/-- Plancherel norm comparison for `W_-`:
    `‖W_-‖_{ℓ²}² ≤ (5/4) √(4π) ‖F_0‖_{L²}² + C₂ B⁵`. -/
theorem WMinus_norm_sq_le (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    let F0_sq := ∫ x : ℝ,
      (evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
       evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x) ^ 2
    Summable (fun y : ℕ => WMinus hρ opt θ y ^ 2) ∧
    (∑' y : ℕ, WMinus hρ opt θ y ^ 2) ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq + 2000 * B ^ (5 : ℕ) := by
  intro B F0_sq
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by linarith
  have hθ_pos : 0 < θ := by linarith
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  haveI : IsFiniteMeasure (rhoBulkHalf hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
      (hnn1.mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag hθ_pos hB_pos hu))
  haveI : IsFiniteMeasure (rescaledInputHalf opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
      (hnn2.mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag hθ_pos hB_pos hu))
  have hν1 : rhoBulkHalf hρ lam₀ B θ (Iio 0) = 0 := withDensity_Iio_zero hμ1 _
  have hν2 : rescaledInputHalf opt θ (Iio 0) = 0 := withDensity_Iio_zero hμ2 _
  -- Total mass bound `M_tot := (rhoBulk univ).toReal + (rescaledInput univ).toReal ≤ 260 * B`:
  have hM_tot : (rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal ≤ 260 * B := by
    have h1 := rhoBulk_univ_le hρ hlam hB1
    have h2 := rescaledInput_univ_le hlam hA hB1 opt
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    nlinarith
  -- Support of `rhoBulk` and `opt.rescaledInput` lies in `[0, B]`:
  have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
    have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
      rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ hu => hu
    exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
  have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
    rw [ae_iff]
    have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} :=
      (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
    unfold ShamaiOptimizer.rescaledInput
    have haux : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
          {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hmeas_set]
        have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
          simp only [Set.mem_setOf_eq, not_not]
          exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
        rw [Set.indicator_of_notMem hmem, mul_zero]
    exact haux Finset.univ
  -- High-tail bound for `y > 4 B`: `WMinus y ^ 2 ≤ (250 B)^2 * exp(-y / 2)`!
  set N4 : ℕ := Nat.floor (4 * B) + 1
  have hhi_bound : ∀ y : ℕ, N4 ≤ y → WMinus hρ opt θ y ^ 2 ≤ (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 2) := by
    intro y hyN
    have hy4 : 4 * B < (y : ℝ) := by
      have h1 : 4 * B < (N4 : ℝ) := by push_cast [N4]; exact Nat.lt_floor_add_one (4 * B)
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hyN)
    have hmatched : matchedOutputWeight θ B y = Real.exp (-(y : ℝ) / 4) := by
      unfold matchedOutputWeight; rw [if_neg (by linarith), if_neg (not_le.mpr hy4)]
    have hint1 : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)| ≤ (rhoBulk hρ lam₀ B univ).toReal * Real.exp (-(y : ℝ) / 3) := by
      calc |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)|
          ≤ ∫ u, |poissonPmf u y| ∂(rhoBulk hρ lam₀ B) := abs_integral_le_integral_abs
        _ ≤ ∫ _u, Real.exp (-(y : ℝ) / 3) ∂(rhoBulk hρ lam₀ B) := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                (hnn1.mono fun u hu => by
                  simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]
                  exact poissonPmf_le_one hu y)
            · exact hae_leB1.mono fun u hu => by
                dsimp only
                rw [abs_of_nonneg (poissonPmf_nonneg hu.1 y)]
                exact poissonPmf_hi_tail_le hB_pos hu.1 hu.2 hy4
        _ = (rhoBulk hρ lam₀ B univ).toReal * Real.exp (-(y : ℝ) / 3) := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
    have hint2 : |∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ (opt.rescaledInput univ).toReal * Real.exp (-(y : ℝ) / 3) := by
      calc |∫ u, poissonPmf u y ∂opt.rescaledInput|
          ≤ ∫ u, |poissonPmf u y| ∂opt.rescaledInput := abs_integral_le_integral_abs
        _ ≤ ∫ _u, Real.exp (-(y : ℝ) / 3) ∂opt.rescaledInput := by
            refine integral_mono_ae ?_ (integrable_const _) ?_
            · refine Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                (hnn2.mono fun u hu => by
                  simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]
                  exact poissonPmf_le_one hu y)
            · exact hae_leB2.mono fun u hu => by
                dsimp only
                rw [abs_of_nonneg (poissonPmf_nonneg hu.1 y)]
                exact poissonPmf_hi_tail_le hB_pos hu.1 hu.2 hy4
        _ = (opt.rescaledInput univ).toReal * Real.exp (-(y : ℝ) / 3) := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
    have hdiff : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput| ≤
        260 * B * Real.exp (-(y : ℝ) / 3) := by
      have htri := abs_sub (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)) (∫ u, poissonPmf u y ∂opt.rescaledInput)
      nlinarith [Real.exp_pos (-(y : ℝ) / 3)]
    have hw_le : matchedOutputWeight θ B y * centralBinomWeight y ≤ Real.exp ((y : ℝ) / 6) := by
      rw [hmatched]
      have hw : centralBinomWeight y ≤ 2 * (y : ℝ) := by
        have h1 := centralBinomWeight_le_succ y; linarith
      have h2y : 2 * (y : ℝ) ≤ Real.exp ((y : ℝ) / 4) := by
        have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (y : ℝ) / 4 by linarith) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        nlinarith
      calc Real.exp (-(y : ℝ) / 4) * centralBinomWeight y
          ≤ Real.exp (-(y : ℝ) / 4) * Real.exp ((y : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (hw.trans h2y) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp ((y : ℝ) / 6) := Real.one_le_exp (by linarith)
    unfold WMinus
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (matchedOutputWeight_pos hθ1 hθ2 hB y).le (centralBinomWeight_pos y).le)]
    have hsq : (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤
        (260 * B * Real.exp (-(y : ℝ) / 3)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    calc matchedOutputWeight θ B y * centralBinomWeight y *
            (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2
        ≤ Real.exp ((y : ℝ) / 6) * (260 * B * Real.exp (-(y : ℝ) / 3)) ^ 2 :=
          mul_le_mul hw_le hsq (sq_nonneg _) (Real.exp_pos _).le
      _ = (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast
          calc Real.exp ((y : ℝ) / 6) * ((260 * B) ^ 2 * Real.exp (2 * (-(y : ℝ) / 3)))
              = (260 * B) ^ 2 * (Real.exp ((y : ℝ) / 6) * Real.exp (2 * (-(y : ℝ) / 3))) := by ring
            _ = (260 * B) ^ 2 * Real.exp ((y : ℝ) / 6 + 2 * (-(y : ℝ) / 3)) := by rw [← Real.exp_add]
            _ = (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 2) := by congr 2; ring
  have hgeom_sum : Summable (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) := by
    have h1 : (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) = (fun y : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ y) := by
      ext y; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsumm : Summable (fun y : ℕ => WMinus hρ opt θ y ^ 2) := by
    rw [← summable_nat_add_iff N4]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => hhi_bound (n + N4) (Nat.le_add_left N4 n))
      ((hgeom_sum.comp_injective (add_left_injective N4)).mul_left ((260 * B) ^ 2))
  refine ⟨hsumm, ?_⟩
  -- Split `∑' y` at `N4`:
  rw [← hsumm.sum_add_tsum_nat_add N4]
  -- Bound the tail `y ≥ N4`:
  have htail_le : (∑' n : ℕ, WMinus hρ opt θ (n + N4) ^ 2) ≤ 3 * (260 * B) ^ 2 := by
    have h1 : (∑' n : ℕ, WMinus hρ opt θ (n + N4) ^ 2) ≤
        ∑' n : ℕ, (260 * B) ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 2) :=
      Summable.tsum_le_tsum (fun n => hhi_bound (n + N4) (Nat.le_add_left N4 n))
        ((summable_nat_add_iff N4).mpr hsumm)
        ((hgeom_sum.comp_injective (add_left_injective N4)).mul_left ((260 * B) ^ 2))
    have h2 : (∑' n : ℕ, Real.exp (-((n + N4 : ℕ) : ℝ) / 2)) ≤ ∑' y : ℕ, Real.exp (-(y : ℝ) / 2) :=
      Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N4]))
        (hgeom_sum.comp_injective (add_left_injective N4)) hgeom_sum
    have h3 : (∑' y : ℕ, Real.exp (-(y : ℝ) / 2)) ≤ 3 := by
      have hEq : (fun y : ℕ => Real.exp (-(y : ℝ) / 2)) = (fun y : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ y) := by
        ext y; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hEq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
      have hlt : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have he := Real.exp_one_gt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      have : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
      linarith
    rw [tsum_mul_left] at h1
    nlinarith [sq_nonneg (260 * B)]
  -- Split `Finset.range N4` into `y < 0.01 B` (low) and `0.01 B ≤ y ≤ 4 B` (mid):
  have hsplit : ∑ y ∈ Finset.range N4, WMinus hρ opt θ y ^ 2 =
      ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WMinus hρ opt θ y ^ 2 +
      ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B), WMinus hρ opt θ y ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N4) (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B) _).symm
  -- Low region `y < 0.01 B`: `matchedOutputWeight = 1`, `w_y ≤ y + 1 ≤ B`, `|∫ p_u d(ρ_B - v_A)| ≤ 260 B`, card ≤ B.
  have hlow_le : ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WMinus hρ opt θ y ^ 2 ≤
      67600 * B ^ (4 : ℕ) := by
    have hterm : ∀ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B),
        WMinus hρ opt θ y ^ 2 ≤ B * (260 * B) ^ 2 := by
      intro y hy
      have hy_lt : (y : ℝ) < (1 / 100 : ℝ) * B := (Finset.mem_filter.mp hy).2
      have hmatched : matchedOutputWeight θ B y = 1 := by unfold matchedOutputWeight; rw [if_pos hy_lt]
      have hw : centralBinomWeight y ≤ B := by
        have h1 := centralBinomWeight_le_succ y; linarith
      have hint1 : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)| ≤ (rhoBulk hρ lam₀ B univ).toReal := by
        calc |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)|
            ≤ ∫ u, |poissonPmf u y| ∂(rhoBulk hρ lam₀ B) := abs_integral_le_integral_abs
          _ ≤ ∫ _u, (1 : ℝ) ∂(rhoBulk hρ lam₀ B) := by
              refine integral_mono_ae ?_ (integrable_const _) (hnn1.mono fun u hu => ?_)
              · exact Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                  (hnn1.mono fun u hu => by simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y)
              · dsimp only; rw [abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y
          _ = (rhoBulk hρ lam₀ B univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
      have hint2 : |∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ (opt.rescaledInput univ).toReal := by
        calc |∫ u, poissonPmf u y ∂opt.rescaledInput|
            ≤ ∫ u, |poissonPmf u y| ∂opt.rescaledInput := abs_integral_le_integral_abs
          _ ≤ ∫ _u, (1 : ℝ) ∂opt.rescaledInput := by
              refine integral_mono_ae ?_ (integrable_const _) (hnn2.mono fun u hu => ?_)
              · exact Integrable.of_bound ((measurable_poissonPmf y).norm.aestronglyMeasurable) 1
                  (hnn2.mono fun u hu => by simp only [Real.norm_eq_abs, abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y)
              · dsimp only; rw [abs_of_nonneg (poissonPmf_nonneg hu y)]; exact poissonPmf_le_one hu y
          _ = (opt.rescaledInput univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
      have hdiff : |∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput| ≤ 260 * B := by
        have := abs_sub (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B)) (∫ u, poissonPmf u y ∂opt.rescaledInput)
        linarith
      unfold WMinus
      rw [hmatched, one_mul, mul_pow, Real.sq_sqrt (centralBinomWeight_pos y).le]
      have hsq : (∫ u, poissonPmf u y ∂(rhoBulk hρ lam₀ B) - ∫ u, poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤ (260 * B) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      exact mul_le_mul hw hsq (sq_nonneg _) hB_pos.le
    have hcard : (((Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B)).card : ℝ) ≤ B := by
      have hsub : (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B) ⊆ Finset.range (Nat.floor B) := by
        intro y hy
        rw [Finset.mem_range]
        have hy_lt : (y : ℝ) < (1 / 100 : ℝ) * B := (Finset.mem_filter.mp hy).2
        have hle : y + 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith)
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hB_pos.le)
    calc ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WMinus hρ opt θ y ^ 2
        ≤ ∑ _y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), B * (260 * B) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B)).card : ℝ) * (B * (260 * B) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * (B * (260 * B) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 67600 * B ^ (4 : ℕ) := by ring
  -- Middle region `0.01 B ≤ y ≤ 4 B`: exact conjugation + Plancherel at `α_- < 1`!
  set k := gammaWeightK B
  set γ := gammaParam θ B
  set αm := 1 - γ / 2
  have hγ_bounds : 0 < γ ∧ γ ≤ 1 / 100 := by
    have hy0 : (1 / 100 : ℝ) * B ≤ (Nat.ceil ((1 / 100 : ℝ) * B) : ℝ) := Nat.le_ceil _
    have hy4 : (Nat.ceil ((1 / 100 : ℝ) * B) : ℝ) ≤ 4 * B := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 / 100 : ℝ) * B by positivity)
      linarith
    have hr := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hy0 hy4).1.2.2
    exact ⟨hr.1, by linarith [hr.2]⟩
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith [hγ_bounds.2]
  have hαm_le1 : αm ≤ 1 := by dsimp [αm]; linarith [hγ_bounds.1]
  have hpl_m := weightedPoissonMeasureDiff_l2_eq_plancherel hαm_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2
  have hpl_1 := weightedPoissonMeasureDiff_l2_eq_plancherel one_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2
  have hg_1 := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2 hν1 hν2
  have hT1_eq_F0 : (∑' m : ℕ, (weightedPoissonMeasureOp 1 (rhoBulkHalf hρ lam₀ B θ) m -
      weightedPoissonMeasureOp 1 (rescaledInputHalf opt θ) m) ^ 2) = Real.sqrt (4 * Real.pi) * F0_sq := by
    dsimp only [F0_sq]
    simpa only [sq] using hg_1.2.2
  have hTm_le_T1 : (∑' m : ℕ, (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) m -
      weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) m) ^ 2) ≤
      (1 / Real.sqrt αm) * (Real.sqrt (4 * Real.pi) * F0_sq) := by
    rw [hpl_m.2.2, ← hT1_eq_F0, hpl_1.2.2]
    have hcoeff : (Real.sqrt (Real.pi * αm))⁻¹ = (1 / Real.sqrt αm) * (Real.sqrt (Real.pi * 1))⁻¹ := by
      rw [mul_one, Real.sqrt_mul Real.pi_pos.le, mul_inv, one_div, mul_comm]
    rw [hcoeff, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    refine integral_mono hpl_m.2.1 hpl_1.2.1 fun ω => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    rw [div_one, neg_div, neg_le_neg_iff, le_div_iff₀ hαm_pos]
    nlinarith [sq_nonneg ω]
  have hmid_le : ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B), WMinus hρ opt θ y ^ 2 ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq := by
    set S_mid := (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B)
    have hA_sq_ub : Real.exp (20 * B ^ (-(1 / 3 : ℝ))) ≤ 11 / 10 := by
      have hB13 : B ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
        have h1 : (1000 : ℝ) ≤ B ^ (1 / 3 : ℝ) := by
          have ha : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
          have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
          rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at hb
          norm_num at hb; exact hb
        rw [Real.rpow_neg hB_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hB_pos _) (by norm_num)]
        linarith
      have harg : 20 * B ^ (-(1 / 3 : ℝ)) ≤ 1 / 50 := by linarith
      calc Real.exp (20 * B ^ (-(1 / 3 : ℝ))) ≤ Real.exp (1 / 50 : ℝ) := Real.exp_le_exp.mpr harg
        _ ≤ (1 - 1 / 50 : ℝ)⁻¹ := by
            have h1 : 1 - 1 / 50 ≤ Real.exp (-(1 / 50 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
            rw [Real.exp_neg] at h1
            exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1
        _ ≤ 11 / 10 := by norm_num
    have hpt : ∀ y ∈ S_mid, WMinus hρ opt θ y ^ 2 ≤
        (11 / 10 : ℝ) * (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) (y - k) -
          weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) (y - k)) ^ 2 := by
      intro y hy
      have hy_range := (Finset.mem_filter.mp hy).1
      have hy1 : (1 / 100 : ℝ) * B ≤ (y : ℝ) := not_lt.mp (Finset.mem_filter.mp hy).2
      have hy2 : (y : ℝ) ≤ 4 * B := by
        have hlt : y ≤ Nat.floor (4 * B) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy_range)
        exact (Nat.cast_le.mpr hlt).trans (Nat.floor_le (by positivity))
      have hconj := (WMinus_WPlus_eq_conj hρ hlam hA hθ1 hθ2 hB opt hy1 hy2).1
      have hA_bd := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hy1 hy2).2.1
      rw [hconj, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnn : 0 ≤ Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
          (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
          (Real.sqrt (αm ^ (y - k) / (1 + γ / 2) ^ (y + k)) / αm ^ (y - k)) := by positivity
      calc (Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
            (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
            (Real.sqrt (αm ^ (y - k) / (1 + γ / 2) ^ (y + k)) / αm ^ (y - k))) ^ 2
          ≤ (Real.exp (10 * B ^ (-(1 / 3 : ℝ)))) ^ 2 := pow_le_pow_left₀ hnn hA_bd.2 2
        _ = Real.exp (20 * B ^ (-(1 / 3 : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ 11 / 10 := hA_sq_ub
    have hinj : Set.InjOn (fun y : ℕ => y - k) (S_mid : Set ℕ) := by
      intro y1 hy1 y2 hy2 heq
      have hky1 : k ≤ y1 := by
        have ha : (1 / 100 : ℝ) * B ≤ (y1 : ℝ) := not_lt.mp (Finset.mem_filter.mp hy1).2
        have hb : (y1 : ℝ) ≤ 4 * B := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy1).1))).trans (Nat.floor_le (by positivity))
        exact (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB ha hb).1.1.le
      have hky2 : k ≤ y2 := by
        have ha : (1 / 100 : ℝ) * B ≤ (y2 : ℝ) := not_lt.mp (Finset.mem_filter.mp hy2).2
        have hb : (y2 : ℝ) ≤ 4 * B := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy2).1))).trans (Nat.floor_le (by positivity))
        exact (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB ha hb).1.1.le
      dsimp only [k] at hky1 hky2 heq; omega
    have hsum_le : ∑ y ∈ S_mid, (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) (y - k) -
          weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) (y - k)) ^ 2 ≤
        ∑' m : ℕ, (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) m -
          weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) m) ^ 2 := by
      rw [← Finset.sum_image (f := fun m : ℕ => (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) m -
          weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) m) ^ 2) hinj]
      exact hpl_m.1.sum_le_tsum (S_mid.image (fun y => y - k)) (fun _ _ => sq_nonneg _)
    have hcoeff_le : (11 / 10 : ℝ) * (1 / Real.sqrt αm) ≤ 5 / 4 := by
      have hrt : (99 / 100 : ℝ) ≤ Real.sqrt αm := by
        rw [Real.le_sqrt (by norm_num) hαm_pos.le]; dsimp [αm]; linarith [hγ_bounds.2]
      rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hαm_pos)]; linarith
    have hF0_nn : 0 ≤ Real.sqrt (4 * Real.pi) * F0_sq :=
      mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    calc ∑ y ∈ S_mid, WMinus hρ opt θ y ^ 2
        ≤ ∑ y ∈ S_mid, (11 / 10 : ℝ) * (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) (y - k) -
            weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) (y - k)) ^ 2 := Finset.sum_le_sum hpt
      _ = (11 / 10 : ℝ) * ∑ y ∈ S_mid, (weightedPoissonMeasureOp αm (rhoBulkHalf hρ lam₀ B θ) (y - k) -
            weightedPoissonMeasureOp αm (rescaledInputHalf opt θ) (y - k)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 / 10 : ℝ) * ((1 / Real.sqrt αm) * (Real.sqrt (4 * Real.pi) * F0_sq)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hTm_le_T1) (by norm_num)
      _ = ((11 / 10 : ℝ) * (1 / Real.sqrt αm)) * (Real.sqrt (4 * Real.pi) * F0_sq) := by ring
      _ ≤ (5 / 4 : ℝ) * (Real.sqrt (4 * Real.pi) * F0_sq) := mul_le_mul_of_nonneg_right hcoeff_le hF0_nn
      _ = (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq := by ring
  have hB2_le : 3 * (260 * B) ^ 2 + 67600 * B ^ (4 : ℕ) ≤ 2000 * B ^ (5 : ℕ) := by
    have hB4 : 67600 * B ^ (4 : ℕ) ≤ B ^ (5 : ℕ) := by
      have h1 : (67600 : ℝ) ≤ B := by linarith
      calc 67600 * B ^ (4 : ℕ) ≤ B * B ^ (4 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B ^ (5 : ℕ) := by ring
    have hB2 : 3 * (260 * B) ^ 2 ≤ B ^ (5 : ℕ) := by
      have h1 : (202800 : ℝ) ≤ B ^ (3 : ℕ) := by
        have ha : (100 : ℝ) ≤ B := by linarith
        have hb := pow_le_pow_left₀ (by norm_num) ha 3
        norm_num at hb ⊢; linarith
      calc 3 * (260 * B) ^ 2 = 202800 * B ^ (2 : ℕ) := by ring
        _ ≤ B ^ (3 : ℕ) * B ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B ^ (5 : ℕ) := by ring
    have hB5 : 0 ≤ B ^ (5 : ℕ) := by positivity
    linarith only [hB4, hB2, hB5]
  linarith [hsplit, hlow_le, hmid_le, htail_le, hB2_le]

set_option maxHeartbeats 600000 in
/-- Plancherel norm comparison for `W_+`:
    `‖W_+‖_{ℓ²}² ≤ (5/4) √(4π) ‖F_0‖_{L²}² + C₂ B⁵`. -/
theorem WPlus_norm_sq_le (hρ : DigammaInfDivInput) {lam₀ A θ : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 9 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    let F0_sq := ∫ x : ℝ,
      (evenGaussConvMeasure 1 (rhoBulkHalf hρ lam₀ B θ) x -
       evenGaussConvMeasure 1 (rescaledInputHalf opt θ) x) ^ 2
    Summable (fun y : ℕ => WPlus hρ opt θ y ^ 2) ∧
    (∑' y : ℕ, WPlus hρ opt θ y ^ 2) ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq + 2000 * B ^ (5 : ℕ) := by
  intro B F0_sq
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by linarith
  have hθ_pos : 0 < θ := by linarith
  haveI : IsFiniteMeasure (rhoBulk hρ lam₀ B) := rhoBulk_isFiniteMeasure hρ hlam (by dsimp [B]; linarith)
  haveI : IsFiniteMeasure opt.rescaledInput := rescaledInput_isFiniteMeasure opt
  have hμ1 : rhoBulk hρ lam₀ B (Iio 0) = 0 := rhoBulk_Iio_zero hρ hlam
  have hμ2 : opt.rescaledInput (Iio 0) = 0 := rescaledInput_Iio_zero hlam opt
  have hnn1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ1
  have hnn2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u := by
    rw [ae_iff]; exact measure_mono_null (fun u hu => by simpa using hu) hμ2
  haveI : IsFiniteMeasure (rhoBulkHalf hρ lam₀ B θ) :=
    withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
      (hnn1.mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag hθ_pos hB_pos hu))
  haveI : IsFiniteMeasure (rescaledInputHalf opt θ) :=
    withDensity_isFiniteMeasure_of_le (Real.sqrt_nonneg _)
      (hnn2.mono fun u hu => Real.sqrt_le_sqrt (canonGammaInput_le_exp_diag hθ_pos hB_pos hu))
  have hν1 : rhoBulkHalf hρ lam₀ B θ (Iio 0) = 0 := withDensity_Iio_zero hμ1 _
  have hν2 : rescaledInputHalf opt θ (Iio 0) = 0 := withDensity_Iio_zero hμ2 _
  have hM_tot : (rhoBulk hρ lam₀ B univ).toReal + (opt.rescaledInput univ).toReal ≤ 260 * B := by
    have h1 := rhoBulk_univ_le hρ hlam hB1
    have h2 := rescaledInput_univ_le hlam hA hB1 opt
    have hrt : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB_pos.le, by nlinarith⟩
    nlinarith
  have hae_leB1 : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), 0 ≤ u ∧ u ≤ B := by
    have hIcc : ∀ᵐ u ∂(rhoBulk hρ lam₀ B), u ∈ Icc lam₀ B := by
      rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun _ hu => hu
    exact hIcc.mono fun u hu => ⟨le_trans hlam hu.1, hu.2⟩
  have hae_leB2 : ∀ᵐ u ∂opt.rescaledInput, 0 ≤ u ∧ u ≤ B := by
    rw [ae_iff]
    have hmeas_set : MeasurableSet {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} :=
      (measurableSet_Icc (a := (0 : ℝ)) (b := B)).compl
    unfold ShamaiOptimizer.rescaledInput
    have haux : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) • Measure.dirac (opt.pts i + lam₀))
          {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)} = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hmeas_set]
        have hmem : ¬ (opt.pts a + lam₀ ∈ {u : ℝ | ¬ (0 ≤ u ∧ u ≤ B)}) := by
          simp only [Set.mem_setOf_eq, not_not]
          exact ⟨add_nonneg (opt.pts_mem a).1 hlam, by dsimp [B]; linarith [(opt.pts_mem a).2]⟩
        rw [Set.indicator_of_notMem hmem, mul_zero]
    exact haux Finset.univ
  have hmeas_chi : Measurable (canonGammaInput θ B) := measurable_canonGammaInput θ B
  set N4 : ℕ := Nat.floor (4 * B) + 1
  -- High-tail bound `y ≥ N4`: `|WPlus y| ≤ 260 B * exp(-y / 10)`!
  have hhi_bound : ∀ y : ℕ, N4 ≤ y → WPlus hρ opt θ y ^ 2 ≤ (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 5) := by
    intro y hyN
    have hy4 : 4 * B < (y : ℝ) := lt_of_lt_of_le (by push_cast [N4]; exact Nat.lt_floor_add_one (4 * B)) (Nat.cast_le.mpr hyN)
    have hcoeff_nn : 0 ≤ Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) := Real.sqrt_nonneg _
    have hrewrite : WPlus hρ opt θ y =
        (∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂(rhoBulk hρ lam₀ B)) -
        (∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂opt.rescaledInput) := by
      unfold WPlus rhoBulkFull rescaledInputFull
      rw [integral_withDensity_ofReal_mul hmeas_chi (hnn1.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y),
        integral_withDensity_ofReal_mul hmeas_chi (hnn2.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y),
        mul_sub, ← integral_const_mul, ← integral_const_mul]
    have hint_le : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u ∧ u ≤ B) →
        |∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂μ| ≤
          (μ univ).toReal * Real.exp (-(y : ℝ) / 10) := by
      intro μ _ hae
      calc |∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂μ|
          ≤ ∫ u, |Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _u, Real.exp (-(y : ℝ) / 10) ∂μ := by
            refine integral_mono_ae ?_ (integrable_const _) (hae.mono fun u hu => ?_)
            · refine Integrable.of_bound ((measurable_const.mul (hmeas_chi.mul (measurable_poissonPmf y))).norm.aestronglyMeasurable)
                (Real.exp (-(y : ℝ) / 10)) (hae.mono fun u hu => ?_)
              simp only [Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg hcoeff_nn (mul_nonneg (canonGammaInput_nonneg hB_pos hu.1) (poissonPmf_nonneg hu.1 y)))]
              rw [mul_comm (canonGammaInput θ B u)]
              exact sqrt_ratio_mul_poissonPmf_hi_tail hθ1 hθ2 hB hu.1 hu.2 hy4
            · dsimp only
              rw [abs_of_nonneg (mul_nonneg hcoeff_nn (mul_nonneg (canonGammaInput_nonneg hB_pos hu.1) (poissonPmf_nonneg hu.1 y))), mul_comm (canonGammaInput θ B u)]
              exact sqrt_ratio_mul_poissonPmf_hi_tail hθ1 hθ2 hB hu.1 hu.2 hy4
        _ = (μ univ).toReal * Real.exp (-(y : ℝ) / 10) := by rw [integral_const, Measure.real_def, smul_eq_mul]
    have hdiff : |WPlus hρ opt θ y| ≤ 260 * B * Real.exp (-(y : ℝ) / 10) := by
      rw [hrewrite]
      have h1 := hint_le (rhoBulk hρ lam₀ B) hae_leB1
      have h2 := hint_le opt.rescaledInput hae_leB2
      have htri := abs_sub
        (∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂(rhoBulk hρ lam₀ B))
        (∫ u, Real.sqrt (centralBinomWeight y / matchedOutputWeight θ B y) * (canonGammaInput θ B u * poissonPmf u y) ∂opt.rescaledInput)
      nlinarith [Real.exp_pos (-(y : ℝ) / 10)]
    calc WPlus hρ opt θ y ^ 2 = |WPlus hρ opt θ y| ^ 2 := (sq_abs _).symm
      _ ≤ (260 * B * Real.exp (-(y : ℝ) / 10)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = (260 * B) ^ 2 * Real.exp (-(y : ℝ) / 5) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hgeom_sum : Summable (fun y : ℕ => Real.exp (-(y : ℝ) / 5)) := by
    have h1 : (fun y : ℕ => Real.exp (-(y : ℝ) / 5)) = (fun y : ℕ => (Real.exp (-(1 / 5 : ℝ))) ^ y) := by
      ext y; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hsumm : Summable (fun y : ℕ => WPlus hρ opt θ y ^ 2) := by
    rw [← summable_nat_add_iff N4]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun n => hhi_bound (n + N4) (Nat.le_add_left N4 n))
      ((hgeom_sum.comp_injective (add_left_injective N4)).mul_left ((260 * B) ^ 2))
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add N4]
  have htail_le : (∑' n : ℕ, WPlus hρ opt θ (n + N4) ^ 2) ≤ 6 * (260 * B) ^ 2 := by
    have h1 : (∑' n : ℕ, WPlus hρ opt θ (n + N4) ^ 2) ≤
        ∑' n : ℕ, (260 * B) ^ 2 * Real.exp (-((n + N4 : ℕ) : ℝ) / 5) :=
      Summable.tsum_le_tsum (fun n => hhi_bound (n + N4) (Nat.le_add_left N4 n))
        ((summable_nat_add_iff N4).mpr hsumm)
        ((hgeom_sum.comp_injective (add_left_injective N4)).mul_left ((260 * B) ^ 2))
    have h2 : (∑' n : ℕ, Real.exp (-((n + N4 : ℕ) : ℝ) / 5)) ≤ ∑' y : ℕ, Real.exp (-(y : ℝ) / 5) :=
      Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N4]))
        (hgeom_sum.comp_injective (add_left_injective N4)) hgeom_sum
    have h3 : (∑' y : ℕ, Real.exp (-(y : ℝ) / 5)) ≤ 6 := by
      have hEq : (fun y : ℕ => Real.exp (-(y : ℝ) / 5)) = (fun y : ℕ => (Real.exp (-(1 / 5 : ℝ))) ^ y) := by
        ext y; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hEq, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))]
      have hlt : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp (1 / 5 : ℝ); linarith
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      have : (6 : ℝ)⁻¹ = 1 / 6 := by norm_num
      linarith
    rw [tsum_mul_left] at h1
    nlinarith [sq_nonneg (260 * B)]
  have hsplit : ∑ y ∈ Finset.range N4, WPlus hρ opt θ y ^ 2 =
      ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WPlus hρ opt θ y ^ 2 +
      ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B), WPlus hρ opt θ y ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N4) (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B) _).symm
  -- Low region `y < 0.01 B`: `p_u(y) χ_θ(u) ≤ 1`, `matchedOutputWeight = 1`, so `WPlus y ^ 2 ≤ B * (260 B)^2`!
  have hlow_le : ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WPlus hρ opt θ y ^ 2 ≤
      67600 * B ^ (4 : ℕ) := by
    have hterm : ∀ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B),
        WPlus hρ opt θ y ^ 2 ≤ B * (260 * B) ^ 2 := by
      intro y hy
      have hy_lt : (y : ℝ) < (1 / 100 : ℝ) * B := (Finset.mem_filter.mp hy).2
      have hmatched : matchedOutputWeight θ B y = 1 := by unfold matchedOutputWeight; rw [if_pos hy_lt]
      have hw : centralBinomWeight y ≤ B := by
        have h1 := centralBinomWeight_le_succ y; linarith
      have hint_le : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u) →
          |∫ u, canonGammaInput θ B u * poissonPmf u y ∂μ| ≤ (μ univ).toReal := by
        intro μ _ hnn
        calc |∫ u, canonGammaInput θ B u * poissonPmf u y ∂μ|
            ≤ ∫ u, |canonGammaInput θ B u * poissonPmf u y| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ _u, (1 : ℝ) ∂μ := by
              refine integral_mono_ae ?_ (integrable_const _) (hnn.mono fun u hu => ?_)
              · refine Integrable.of_bound ((hmeas_chi.mul (measurable_poissonPmf y)).norm.aestronglyMeasurable) 1
                  (hnn.mono fun u hu => by
                    simp only [Real.norm_eq_abs,
                      abs_of_nonneg (mul_nonneg (canonGammaInput_nonneg hB_pos hu) (poissonPmf_nonneg hu y))]
                    rw [mul_comm]
                    exact poissonPmf_mul_canonGammaInput_le_one_of_lt hθ1 hθ2 hB hu hy_lt)
              · dsimp only
                rw [abs_of_nonneg (mul_nonneg (canonGammaInput_nonneg hB_pos hu) (poissonPmf_nonneg hu y)), mul_comm]
                exact poissonPmf_mul_canonGammaInput_le_one_of_lt hθ1 hθ2 hB hu hy_lt
          _ = (μ univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
      unfold WPlus rhoBulkFull rescaledInputFull
      rw [hmatched, div_one,
        integral_withDensity_ofReal_mul hmeas_chi (hnn1.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y),
        integral_withDensity_ofReal_mul hmeas_chi (hnn2.mono fun u hu => canonGammaInput_nonneg hB_pos hu) (measurable_poissonPmf y),
        mul_pow, Real.sq_sqrt (centralBinomWeight_pos y).le]
      have hdiff : |∫ u, canonGammaInput θ B u * poissonPmf u y ∂(rhoBulk hρ lam₀ B) -
          ∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput| ≤ 260 * B := by
        have h1 := hint_le (rhoBulk hρ lam₀ B) hnn1
        have h2 := hint_le opt.rescaledInput hnn2
        have htri := abs_sub (∫ u, canonGammaInput θ B u * poissonPmf u y ∂(rhoBulk hρ lam₀ B))
          (∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput)
        linarith
      have hsq : (∫ u, canonGammaInput θ B u * poissonPmf u y ∂(rhoBulk hρ lam₀ B) -
          ∫ u, canonGammaInput θ B u * poissonPmf u y ∂opt.rescaledInput) ^ 2 ≤ (260 * B) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      exact mul_le_mul hw hsq (sq_nonneg _) hB_pos.le
    have hcard : (((Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B)).card : ℝ) ≤ B := by
      have hsub : (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B) ⊆ Finset.range (Nat.floor B) := by
        intro y hy; rw [Finset.mem_range]
        have hle : y + 1 ≤ Nat.floor B := Nat.le_floor (by push_cast; linarith [(Finset.mem_filter.mp hy).2])
        omega
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by rw [Finset.card_range]))).trans (Nat.floor_le hB_pos.le)
    calc ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), WPlus hρ opt θ y ^ 2
        ≤ ∑ _y ∈ (Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B), B * (260 * B) ^ 2 := Finset.sum_le_sum hterm
      _ = (((Finset.range N4).filter (fun (y : ℕ) => (y : ℝ) < (1 / 100 : ℝ) * B)).card : ℝ) * (B * (260 * B) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * (B * (260 * B) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 67600 * B ^ (4 : ℕ) := by ring
  -- Middle region `0.01 B ≤ y ≤ 4 B`: exact conjugation + Plancherel at `α_+ = 1 + γ/2` with frequency cutoff `Ω = √(3k + 20 log B)`!
  set k := gammaWeightK B
  set γ := gammaParam θ B
  set αp := 1 + γ / 2
  have hγ_bounds : 0 < γ ∧ γ ≤ 1 / 100 := by
    have hy0 : (1 / 100 : ℝ) * B ≤ (Nat.ceil ((1 / 100 : ℝ) * B) : ℝ) := Nat.le_ceil _
    have hy4 : (Nat.ceil ((1 / 100 : ℝ) * B) : ℝ) ≤ 4 * B := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 / 100 : ℝ) * B by positivity)
      linarith
    have hr := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hy0 hy4).1.2.2
    exact ⟨hr.1, by linarith [hr.2]⟩
  have hαp_pos : 0 < αp := by dsimp [αp]; linarith [hγ_bounds.1]
  have hαp_ge1 : 1 ≤ αp := by dsimp [αp]; linarith [hγ_bounds.1]
  have hpl_p := weightedPoissonMeasureDiff_l2_eq_plancherel hαp_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2
  have hpl_1 := weightedPoissonMeasureDiff_l2_eq_plancherel one_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2
  have hg_1 := weightedPoissonMeasureDiff_inner_eq_gauss one_pos one_pos
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ)
    (rhoBulkHalf hρ lam₀ B θ) (rescaledInputHalf opt θ) hν1 hν2 hν1 hν2
  have hT1_eq_F0 : (∑' m : ℕ, (weightedPoissonMeasureOp 1 (rhoBulkHalf hρ lam₀ B θ) m -
      weightedPoissonMeasureOp 1 (rescaledInputHalf opt θ) m) ^ 2) = Real.sqrt (4 * Real.pi) * F0_sq := by
    dsimp only [F0_sq]
    simpa only [sq] using hg_1.2.2
  -- Frequency cutoff `Ω² = 3 k + 20 log B`:
  set Ωsq : ℝ := 3 * (k : ℝ) + 20 * Real.log B
  have hΩsq_pos : 0 < Ωsq := by
    have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
    dsimp [Ωsq]; positivity
  -- On `ω^2 ≤ Ωsq`: `exp(-ω^2 / αp) ≤ exp(1/50) * exp(-ω^2)`.
  -- On `ω^2 > Ωsq`: `|evenFourierMeasure ν₁ ω - evenFourierMeasure ν₂ ω|^2 ≤ (25 B)^2 * exp(2.5 k)`,
  -- and `exp(-ω^2 / αp) ≤ exp(-Ωsq / αp) * ...` — split `exp(-ω^2 / αp) = exp(-ω^2 / (2 αp)) * exp(-ω^2 / (2 αp))`!
  -- Wait: use `exp(-ω^2 / αp) = exp(-(9/10) ω^2 / αp) * exp(-(1/10) ω^2 / αp)`:
  -- `(9/10) Ωsq / αp ≥ (9/10) * 3 k / (1.005) + (9/10) * 20 log B / 1.005 ≥ 2.68 k + 17 log B`!
  -- So `(25 B)^2 * exp(2.5 k) * exp(-2.68 k - 17 log B) ≤ 625 B^2 * B^{-17} ≤ 1`, and `∫ exp(-(1/10) ω^2 / αp) dω = √(10 π αp) ≤ 10`!
  have hTp_le : (∑' m : ℕ, (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) m -
      weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) m) ^ 2) ≤
      (11 / 10 : ℝ) * (Real.sqrt (4 * Real.pi) * F0_sq) + 10 := by
    rw [hpl_p.2.2, ← hT1_eq_F0, hpl_1.2.2]
    have hinv_le : (Real.sqrt (Real.pi * αp))⁻¹ ≤ (Real.sqrt (Real.pi * 1))⁻¹ := by
      rw [inv_le_inv₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hαp_pos)) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos one_pos))]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hαp_ge1 Real.pi_pos.le)
    -- Pointwise bound on the integrand:
    -- `g(ω) ≤ (11/10) * f(ω) + exp(-(ω^2) / (10 * αp))`!
    have hpt_ω : ∀ ω : ℝ,
        (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
          Real.exp (-(ω ^ 2) / αp) ≤
        (11 / 10 : ℝ) * ((evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω -
          evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 * Real.exp (-(ω ^ 2) / 1)) +
        Real.exp (-(ω ^ 2) / (10 * αp)) := by
      intro ω
      by_cases hω : ω ^ 2 ≤ Ωsq
      · -- Low-frequency case: `exp(-ω^2 / αp) ≤ (11/10) * exp(-ω^2)`!
        have hdiff_exp : ω ^ 2 * (1 - αp⁻¹) ≤ 1 / 50 := by
          have h1m : 1 - αp⁻¹ ≤ γ / 2 := by
            have h1 : 1 - αp⁻¹ = (γ / 2) / αp := by
              rw [eq_div_iff hαp_pos.ne', sub_mul, one_mul, inv_mul_cancel₀ hαp_pos.ne']
              dsimp [αp]; ring
            rw [h1]; exact div_le_self (by linarith [hγ_bounds.1]) hαp_ge1
          have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
          have hγ_le : γ ≤ (8 / 1000 : ℝ) * B ^ (-(2 / 3 : ℝ)) := by
            unfold γ gammaParam
            calc 2 * (k : ℝ) / (θ * B) ≤ 2 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 4 : ℝ) * B) := by
                  gcongr
              _ = (8 / 1000 : ℝ) * (B ^ (1 / 3 : ℝ) / B) := by field_simp [hB_pos.ne']; ring
              _ = (8 / 1000 : ℝ) * B ^ (-(2 / 3 : ℝ)) := by
                  congr 1; rw [show B ^ (1 / 3 : ℝ) / B = B ^ (1 / 3 : ℝ) / B ^ (1 : ℝ) by rw [Real.rpow_one],
                    ← Real.rpow_sub hB_pos]; congr 1; norm_num
          have hlogB_le : Real.log B ≤ B ^ (1 / 3 : ℝ) := by
            have h1 : Real.log (B ^ (1 / 3 : ℝ)) ≤ B ^ (1 / 3 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hB_pos _)
            rw [Real.log_rpow hB_pos] at h1
            have h2 : (3 : ℝ) * (B ^ (1 / 3 : ℝ) / 3) = B ^ (1 / 3 : ℝ) := by ring
            -- Wait: `log B = 3 log (B^{1/3}) ≤ 3 B^{1/3}`, even simpler: `log B = 6 log (B^{1/6}) ≤ 6 B^{1/6} ≤ B^{1/3}` since `B^{1/6} ≥ 10^{3/2} > 30 > 6`!
            have h16 : (6 : ℝ) ≤ B ^ (1 / 6 : ℝ) := by
              have ha : ((6 : ℝ) ^ 6) ≤ B := by norm_num at hB ⊢; linarith
              have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 1 / 6 by norm_num)
              rw [← Real.rpow_natCast 6 6, ← Real.rpow_mul (by positivity)] at hb
              norm_num at hb; exact hb
            have hlog6 : Real.log (B ^ (1 / 6 : ℝ)) ≤ B ^ (1 / 6 : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hB_pos (1 / 6 : ℝ))]
            rw [Real.log_rpow hB_pos] at hlog6
            calc Real.log B ≤ 6 * B ^ (1 / 6 : ℝ) := by linarith
              _ ≤ B ^ (1 / 6 : ℝ) * B ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_right h16 (by positivity)
              _ = B ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hB_pos]; congr 1; norm_num
          have hΩ_le : Ωsq ≤ 21 * B ^ (1 / 3 : ℝ) := by dsimp [Ωsq]; linarith
          have hB13_neg : B ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
            have ha : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
            have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
            rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at hb
            norm_num at hb
            rw [Real.rpow_neg hB_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hB_pos _) (by norm_num)]; linarith
          calc ω ^ 2 * (1 - αp⁻¹) ≤ Ωsq * (γ / 2) :=
                mul_le_mul hω h1m (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hαp_ge1) hΩsq_pos.le
            _ ≤ (21 * B ^ (1 / 3 : ℝ)) * ((4 / 1000 : ℝ) * B ^ (-(2 / 3 : ℝ))) :=
                mul_le_mul hΩ_le (by linarith) (by linarith [hγ_bounds.1]) (by positivity)
            _ = (84 / 1000 : ℝ) * (B ^ (1 / 3 : ℝ) * B ^ (-(2 / 3 : ℝ))) := by ring
            _ = (84 / 1000 : ℝ) * B ^ (-(1 / 3 : ℝ)) := by
                congr 1; rw [← Real.rpow_add hB_pos]; congr 1; norm_num
            _ ≤ 1 / 50 := by linarith
        have hexp_le : Real.exp (-(ω ^ 2) / αp) ≤ (11 / 10 : ℝ) * Real.exp (-(ω ^ 2) / 1) := by
          have h1 : Real.exp (-(ω ^ 2) / αp) = Real.exp (ω ^ 2 * (1 - αp⁻¹)) * Real.exp (-(ω ^ 2) / 1) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc Real.exp (ω ^ 2 * (1 - αp⁻¹)) ≤ Real.exp (1 / 50 : ℝ) := Real.exp_le_exp.mpr hdiff_exp
            _ ≤ (1 - 1 / 50 : ℝ)⁻¹ := by
                have h1 : 1 - 1 / 50 ≤ Real.exp (-(1 / 50 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
                rw [Real.exp_neg] at h1
                exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1
            _ ≤ 11 / 10 := by norm_num
        have hpos_tail : 0 ≤ Real.exp (-(ω ^ 2) / (10 * αp)) := (Real.exp_pos _).le
        have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω -
          evenFourierMeasure (rescaledInputHalf opt θ) ω))
        linarith
      · -- High-frequency case: `ω^2 > Ωsq`!
        push Not at hω
        have hF_bd : |evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω| ≤
            260 * B * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
          have h1 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ u ∂μ, 0 ≤ u) →
              |evenFourierMeasure (μ.withDensity (fun u => ENNReal.ofReal (Real.sqrt (canonGammaInput θ B u)))) ω| ≤
                (μ univ).toReal * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
            intro μ _ hnn
            unfold evenFourierMeasure
            have hmeas_cos : Measurable (fun u : ℝ => Real.cos (ω * rootCoord u)) := by
              unfold rootCoord
              exact Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_const.mul Real.continuous_sqrt.measurable))
            rw [integral_withDensity_ofReal_mul (f := fun u => Real.cos (ω * rootCoord u))
              (measurable_canonGammaInput θ B).sqrt
              (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _) hmeas_cos]
            have hbound_u : ∀ᵐ u ∂μ, |Real.sqrt (canonGammaInput θ B u) * Real.cos (ω * rootCoord u)| ≤
                Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
              refine hnn.mono fun u hu => ?_
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hchi : Real.sqrt (canonGammaInput θ B u) ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
                have hc := (canonGammaInput_le_exp_diag hθ_pos hB_pos hu).trans
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (gammaWeightH_diag_le hθ1 hθ2) (by positivity)))
                refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
                rw [← Real.exp_nat_mul]; push_cast
                exact hc.trans_eq (by congr 1; ring)
              calc Real.sqrt (canonGammaInput θ B u) * |Real.cos (ω * rootCoord u)|
                  ≤ Real.exp ((5 / 4 : ℝ) * (k : ℝ)) * 1 :=
                    mul_le_mul hchi (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
                _ = Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := mul_one _
            calc |∫ u, Real.sqrt (canonGammaInput θ B u) * Real.cos (ω * rootCoord u) ∂μ|
                ≤ ∫ u, |Real.sqrt (canonGammaInput θ B u) * Real.cos (ω * rootCoord u)| ∂μ :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _u, Real.exp ((5 / 4 : ℝ) * (k : ℝ)) ∂μ :=
                  integral_mono_ae (Integrable.of_bound (((measurable_canonGammaInput θ B).sqrt.mul hmeas_cos).norm.aestronglyMeasurable)
                    (Real.exp ((5 / 4 : ℝ) * (k : ℝ)))
                    (hbound_u.mono fun u hu => by simpa only [Real.norm_eq_abs, abs_abs] using hu))
                    (integrable_const _) hbound_u
              _ = (μ univ).toReal * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
                  rw [integral_const, Measure.real_def, smul_eq_mul]
          have ha := h1 (rhoBulk hρ lam₀ B) hnn1
          have hb := h1 opt.rescaledInput hnn2
          have htri := abs_sub (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω)
            (evenFourierMeasure (rescaledInputHalf opt θ) ω)
          dsimp only [rhoBulkHalf, rescaledInputHalf] at htri ⊢
          nlinarith [Real.exp_pos ((5 / 4 : ℝ) * (k : ℝ))]
        have hF_sq : (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 ≤
            (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) := by
          calc _ = |evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω| ^ 2 :=
                (sq_abs _).symm
            _ ≤ (260 * B * Real.exp ((5 / 4 : ℝ) * (k : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hF_bd 2
            _ = (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have hdecay : (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(9 / 10 : ℝ) * ω ^ 2 / αp) ≤ 1 := by
          have hαp_le : αp ≤ 101 / 100 := by dsimp [αp]; linarith [hγ_bounds.2]
          have hexp_ge : (5 / 2 : ℝ) * (k : ℝ) + 10 * Real.log B ≤ (9 / 10 : ℝ) * Ωsq / αp := by
            rw [le_div_iff₀ hαp_pos]
            dsimp [Ωsq]
            have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hB10 : (260 * B) ^ 2 ≤ Real.exp (10 * Real.log B) := by
            rw [show 10 * Real.log B = Real.log (B ^ (10 : ℕ)) by rw [Real.log_pow]; ring,
              Real.exp_log (by positivity)]
            have h1 : (67600 : ℝ) ≤ B ^ (8 : ℕ) := by
              have ha : (10 : ℝ) ≤ B := by linarith
              have hb := pow_le_pow_left₀ (by norm_num) ha 8
              norm_num at hb ⊢; linarith
            calc (260 * B) ^ 2 = 67600 * B ^ (2 : ℕ) := by ring
              _ ≤ B ^ (8 : ℕ) * B ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = B ^ (10 : ℕ) := by ring
          have hω_le : Real.exp (-(9 / 10 : ℝ) * ω ^ 2 / αp) ≤ Real.exp (-(9 / 10 : ℝ) * Ωsq / αp) := by
            refine Real.exp_le_exp.mpr ?_
            rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (by linarith) hαp_pos.le
          calc (260 * B) ^ 2 * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(9 / 10 : ℝ) * ω ^ 2 / αp)
              ≤ Real.exp (10 * Real.log B) * Real.exp ((5 / 2 : ℝ) * (k : ℝ)) * Real.exp (-(9 / 10 : ℝ) * Ωsq / αp) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hB10 (Real.exp_pos _).le) hω_le (Real.exp_pos _).le (by positivity)
            _ = Real.exp (10 * Real.log B + (5 / 2 : ℝ) * (k : ℝ) - (9 / 10 : ℝ) * Ωsq / αp) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
            _ = 1 := Real.exp_zero
        have hsplit_exp : Real.exp (-(ω ^ 2) / αp) =
            Real.exp (-(9 / 10 : ℝ) * ω ^ 2 / αp) * Real.exp (-(ω ^ 2) / (10 * αp)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hαp_pos.ne']; ring
        have hnn_main : 0 ≤ (11 / 10 : ℝ) * ((evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω -
            evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 * Real.exp (-(ω ^ 2) / 1)) := by positivity
        calc (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
                Real.exp (-(ω ^ 2) / αp)
            = ((evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
                Real.exp (-(9 / 10 : ℝ) * ω ^ 2 / αp)) * Real.exp (-(ω ^ 2) / (10 * αp)) := by
              rw [hsplit_exp]; ring
          _ ≤ 1 * Real.exp (-(ω ^ 2) / (10 * αp)) :=
              mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hF_sq (Real.exp_pos _).le).trans hdecay)
                (Real.exp_pos _).le
          _ ≤ _ := by linarith
    have hint_gauss : Integrable (fun ω : ℝ => Real.exp (-(ω ^ 2) / (10 * αp))) := by
      have hEq : (fun ω : ℝ => Real.exp (-(ω ^ 2) / (10 * αp))) = (fun ω : ℝ => Real.exp (-((10 * αp)⁻¹) * ω ^ 2)) := by
        ext ω; congr 1; ring
      rw [hEq]; exact integrable_exp_neg_mul_sq (by positivity)
    have hgauss_val : ∫ ω : ℝ, Real.exp (-(ω ^ 2) / (10 * αp)) = Real.sqrt (Real.pi * (10 * αp)) := by
      have hEq : (fun ω : ℝ => Real.exp (-(ω ^ 2) / (10 * αp))) = (fun ω : ℝ => Real.exp (-((10 * αp)⁻¹) * ω ^ 2)) := by
        ext ω; congr 1; ring
      rw [hEq, integral_gaussian, div_inv_eq_mul]
    have hint_le : ∫ ω : ℝ, (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
          Real.exp (-(ω ^ 2) / αp) ≤
        (11 / 10 : ℝ) * (∫ ω : ℝ, (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
          Real.exp (-(ω ^ 2) / 1)) + Real.sqrt (Real.pi * (10 * αp)) := by
      have h1 := integral_mono hpl_p.2.1 ((hpl_1.2.1.const_mul (11 / 10 : ℝ)).add hint_gauss) hpt_ω
      have h2 := integral_add (hpl_1.2.1.const_mul (11 / 10 : ℝ)) hint_gauss
      dsimp only [Pi.add_apply] at h1
      rw [h2, integral_const_mul, hgauss_val] at h1
      exact h1
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ (Real.sqrt (Real.pi * αp))⁻¹ by positivity)
    rw [mul_add (Real.sqrt (Real.pi * αp))⁻¹] at hmul_le
    have hterm2 : (Real.sqrt (Real.pi * αp))⁻¹ * Real.sqrt (Real.pi * (10 * αp)) ≤ 10 := by
      rw [show Real.pi * (10 * αp) = 10 * (Real.pi * αp) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10),
        mul_comm (Real.sqrt 10), ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hαp_pos)).ne', one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hterm1 : (Real.sqrt (Real.pi * αp))⁻¹ * ((11 / 10 : ℝ) * ∫ ω : ℝ,
          (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
          Real.exp (-(ω ^ 2) / 1)) ≤
        (11 / 10 : ℝ) * ((Real.sqrt (Real.pi * 1))⁻¹ * ∫ ω : ℝ,
          (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω - evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 *
          Real.exp (-(ω ^ 2) / 1)) := by
      have hnn : 0 ≤ ∫ ω : ℝ, (evenFourierMeasure (rhoBulkHalf hρ lam₀ B θ) ω -
          evenFourierMeasure (rescaledInputHalf opt θ) ω) ^ 2 * Real.exp (-(ω ^ 2) / 1) :=
        integral_nonneg fun _ => by positivity
      calc _ = (11 / 10 : ℝ) * ((Real.sqrt (Real.pi * αp))⁻¹ * ∫ ω : ℝ, _) := by ring
        _ ≤ (11 / 10 : ℝ) * ((Real.sqrt (Real.pi * 1))⁻¹ * ∫ ω : ℝ, _) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_le hnn) (by norm_num)
    linarith
  have hmid_le : ∑ y ∈ (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B), WPlus hρ opt θ y ^ 2 ≤
      (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq + 11 := by
    set S_mid := (Finset.range N4).filter (fun (y : ℕ) => ¬ (y : ℝ) < (1 / 100 : ℝ) * B)
    have hA_sq_ub : Real.exp (20 * B ^ (-(1 / 3 : ℝ))) ≤ 11 / 10 := by
      have hB13 : B ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
        have ha : ((10 : ℝ) ^ 3) ^ (3 : ℕ) ≤ B := by norm_num at hB ⊢; linarith
        have hb := Real.rpow_le_rpow (by positivity) ha (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast ((10 : ℝ) ^ 3) 3, ← Real.rpow_mul (by positivity)] at hb
        norm_num at hb
        rw [Real.rpow_neg hB_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hB_pos _) (by norm_num)]; linarith
      calc Real.exp (20 * B ^ (-(1 / 3 : ℝ))) ≤ Real.exp (1 / 50 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (1 - 1 / 50 : ℝ)⁻¹ := by
            have h1 : 1 - 1 / 50 ≤ Real.exp (-(1 / 50 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
            rw [Real.exp_neg] at h1
            exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1
        _ ≤ 11 / 10 := by norm_num
    have hpt : ∀ y ∈ S_mid, WPlus hρ opt θ y ^ 2 ≤
        (11 / 10 : ℝ) * (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) (y + k) -
          weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) (y + k)) ^ 2 := by
      intro y hy
      have hy1 : (1 / 100 : ℝ) * B ≤ (y : ℝ) := not_lt.mp (Finset.mem_filter.mp hy).2
      have hy2 : (y : ℝ) ≤ 4 * B := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1))).trans (Nat.floor_le (by positivity))
      have hconj := (WMinus_WPlus_eq_conj hρ hlam hA hθ1 hθ2 hB opt hy1 hy2).2
      have hA_bd := (gamma_conjugation_factor_and_weight_bounds hθ1 hθ2 hB hy1 hy2).2.1
      rw [hconj, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hnn : 0 ≤ Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
          (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
          (Real.sqrt ((1 - γ / 2) ^ (y - k) / αp ^ (y + k)) / (1 - γ / 2) ^ (y - k)) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
          (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith [hγ_bounds.2]) _))
      calc _ ^ 2 ≤ (Real.exp (10 * B ^ (-(1 / 3 : ℝ)))) ^ 2 := pow_le_pow_left₀ hnn hA_bd.2 2
        _ = Real.exp (20 * B ^ (-(1 / 3 : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ 11 / 10 := hA_sq_ub
    have hinj : Set.InjOn (fun y : ℕ => y + k) (S_mid : Set ℕ) := fun _ _ _ _ h => by dsimp only at h; omega
    have hsum_le : ∑ y ∈ S_mid, (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) (y + k) -
          weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) (y + k)) ^ 2 ≤
        ∑' m : ℕ, (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) m -
          weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) m) ^ 2 := by
      rw [← Finset.sum_image (f := fun m : ℕ => (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) m -
          weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) m) ^ 2) hinj]
      exact hpl_p.1.sum_le_tsum (S_mid.image (fun y => y + k)) (fun _ _ => sq_nonneg _)
    have hF0_nn : 0 ≤ Real.sqrt (4 * Real.pi) * F0_sq :=
      mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    calc ∑ y ∈ S_mid, WPlus hρ opt θ y ^ 2
        ≤ (11 / 10 : ℝ) * ∑ y ∈ S_mid, (weightedPoissonMeasureOp αp (rhoBulkHalf hρ lam₀ B θ) (y + k) -
            weightedPoissonMeasureOp αp (rescaledInputHalf opt θ) (y + k)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (11 / 10 : ℝ) * ((11 / 10 : ℝ) * (Real.sqrt (4 * Real.pi) * F0_sq) + 10) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hTp_le) (by norm_num)
      _ ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F0_sq + 11 := by nlinarith
  have hB2_le : 6 * (260 * B) ^ 2 + 67600 * B ^ (4 : ℕ) + 11 ≤ 2000 * B ^ (5 : ℕ) := by
    have hB4 : 67600 * B ^ (4 : ℕ) ≤ B ^ (5 : ℕ) := by
      have h1 : (67600 : ℝ) ≤ B := by linarith
      calc 67600 * B ^ (4 : ℕ) ≤ B * B ^ (4 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B ^ (5 : ℕ) := by ring
    have hB2 : 6 * (260 * B) ^ 2 ≤ B ^ (5 : ℕ) := by
      have h1 : (405600 : ℝ) ≤ B ^ (3 : ℕ) := by
        have ha : (100 : ℝ) ≤ B := by linarith
        have hb := pow_le_pow_left₀ (by norm_num) ha 3
        norm_num at hb ⊢; linarith
      calc 6 * (260 * B) ^ 2 = 405600 * B ^ (2 : ℕ) := by ring
        _ ≤ B ^ (3 : ℕ) * B ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B ^ (5 : ℕ) := by ring
    have hB15 : (11 : ℝ) ≤ 11 * B ^ (5 : ℕ) := by
      have h1 : 1 ≤ B ^ (5 : ℕ) := one_le_pow₀ hB1
      linarith
    have hB5 : 0 ≤ B ^ (5 : ℕ) := by positivity
    linarith only [hB4, hB2, hB15, hB5]
  linarith [hsplit, hlow_le, hmid_le, htail_le, hB2_le]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
