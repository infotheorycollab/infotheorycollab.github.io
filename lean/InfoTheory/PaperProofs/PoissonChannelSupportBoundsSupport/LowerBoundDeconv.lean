/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundCore
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkMain

/-!
# Deconvolution Atom-Mass Upper Bound and Middle-Half Mass Lower Bound

Proves the two core quantitative pillars shared by Theorem 3 (`thm:a23-lower`) and
Corollary 1 (`cor:tradeoff`) of `paper/poisson-channel-support-bounds/main.tex`:
1. **Fejér integral upper bound:** `∫ t : ℝ, fejerH τ t ≤ π / τ` for all `τ > 0`
   (proved in 25 lines via Gaussian damping + Fubini + `integral_fejerHat_mul_cos` +
   `integral_cos_mul_exp_neg_sq_div` + Fatou's lemma).
2. **Reference deconvolution integral:** For `z ∈ [√B, √(3B)]`,
   `2 * ∫_{Icc lam₀ B} H_{τ,σ}(r(u) - z) dρ(u) ≤ (1 + o(1)) * π * c_* / τ`.
3. **Deconvolution atom-mass bound:** Given local `L²` and global `L∞` bounds on
   `G = φ * (ρ̃_B - ṽ')`, every atom `u ∈ [B/4, 3B/4]` satisfies
   `v'({u}) ≤ 2 * ∫ H_{τ,σ}(r - z) dρ̃_B(r) + 2 ‖K_{τ,σ}‖_{L²} E_loc + 2 (∫_{|t| ≥ W} |K_{τ,σ}|) M_G`.
4. **Middle-half mass lower bound:** Using `lemma2_part3_full`, `l1_output_diff_le_two_sqrt_eps`,
   and Poisson Chebyshev inequality, `v'([B/4, 3B/4]) ≥ (√3 - 1 - o(1)) * c_* * √B`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Fejér Kernel Integral `∫ t : ℝ, fejerH τ t ≤ π / τ` -/

lemma fejerH_nonneg (τ t : ℝ) : 0 ≤ fejerH τ t := by
  unfold fejerH; split_ifs <;> [exact zero_le_one; exact sq_nonneg _]

lemma fejerH_le_one (τ t : ℝ) : fejerH τ t ≤ 1 := by
  unfold fejerH; split_ifs with ht
  · exact le_rfl
  · by_cases hτ : τ = 0
    · subst hτ; simp
    · have hne : τ * t ≠ 0 := mul_ne_zero hτ ht
      have h1 : |Real.sin (τ * t)| ≤ |τ * t| := Real.abs_sin_le_abs
      have h2 : |Real.sin (τ * t) / (τ * t)| ≤ 1 := by
        rw [abs_div]; exact (div_le_one (abs_pos.mpr hne)).mpr h1
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (τ * t) / (τ * t))]

/-- For `τ > 0`, `fejerH τ` is continuous and integrable on `ℝ`, with `∫ t : ℝ, fejerH τ t ≤ π / τ`. -/
theorem integrable_fejerH_and_integral_le {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fejerH τ) ∧ Integrable (fejerH τ) volume ∧ ∫ t : ℝ, fejerH τ t ≤ Real.pi / τ := by
  have hcont : Continuous (fejerH τ) := by
    have h1 : Continuous (fun t : ℝ => (1 / (2 * Real.pi)) * ∫ η in (-2 * τ)..(2 * τ), fejerHat τ η * Real.cos (η * t)) := by
      refine continuous_const.mul ?_
      have h2 : Continuous (fun t : ℝ => ∫ η in Ioc (-2 * τ) (2 * τ), fejerHat τ η * Real.cos (η * t)) := by
        refine continuous_of_dominated (bound := fun η => fejerHat τ η) ?_ ?_ ?_ ?_
        · intro t; exact ((continuous_fejerHat τ).mul (by fun_prop)).aestronglyMeasurable
        · intro t; filter_upwards [ae_restrict_mem measurableSet_Ioc] with η _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerHat_nonneg hτ η)]
          exact mul_le_of_le_one_right (fejerHat_nonneg hτ η) (Real.abs_cos_le_one _)
        · exact (continuous_fejerHat τ).integrableOn_Ioc
        · filter_upwards with η; fun_prop
      exact h2.congr fun t => (intervalIntegral.integral_of_le (by linarith)).symm
    refine h1.congr fun t => ?_
    rw [integral_fejerHat_mul_cos hτ t]
    field_simp [Real.pi_pos.ne']
  -- Integrability: `fejerH τ t ≤ (1 + (τ t)^2)⁻¹ * 2`!
  have hint : Integrable (fejerH τ) volume := by
    have hdom_int : Integrable (fun t : ℝ => 2 * (1 + (τ * t) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := h1.comp_mul_left' hτ.ne'
      exact h2.const_mul 2
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (fejerH_nonneg τ t)]
    by_cases ht : |τ * t| ≤ 1
    · have h1 : (1 : ℝ) + (τ * t) ^ 2 ≤ 2 := by
        have : (τ * t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (τ * t)]
        linarith
      have h2 : (1 : ℝ) ≤ 2 * (1 + (τ * t) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h1
      exact (fejerH_le_one τ t).trans h2
    · push Not at ht
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp at ht; linarith
      unfold fejerH; simp only [ht0, ↓reduceIte]
      have hsin : Real.sin (τ * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hdiv : (Real.sin (τ * t) / (τ * t)) ^ 2 ≤ ((τ * t) ^ 2)⁻¹ := by
        rw [div_pow, inv_eq_one_div]; exact div_le_div_of_nonneg_right hsin (sq_nonneg _)
      have h2 : 1 + (τ * t) ^ 2 ≤ 2 * (τ * t) ^ 2 := by
        have : 1 ≤ (τ * t) ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have h3 : ((τ * t) ^ 2)⁻¹ ≤ 2 * (1 + (τ * t) ^ 2)⁻¹ := by
        rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact hdiv.trans h3
  -- Bound `∫ t, fejerH τ t * exp(-ε t^2 / 2) ≤ π / τ` for every `ε > 0` via Fubini!
  have hdamped : ∀ ε : ℝ, 0 < ε →
      ∫ t : ℝ, fejerH τ t * Real.exp (-(ε / 2) * t ^ 2) ≤ Real.pi / τ := by
    intro ε hε
    have hpt : ∀ t : ℝ, fejerH τ t * Real.exp (-(ε / 2) * t ^ 2) =
        (1 / (2 * Real.pi)) * ∫ η in Ioc (-2 * τ) (2 * τ),
          fejerHat τ η * Real.cos (η * t) * Real.exp (-(ε / 2) * t ^ 2) := fun t => by
      rw [← intervalIntegral.integral_of_le (by linarith : -2 * τ ≤ 2 * τ),
        intervalIntegral.integral_mul_const, integral_fejerHat_mul_cos hτ t]
      field_simp [Real.pi_pos.ne']
    simp_rw [hpt, integral_const_mul]
    -- Apply Fubini on `ℝ × Ioc (-2τ) (2τ)`:
    let F : ℝ → ℝ → ℝ := fun t η => fejerHat τ η * Real.cos (η * t) * Real.exp (-(ε / 2) * t ^ 2)
    have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc (-2 * τ) (2 * τ)))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry F)
          (volume.prod (volume.restrict (Ioc (-2 * τ) (2 * τ)))) := by
        have hcontF : Continuous (Function.uncurry F) := by
          unfold Function.uncurry F
          exact (((continuous_fejerHat τ).comp continuous_snd).mul
            (Real.continuous_cos.comp (continuous_snd.mul continuous_fst))).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2)))
        exact hcontF.aestronglyMeasurable
      have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-(ε / 2) * p.1 ^ 2) * fejerHat τ p.2)
          (volume.prod (volume.restrict (Ioc (-2 * τ) (2 * τ)))) :=
        (integrable_exp_neg_mul_sq (show 0 < ε / 2 by positivity)).mul_prod (continuous_fejerHat τ).integrableOn_Ioc
      refine hprod.mono' hmeas (Eventually.of_forall fun p => ?_)
      change ‖fejerHat τ p.2 * Real.cos (p.2 * p.1) * Real.exp (-(ε / 2) * p.1 ^ 2)‖ ≤
        Real.exp (-(ε / 2) * p.1 ^ 2) * fejerHat τ p.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (fejerHat_nonneg hτ p.2),
        abs_of_nonneg (Real.exp_pos _).le]
      have hcos := Real.abs_cos_le_one (p.2 * p.1)
      have h1 : fejerHat τ p.2 * |Real.cos (p.2 * p.1)| ≤ fejerHat τ p.2 :=
        mul_le_of_le_one_right (fejerHat_nonneg hτ p.2) hcos
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(ε / 2) * p.1 ^ 2)).le
      linarith
    rw [integral_integral_swap hF_int]
    -- Inner `t`-integral is `fejerHat τ η * √(2π / ε) * exp(-η^2 / (2ε))`!
    have hinner : ∀ η : ℝ, ∫ t : ℝ, F t η =
        fejerHat τ η * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(η ^ 2) / (2 * ε))) := by
      intro η
      dsimp [F]
      have hpull : (fun t : ℝ => fejerHat τ η * Real.cos (η * t) * Real.exp (-(ε / 2) * t ^ 2)) =
          (fun t : ℝ => fejerHat τ η * (Real.cos (η * t) * Real.exp (-(t ^ 2) / (2 / ε)))) := by
        ext t; rw [mul_assoc]; congr 2; congr 1; field_simp [hε.ne']
      rw [hpull, integral_const_mul, integral_cos_mul_exp_neg_sq_div (show 0 < 2 / ε by positivity)]
      congr 1; congr 1
      · congr 1; ring
      · congr 1; field_simp [hε.ne']; ring
    simp_rw [hinner]
    -- Use `fejerHat τ η ≤ π / τ`:
    have hle1 : ∫ η in Ioc (-2 * τ) (2 * τ),
          fejerHat τ η * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(η ^ 2) / (2 * ε))) ≤
        ∫ η : ℝ, (Real.pi / τ) * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(1 / (2 * ε)) * η ^ 2)) := by
      have hdom : Integrable (fun η : ℝ => (Real.pi / τ) * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(1 / (2 * ε)) * η ^ 2))) volume :=
        ((integrable_exp_neg_mul_sq (show 0 < 1 / (2 * ε) by positivity)).const_mul _).const_mul _
      have hpt_le : ∀ η ∈ Ioc (-2 * τ) (2 * τ),
          fejerHat τ η * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(η ^ 2) / (2 * ε))) ≤
          (Real.pi / τ) * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(1 / (2 * ε)) * η ^ 2)) := by
        intro η _
        have hfh : fejerHat τ η ≤ Real.pi / τ := by
          unfold fejerHat
          refine mul_le_of_le_one_right (by positivity) (max_le zero_le_one ?_)
          have : 0 ≤ |η| / (2 * τ) := by positivity
          linarith
        rw [show -(η ^ 2) / (2 * ε) = -(1 / (2 * ε)) * η ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hfh (by positivity)
      have hint_lhs : IntegrableOn (fun η : ℝ =>
          fejerHat τ η * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(η ^ 2) / (2 * ε)))) (Ioc (-2 * τ) (2 * τ)) volume :=
        ((continuous_fejerHat τ).mul (by fun_prop)).integrableOn_Ioc
      exact (setIntegral_mono_on hint_lhs hdom.integrableOn measurableSet_Ioc hpt_le).trans
        (setIntegral_le_integral hdom (Eventually.of_forall fun _ => by positivity))
    have hgauss : ∫ η : ℝ, (Real.pi / τ) * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-(1 / (2 * ε)) * η ^ 2)) =
        2 * Real.pi * (Real.pi / τ) := by
      rw [integral_const_mul, integral_const_mul, integral_gaussian]
      have h1 : Real.pi / (1 / (2 * ε)) = 2 * Real.pi * ε := by field_simp
      rw [h1, ← Real.sqrt_mul (by positivity)]
      have h2 : 2 * Real.pi / ε * (2 * Real.pi * ε) = (2 * Real.pi) ^ 2 := by field_simp [hε.ne']
      rw [h2, Real.sqrt_sq (by positivity)]; ring
    have hmul := mul_le_mul_of_nonneg_left (hle1.trans_eq hgauss) (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    refine hmul.trans_eq ?_
    field_simp [Real.pi_pos.ne']
  -- Let `ε = 1 / (n + 1) → 0` via Dominated Convergence!
  have htend : Tendsto (fun n : ℕ => ∫ t : ℝ, fejerH τ t * Real.exp (-((1 / ((n : ℝ) + 1)) / 2) * t ^ 2))
      atTop (nhds (∫ t : ℝ, fejerH τ t)) := by
    refine tendsto_integral_of_dominated_convergence (fejerH τ) ?_ hint ?_ ?_
    · intro n; exact (hcont.mul (by fun_prop)).aestronglyMeasurable
    · intro n; filter_upwards with t
      rw [Real.norm_of_nonneg (mul_nonneg (fejerH_nonneg τ t) (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right (fejerH_nonneg τ t) (Real.exp_le_one_iff.mpr ?_)
      have hnn : 0 ≤ (1 / ((n : ℝ) + 1)) / 2 * t ^ 2 := by positivity
      linarith
    · filter_upwards with t
      have h0 : Tendsto (fun n : ℕ => -((1 / ((n : ℝ) + 1)) / 2) * t ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using ((h1.div_const 2).neg).mul_const (t ^ 2)
      simpa using (Real.continuous_exp.tendsto 0 |>.comp h0).const_mul (fejerH τ t)
  exact ⟨hcont, hint, le_of_tendsto htend (Eventually.of_forall fun n => hdamped (1 / ((n : ℝ) + 1)) (by positivity))⟩

/-! ## 2. Poisson Chebyshev Inequality & Middle-Half Mass Lower Bound -/

/-- Exact Poisson variance `∑' y, p_u(y) * (y - u)^2 = u` for all `u ≥ 0`,
    and the resulting Chebyshev tail bound `∑_{y ∈ I} p_u(y) ≤ u / δ^2` whenever
    `|y - u| ≥ δ > 0` for all `y ∈ I`. -/
theorem poisson_chebyshev_sum_le {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (I : Finset ℕ)
    (hfar : ∀ y ∈ I, δ ≤ |(y : ℝ) - u|) :
    ∑ y ∈ I, poissonPmf u y ≤ u / δ ^ 2 := by
  have h0 := poissonPmf_hasSum_one hu
  have h1 := poissonPmf_hasSum_mean hu
  have h2_shift : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1))) (u ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    have h := h0.mul_left (u ^ 2); rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    unfold poissonPmf
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hvar : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) - u) ^ 2) u := by
    have hcomb := ((h2_shift.add h1).sub (h1.mul_right (2 * u))).add (h0.mul_right (u ^ 2))
    have hval : u ^ 2 + u - u * (2 * u) + 1 * u ^ 2 = u := by ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun y => by ring
  have hmul : δ ^ 2 * ∑ y ∈ I, poissonPmf u y ≤ u := by
    rw [Finset.mul_sum]
    calc ∑ y ∈ I, δ ^ 2 * poissonPmf u y
        ≤ ∑ y ∈ I, poissonPmf u y * ((y : ℝ) - u) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hsq : δ ^ 2 ≤ ((y : ℝ) - u) ^ 2 := by
            rw [← sq_abs ((y : ℝ) - u)]; exact pow_le_pow_left₀ hδ.le (hfar y hy) 2
          nlinarith [poissonPmf_nonneg hu y]
      _ ≤ ∑' y : ℕ, poissonPmf u y * ((y : ℝ) - u) ^ 2 :=
          hvar.summable.sum_le_tsum I fun y _ => mul_nonneg (poissonPmf_nonneg hu y) (sq_nonneg _)
      _ = u := hvar.tsum_eq
  rwa [le_div_iff₀' (sq_pos_of_pos hδ)]

/-- Asymptotic lower bound on `digammaWeight y`: `√y * digammaWeight y → cStar` as `y → ∞`.
    In particular, for every `δ > 0`, eventually `(cStar - δ) / √y ≤ digammaWeight y`. -/
theorem tendsto_sqrt_mul_digammaWeight :
    Tendsto (fun y : ℕ => Real.sqrt (y : ℝ) * digammaWeight y) atTop (nhds cStar) := by
  -- For `y ≥ 1`, `digammaWeight y = exp(y ψ(y) - y) / y!`,
  -- and `stirlingSeq y = y! / (√(2 y) * (y / e)^y) → √π` (`Stirling.tendsto_stirlingSeq_sqrt_pi`).
  -- Thus `√y * digammaWeight y = exp(y ψ(y) - y log y) / (√2 * stirlingSeq y)`!
  -- By `binet_digamma_nat`, `y ψ(y) - y log y = -1/2 - y ∫_0^∞ binetH v * exp(-y v) dv ∈ [-1/2 - 1/(12 y), -1/2]`,
  -- so `exp(y ψ(y) - y log y) → exp(-1/2) = 1 / √e`!
  -- Hence `√y * digammaWeight y → 1 / (√e * √2 * √π) = cStar`!
  have h1 : Tendsto (fun y : ℕ => Real.exp ((y : ℝ) * realDigamma (y : ℝ) - (y : ℝ) * Real.log (y : ℝ)))
      atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
    refine (Real.continuous_exp.tendsto (-(1 / 2 : ℝ))).comp ?_
    have hsub_zero : Tendsto (fun y : ℕ => (y : ℝ) * realDigamma (y : ℝ) - (y : ℝ) * Real.log (y : ℝ) - -(1 / 2 : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun y : ℕ => (1 : ℝ) / (6 * ((y : ℝ) + 1))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with y hy
        have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
        have hbinet := binet_digamma_nat hy
        have hint_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) :=
          setIntegral_nonneg measurableSet_Ioi fun v hv =>
            mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le
        have hint_le : ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) ≤ 1 / (12 * (y : ℝ) ^ 2) := by
          have hdom : IntegrableOn (fun v : ℝ => (1 / 12 : ℝ) * (v ^ 1 * Real.exp (-(y : ℝ) * v))) (Ioi 0) volume :=
            (integrableOn_pow_mul_exp_neg_mul_Ioi (x := (y : ℝ)) hy_pos 1).const_mul (1 / 12 : ℝ)
          have hmono := setIntegral_mono_on (integrableOn_binetH_mul_exp (x := (y : ℝ)) hy_pos) hdom measurableSet_Ioi
            fun v hv => by
              rw [pow_one]
              have hmul := mul_le_mul_of_nonneg_right (binetH_le hv) (Real.exp_pos (-(y : ℝ) * v)).le
              linarith
          have hval : ∫ v in Ioi (0 : ℝ), v ^ 1 * Real.exp (-(y : ℝ) * v) = (1 : ℝ) / (y : ℝ) ^ 2 := by
            simpa using integral_pow_mul_exp_neg_mul_Ioi (x := (y : ℝ)) hy_pos 1
          rw [integral_const_mul, hval] at hmono
          refine hmono.trans_eq ?_; ring
        have hdiff : (y : ℝ) * realDigamma (y : ℝ) - (y : ℝ) * Real.log (y : ℝ) - -(1 / 2 : ℝ) =
            -(y : ℝ) * ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) := by
          rw [hbinet]; field_simp [hy_pos.ne']; ring
        have hnn_prod : 0 ≤ (y : ℝ) * ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) :=
          mul_nonneg hy_pos.le hint_nn
        rw [Real.norm_eq_abs, hdiff, neg_mul, abs_neg, abs_of_nonneg hnn_prod]
        have hmul : (y : ℝ) * ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(y : ℝ) * v) ≤ 1 / (12 * (y : ℝ)) := by
          have h := mul_le_mul_of_nonneg_left hint_le hy_pos.le
          refine h.trans_eq ?_; field_simp [hy_pos.ne']
        refine hmul.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        linarith
      · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (6 : ℝ)
        rw [zero_div] at h
        exact h.congr fun y => by field_simp
    simpa using hsub_zero.add_const (-(1 / 2 : ℝ))
  have h2 : Tendsto (fun y : ℕ => Real.sqrt 2 * Stirling.stirlingSeq y) atTop (nhds (Real.sqrt 2 * Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
  have hdiv := h1.div h2 (by positivity)
  have hlim_eq : Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt 2 * Real.sqrt Real.pi) = cStar := by
    unfold cStar
    have hexp : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, ← Real.exp_neg]
    rw [hexp, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : Real.sqrt Real.pi ≠ 0 := by positivity
    have h3 : Real.sqrt (Real.exp 1) ≠ 0 := by positivity
    field_simp
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with y hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have hy_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  simp only [digammaWeight, Stirling.stirlingSeq]
  have hpow : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) =
      Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
    rw [Real.exp_sub, div_pow, ← Real.exp_nat_mul, mul_one,
      show Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) ^ (m + 1) by
        rw [mul_comm, ← Real.rpow_def_of_pos hy_pos, Real.rpow_natCast]]
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hexp_split : Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) =
      Real.exp (((m + 1 : ℕ) : ℝ) * realDigamma ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) *
      Real.exp (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.div_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hsqrt hpow hexp_split ⊢
  rw [hsqrt, hpow, hexp_split]
  have hne1 : Real.sqrt 2 ≠ 0 := by positivity
  have hne2 : Real.sqrt ((m : ℝ) + 1) ≠ 0 := by positivity
  have hne3 : (((m + 1).factorial : ℝ)) ≠ 0 := by positivity
  have hne4 : Real.exp (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - ((m : ℝ) + 1)) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp

/-- Elementary integral lower bound for `∑_{y = a}^b 1 / √y ≥ 2 (√(b + 1) - √a)` for `1 ≤ a ≤ b`. -/
lemma sum_inv_sqrt_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) ≤
      ∑ y ∈ Finset.Icc a b, (Real.sqrt (y : ℝ))⁻¹ := by
  have hstep : ∀ y : ℕ, 1 ≤ y → 2 * (Real.sqrt ((y + 1 : ℕ) : ℝ) - Real.sqrt (y : ℝ)) ≤ (Real.sqrt (y : ℝ))⁻¹ := by
    intro y hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrt_pos : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr hy_pos
    have hrt1_pos : 0 < Real.sqrt ((y + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : (Real.sqrt ((y + 1 : ℕ) : ℝ) - Real.sqrt (y : ℝ)) *
        (Real.sqrt ((y + 1 : ℕ) : ℝ) + Real.sqrt (y : ℝ)) = 1 := by
      have h1 : Real.sqrt ((y + 1 : ℕ) : ℝ) ^ 2 = (y : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have h2 : Real.sqrt (y : ℝ) ^ 2 = (y : ℝ) := Real.sq_sqrt hy_pos.le
      nlinarith
    have hge : 2 * Real.sqrt (y : ℝ) ≤ Real.sqrt ((y + 1 : ℕ) : ℝ) + Real.sqrt (y : ℝ) := by
      have : Real.sqrt (y : ℝ) ≤ Real.sqrt ((y + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      linarith
    rw [inv_eq_one_div, le_div_iff₀ hrt_pos]
    have hnn : 0 ≤ Real.sqrt ((y + 1 : ℕ) : ℝ) - Real.sqrt (y : ℝ) := by
      have : Real.sqrt (y : ℝ) ≤ Real.sqrt ((y + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      linarith
    nlinarith
  -- Telescope `2 * (√(b+1) - √a) = ∑_{y ∈ Icc a b} 2 * (√(y+1) - √y)`:
  have htel : ∑ y ∈ Finset.Icc a b, 2 * (Real.sqrt ((y + 1 : ℕ) : ℝ) - Real.sqrt (y : ℝ)) =
      2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [show Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      ring
  rw [← htel]
  exact Finset.sum_le_sum fun y hy => hstep y (ha.trans (Finset.mem_Icc.mp hy).1)

set_option maxHeartbeats 400000 in
/-- **Middle-Half Mass Lower Bound (Corollary 1, Step 3):**
    Fix `λ₀ ≥ 0`, `hρ : DigammaInfDivInput`, `hLM : LapidothMoserInput lam₀`, and `δ > 0`.
    There exist `B₀ ≥ 1000` and `ε₀ > 0` such that for all `A ≥ 1` with `B := A + λ₀ ≥ B₀`,
    every `opt : ShamaiOptimizer lam₀ A`, and every feasible finite input `(pts', w')` on `[0, A]`
    with capacity gap `C_A - I(P'; W) ≤ ε` (`0 ≤ ε ≤ ε₀`),
    `((√3 - 1) * cStar - δ) * √B ≤ ∑_{u'_i ∈ [B/4, 3B/4]} e^{C_A} w'_i`. -/
theorem middle_half_mass_lower_bound (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀)
    (hLM : LapidothMoserInput lam₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B₀ ε₀ : ℝ), 1000 ≤ B₀ ∧ 0 < ε₀ ∧
      ∀ {A ε : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (hε0 : 0 ≤ ε) (hε : ε ≤ ε₀)
        (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
        (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')),
        dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ ε →
        ((Real.sqrt 3 - 1) * cStar - δ) * Real.sqrt (A + lam₀) ≤
          ∑ i ∈ Finset.univ.filter (fun i => (A + lam₀) / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * (A + lam₀) / 4),
            Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := by
  obtain ⟨B₁, C₁, C₂, C₃, hB₁, hC₁, hC₂, hC₃, hbulk⟩ := lemma2_part3_full hρ hlam
  -- From `tendsto_sqrt_mul_digammaWeight`: eventually `(cStar - δ / 8) ≤ √y * q(y)`!
  have hq_ev : ∀ᶠ y : ℕ in atTop, cStar - δ / 8 ≤ Real.sqrt (y : ℝ) * digammaWeight y := by
    have h := tendsto_sqrt_mul_digammaWeight.eventually (Ici_mem_nhds (by linarith : cStar - δ / 8 < cStar))
    exact h
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hq_ev
  -- From `hLM.tendsto_exp_cap_div_sqrt`: eventually `exp(C_A) / √(A + lam₀) ≤ 3 * cStar`!
  have hLM_ev : ∀ᶠ A : ℝ in atTop, Real.exp (dtpcCapNats lam₀ A A) / Real.sqrt (A + lam₀) ≤ 3 * cStar := by
    have hcStar_pos : 0 < cStar := by unfold cStar; positivity
    exact hLM.exp_cap_div_sqrt_tendsto.eventually (Iic_mem_nhds (by linarith : 2 * cStar < 3 * cStar))
  obtain ⟨A_LM, hA_LM⟩ := eventually_atTop.mp hLM_ev
  -- Choose `ε₀` small enough that `3 * cStar * (2 * √ε₀) ≤ δ / 4`!
  have hcStar_pos : 0 < cStar := by unfold cStar; positivity
  set ε₀ : ℝ := (δ / (24 * cStar)) ^ 2
  have hε₀_pos : 0 < ε₀ := by positivity
  -- Choose `B₀` large enough for all asymptotic margins!
  set B₀ : ℝ := max (max B₁ (max (A_LM + lam₀ + 1) (10 * (Y₀ : ℝ) + 10000)))
    (max ((8 * C₃ * cStar / δ + 1) ^ 12) (max ((48 * cStar / δ + 1) ^ 4) ((64 * cStar / δ + 1) ^ 4)))
  refine ⟨B₀, ε₀, le_trans hB₁ ((le_max_left _ _).trans (le_max_left _ _)), hε₀_pos, ?_⟩
  intro A ε hA hB hε0 hε opt k' pts' hpts' w' hgap
  set B : ℝ := A + lam₀
  have hB_pos : 0 < B := by
    have : 1000 ≤ B := le_trans (le_trans hB₁ ((le_max_left _ _).trans (le_max_left _ _))) hB
    linarith
  have hB_B1 : B₁ ≤ B := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hB
  have hA_ge_LM : A_LM ≤ A := by
    have : A_LM + lam₀ + 1 ≤ B :=
      le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hB
    dsimp [B] at this; linarith
  have hB_Y0 : 10 * (Y₀ : ℝ) + 10000 ≤ B :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) hB
  have hB_C3 : (8 * C₃ * cStar / δ + 1) ^ 12 ≤ B :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hB
  have hB_rt : (48 * cStar / δ + 1) ^ 4 ≤ B :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hB
  have hB_64 : (64 * cStar / δ + 1) ^ 4 ≤ B :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hB
  have hA_pos : 0 < A := by linarith
  -- Inner count window `I_in = [⌈B/4 + B^{3/4}⌉, ⌊3B/4 - B^{3/4}⌋]`:
  set a : ℕ := Nat.ceil (B / 4 + B ^ (3 / 4 : ℝ))
  set b : ℕ := Nat.floor (3 * B / 4 - B ^ (3 / 4 : ℝ))
  let I_in : Finset ℕ := Finset.Icc a b
  have hB34_le : B ^ (3 / 4 : ℝ) ≤ B / 10 := by
    have h1 : (10 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
      have : (10 : ℝ) ^ 4 ≤ B := by linarith
      have h := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast 10 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hprod : B ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) = B := by
      rw [← Real.rpow_add hB_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
  have ha_ge1 : 1 ≤ a := by
    dsimp [a]; exact Nat.ceil_pos.mpr (by positivity)
  have hab : a ≤ b := by
    have h1 : (a : ℝ) < B / 4 + B ^ (3 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 3 * B / 4 - B ^ (3 / 4 : ℝ) - 1 < (b : ℝ) := by linarith [Nat.lt_floor_add_one (3 * B / 4 - B ^ (3 / 4 : ℝ))]
    have : (a : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast this
  -- Step 1: Chebyshev bound `∑_{y ∈ I_in} Q'(y) ≤ P'([B/4, 3B/4]) + B^(-1/2)`!
  let M_set := Finset.univ.filter (fun i : Fin k' => B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4)
  have hcheb_global : ∑ y ∈ I_in, outputPmf lam₀ pts' w' y ≤
      (∑ i ∈ M_set, w'.pmf i) + B ^ (-(1 / 2 : ℝ)) := by
    unfold outputPmf
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin k', w'.pmf i * ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y ≤
        (if i ∈ M_set then w'.pmf i else 0) + w'.pmf i * B ^ (-(1 / 2 : ℝ)) := by
      intro i
      by_cases hi : i ∈ M_set
      · simp only [hi, ↓reduceIte]
        have h1 : ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y ≤ 1 := by
          have hs := poissonPmf_hasSum_one (add_nonneg (hpts' i).1 hlam)
          calc ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y
              ≤ ∑' y : ℕ, poissonPmf (pts' i + lam₀) y :=
                hs.summable.sum_le_tsum I_in fun y _ => poissonPmf_nonneg (add_nonneg (hpts' i).1 hlam) y
            _ = 1 := hs.tsum_eq
        have h2 : 0 ≤ w'.pmf i * B ^ (-(1 / 2 : ℝ)) := mul_nonneg (w'.nonneg i) (Real.rpow_nonneg hB_pos.le _)
        nlinarith [w'.nonneg i]
      · simp only [hi, ↓reduceIte, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (w'.nonneg i)
        have hfar : ∀ y ∈ I_in, B ^ (3 / 4 : ℝ) ≤ |(y : ℝ) - (pts' i + lam₀)| := by
          intro y hy
          have hylo : B / 4 + B ^ (3 / 4 : ℝ) ≤ (y : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
          have hyhi : (y : ℝ) ≤ 3 * B / 4 - B ^ (3 / 4 : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by linarith))
          have hnot : ¬ (B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4) := fun h =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rw [not_and_or, not_le, not_le] at hnot
          have hB34_pos : 0 < B ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hB_pos _
          rcases hnot with hlt | hgt
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg (by linarith)]; linarith
        have hch := poisson_chebyshev_sum_le (add_nonneg (hpts' i).1 hlam) (Real.rpow_pos_of_pos hB_pos _) I_in hfar
        have huB : pts' i + lam₀ ≤ B := by dsimp [B]; linarith [(hpts' i).2]
        calc ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y
            ≤ (pts' i + lam₀) / (B ^ (3 / 4 : ℝ)) ^ 2 := hch
          _ ≤ B / (B ^ (3 / 4 : ℝ)) ^ 2 := div_le_div_of_nonneg_right huB (sq_nonneg _)
          _ = B ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast (B ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hB_pos.le,
                show B / B ^ ((3 / 4 : ℝ) * (2 : ℕ)) = B ^ (1 : ℝ) / B ^ ((3 / 4 : ℝ) * (2 : ℕ)) by rw [Real.rpow_one],
                ← Real.rpow_sub hB_pos]
              congr 1; norm_num
    calc ∑ i : Fin k', ∑ y ∈ I_in, w'.pmf i * poissonPmf (pts' i + lam₀) y
        = ∑ i : Fin k', w'.pmf i * ∑ y ∈ I_in, poissonPmf (pts' i + lam₀) y :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin k', ((if i ∈ M_set then w'.pmf i else 0) + w'.pmf i * B ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i ∈ M_set, w'.pmf i) + B ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter,
            show Finset.univ.filter (fun i => i ∈ M_set) = M_set by ext i; simp,
            ← Finset.sum_mul, w'.sum_one, one_mul]
  -- Step 2: Multiply by `e^{C_A}` and transfer from `q'` to `q_A` to `q`!
  have hl1 := l1_output_diff_le_two_sqrt_eps hlam hA_pos hε0 opt pts' hpts' w' hgap
  have hq'_ge_qA : (∑ y ∈ I_in, opt.rescaledQ y) - Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε) ≤
      ∑ y ∈ I_in, Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y := by
    have hdiff : ∑ y ∈ I_in, (opt.optQ y - outputPmf lam₀ pts' w' y) ≤ 2 * Real.sqrt ε := by
      calc ∑ y ∈ I_in, (opt.optQ y - outputPmf lam₀ pts' w' y)
          ≤ ∑ y ∈ I_in, |outputPmf lam₀ pts' w' y - opt.optQ y| :=
            Finset.sum_le_sum fun y _ => by rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ ∑' y : ℕ, |outputPmf lam₀ pts' w' y - opt.optQ y| :=
            hl1.1.sum_le_tsum I_in fun y _ => abs_nonneg _
        _ ≤ 2 * Real.sqrt ε := hl1.2
    have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (dtpcCapNats lam₀ A A)).le
    rw [Finset.mul_sum] at hmul
    have hrewrite : ∑ y ∈ I_in, Real.exp (dtpcCapNats lam₀ A A) * (opt.optQ y - outputPmf lam₀ pts' w' y) =
        (∑ y ∈ I_in, opt.rescaledQ y) - ∑ y ∈ I_in, Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ pts' w' y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by unfold ShamaiOptimizer.rescaledQ; ring
    linarith
  -- Step 3: `∑_{y ∈ I_in} q_A(y) ≥ (1 - C₃ B^(-1/12)) * ∑_{y ∈ I_in} q(y)`!
  have hqA_ge_q : (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * ∑ y ∈ I_in, digammaWeight y ≤
      ∑ y ∈ I_in, opt.rescaledQ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hylo : (1 / 100 : ℝ) * B ≤ (y : ℝ) := by
      have : B / 4 + B ^ (3 / 4 : ℝ) ≤ (y : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
      linarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
    have hyhi : (y : ℝ) ≤ (94 / 100 : ℝ) * B := by
      have : (y : ℝ) ≤ 3 * B / 4 - B ^ (3 / 4 : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).2).trans (Nat.floor_le (by linarith))
      linarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
    have h1 := ((hbulk hA hB_B1 opt).2.2 y hylo hyhi).1
    have h2 := (abs_le.mp h1).1
    have hq_pos := digammaWeight_pos y
    have h3 : 1 - C₃ * B ^ (-(1 / 12 : ℝ)) ≤ opt.rescaledQ y / digammaWeight y := by linarith
    exact (le_div_iff₀ hq_pos).mp h3
  -- Step 4: `∑_{y ∈ I_in} q(y) ≥ (cStar - δ / 8) * 2 * (√(b + 1) - √a) ≥ ((√3 - 1) * cStar - δ / 2) * √B`!
  have hq_sum_lb : ((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B ≤ ∑ y ∈ I_in, digammaWeight y := by
    have h1 : (cStar - δ / 8) * ∑ y ∈ I_in, (Real.sqrt (y : ℝ))⁻¹ ≤ ∑ y ∈ I_in, digammaWeight y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hy_ge : Y₀ ≤ y := by
        have hylo : B / 4 ≤ (y : ℝ) := by
          have : B / 4 + B ^ (3 / 4 : ℝ) ≤ (y : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hy).1)
          linarith [Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)]
        have : (Y₀ : ℝ) ≤ (y : ℝ) := by linarith
        exact_mod_cast this
      have hq := hY₀ y hy_ge
      have hy_pos : 0 < y := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (Finset.mem_Icc.mp hy).1
      have hrt : 0 < Real.sqrt (y : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hy_pos)
      rw [← div_eq_mul_inv, div_le_iff₀ hrt]; linarith only [hq]
    have h2 := sum_inv_sqrt_ge ha_ge1 hab
    -- Bound `2 * (√(b + 1) - √a) ≥ (√3 - 1) * √B - 8 * B^(1/4)`:
    have hdiff_rt : (Real.sqrt 3 - 1) * Real.sqrt B - 8 * B ^ (1 / 4 : ℝ) ≤
        2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (a : ℝ)) := by
      have ha_rt : Real.sqrt (a : ℝ) ≤ Real.sqrt B / 2 + 2 * B ^ (1 / 4 : ℝ) := by
        have ha_le : (a : ℝ) ≤ B / 4 + 2 * B ^ (3 / 4 : ℝ) := by
          have h1 : (a : ℝ) < B / 4 + B ^ (3 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) ≤ B ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          linarith
        have hsq : (Real.sqrt B / 2 + 2 * B ^ (1 / 4 : ℝ)) ^ 2 ≥ B / 4 + 2 * B ^ (3 / 4 : ℝ) := by
          have hprod : Real.sqrt B * B ^ (1 / 4 : ℝ) = B ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; congr 1; norm_num
          rw [add_sq, div_pow, Real.sq_sqrt hB_pos.le]
          have hnn : 0 ≤ (2 * B ^ (1 / 4 : ℝ)) ^ 2 := sq_nonneg _
          nlinarith
        exact (Real.sqrt_le_sqrt ha_le).trans ((Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq (by positivity)).le)
      have hb_rt : Real.sqrt 3 * Real.sqrt B / 2 - 2 * B ^ (1 / 4 : ℝ) ≤ Real.sqrt ((b + 1 : ℕ) : ℝ) := by
        have hb_ge : 3 * B / 4 - B ^ (3 / 4 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.lt_floor_add_one _).le
        have hsq : (Real.sqrt 3 * Real.sqrt B / 2 - 2 * B ^ (1 / 4 : ℝ)) ^ 2 ≤ 3 * B / 4 - B ^ (3 / 4 : ℝ) := by
          have hprod : Real.sqrt B * B ^ (1 / 4 : ℝ) = B ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; congr 1; norm_num
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h3ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
          have hB14_sq : (B ^ (1 / 4 : ℝ)) ^ 2 = B ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
          have h4B12 : 4 * B ^ (1 / 2 : ℝ) ≤ B ^ (3 / 4 : ℝ) := by
            have h1 : (4 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
              have : (4 : ℝ) ^ 4 ≤ B := by linarith
              have h := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
              rw [← Real.rpow_natCast 4 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
                show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
              exact h
            have h2 : B ^ (1 / 2 : ℝ) * B ^ (1 / 4 : ℝ) = B ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hB_pos]; congr 1; norm_num
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hB_pos (1 / 2 : ℝ)).le
            linarith only [h2, hmul]
          have hexp : (Real.sqrt 3 * Real.sqrt B / 2 - 2 * B ^ (1 / 4 : ℝ)) ^ 2 =
              3 * B / 4 - 2 * Real.sqrt 3 * B ^ (3 / 4 : ℝ) + 4 * B ^ (1 / 2 : ℝ) := by
            rw [sub_sq, div_pow, mul_pow, hsq3, Real.sq_sqrt hB_pos.le, mul_pow, hB14_sq]
            have hcross : 2 * (Real.sqrt 3 * Real.sqrt B / 2) * (2 * B ^ (1 / 4 : ℝ)) =
                2 * Real.sqrt 3 * (Real.sqrt B * B ^ (1 / 4 : ℝ)) := by ring
            rw [hcross, hprod]; ring
          have h3b : 2 * B ^ (3 / 4 : ℝ) ≤ 2 * Real.sqrt 3 * B ^ (3 / 4 : ℝ) := by
            have := mul_le_mul_of_nonneg_right h3ge1 (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hB_pos (3 / 4 : ℝ)).le)
            linarith only [this]
          rw [hexp]; linarith only [h4B12, h3b]
        have hnn : 0 ≤ Real.sqrt 3 * Real.sqrt B / 2 - 2 * B ^ (1 / 4 : ℝ) := by
          have h1 : B ^ (1 / 4 : ℝ) ≤ Real.sqrt B / 10 := by
            have h10 : (10 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
              have : (10 : ℝ) ^ 4 ≤ B := by linarith
              have h := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
              rw [← Real.rpow_natCast 10 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
                show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
              exact h
            have h2 : B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) = Real.sqrt B := by
              rw [← Real.rpow_add hB_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
            have hmul := mul_le_mul_of_nonneg_left h10 (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)).le
            linarith only [h2, hmul]
          have h3ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
          have hmul := mul_le_mul_of_nonneg_right h3ge1 (Real.sqrt_pos.mpr hB_pos).le
          rw [one_mul] at hmul
          linarith only [h1, hmul, Real.sqrt_nonneg B]
        exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt (hsq.trans hb_ge))
      linarith
    have h8_le : 8 * cStar * B ^ (1 / 4 : ℝ) ≤ (δ / 8) * Real.sqrt B := by
      have h1 : 64 * cStar / δ ≤ B ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hB_64 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        linarith
      have h2 : B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) = Real.sqrt B := by
        rw [← Real.rpow_add hB_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
      have h3 : 64 * cStar ≤ B ^ (1 / 4 : ℝ) * δ := (div_le_iff₀ hδ).mp h1
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)).le
      have h5 : B ^ (1 / 4 : ℝ) * δ * B ^ (1 / 4 : ℝ) = δ * Real.sqrt B := by
        rw [mul_right_comm, h2]; ring
      linarith only [h4, h5]
    -- Note if `cStar - δ / 8 ≤ 0`, then `(√3 - 1) cStar - δ / 2 < 0` so the LHS is negative!
    by_cases hc : cStar - δ / 8 ≤ 0
    · have h3le : Real.sqrt 3 - 1 ≤ 1 := by
        have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hmul1 : (Real.sqrt 3 - 1) * cStar ≤ cStar := by
        have := mul_le_mul_of_nonneg_right h3le hcStar_pos.le; linarith only [this]
      have hlhs_neg : ((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hmul1, hc, hδ]) (Real.sqrt_nonneg B)
      exact hlhs_neg.trans (Finset.sum_nonneg fun y _ => (digammaWeight_pos y).le)
    · push Not at hc
      have h3le : Real.sqrt 3 - 1 ≤ 1 := by
        have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_left (hdiff_rt.trans h2) hc.le
      have hterm1 : (Real.sqrt 3 - 1) * (δ / 8) * Real.sqrt B ≤ (δ / 8) * Real.sqrt B := by
        have := mul_le_mul_of_nonneg_right h3le (mul_nonneg (by linarith only [hδ] : 0 ≤ δ / 8) (Real.sqrt_nonneg B))
        linarith only [this]
      have hterm2 : (cStar - δ / 8) * (8 * B ^ (1 / 4 : ℝ)) ≤ 8 * cStar * B ^ (1 / 4 : ℝ) := by
        have : 0 ≤ (δ / 8) * (8 * B ^ (1 / 4 : ℝ)) := by positivity
        linarith only [this]
      have hcomb : ((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B ≤
          (cStar - δ / 8) * ((Real.sqrt 3 - 1) * Real.sqrt B - 8 * B ^ (1 / 4 : ℝ)) := by
        have heq : (cStar - δ / 8) * ((Real.sqrt 3 - 1) * Real.sqrt B - 8 * B ^ (1 / 4 : ℝ)) =
            (Real.sqrt 3 - 1) * cStar * Real.sqrt B - (Real.sqrt 3 - 1) * (δ / 8) * Real.sqrt B -
            (cStar - δ / 8) * (8 * B ^ (1 / 4 : ℝ)) := by ring
        have hpos_δ : 0 ≤ δ * Real.sqrt B := mul_nonneg hδ.le (Real.sqrt_nonneg B)
        linarith only [heq, hterm1, hterm2, h8_le, hpos_δ]
      exact (hcomb.trans hmul).trans h1
  -- Step 5: Combine everything!
  have hLM_bd : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt B := by
    have h1 := hA_LM A hA_ge_LM
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)).mp h1
  have hC3_small : C₃ * B ^ (-(1 / 12 : ℝ)) * cStar ≤ δ / 8 := by
    have h1 : 8 * C₃ * cStar / δ ≤ B ^ (1 / 12 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hB_C3 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
      rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (12 : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      linarith
    rw [Real.rpow_neg hB_pos.le]
    have h2 : 8 * C₃ * cStar ≤ B ^ (1 / 12 : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    have hpos := Real.rpow_pos_of_pos hB_pos (1 / 12 : ℝ)
    have h3 : C₃ * cStar / B ^ (1 / 12 : ℝ) ≤ δ / 8 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith only [h2]
    linarith only [h3, show C₃ * (B ^ (1 / 12 : ℝ))⁻¹ * cStar = C₃ * cStar / B ^ (1 / 12 : ℝ) by ring]
  have hε_small : Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε) ≤ (δ / 4) * Real.sqrt B := by
    have hrt : Real.sqrt ε ≤ δ / (24 * cStar) :=
      (Real.sqrt_le_sqrt hε).trans (Real.sqrt_sq (by positivity)).le
    have h1 : Real.exp (dtpcCapNats lam₀ A A) * (2 * Real.sqrt ε) ≤
        (3 * cStar * Real.sqrt B) * (2 * (δ / (24 * cStar))) :=
      mul_le_mul hLM_bd (by linarith) (by positivity) (by positivity)
    refine h1.trans_eq ?_; field_simp [hcStar_pos.ne']; ring
  have hcheb_small : Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ)) ≤ (δ / 8) * Real.sqrt B := by
    have h1 : 24 * cStar / δ ≤ Real.sqrt B := by
      have h := Real.rpow_le_rpow (by positivity) hB_rt (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have h2 : B ^ (1 / 4 : ℝ) ≤ Real.sqrt B := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h24 : 24 * cStar / δ ≤ 48 * cStar / δ :=
        div_le_div_of_nonneg_right (by linarith only [hcStar_pos]) hδ.le
      linarith only [h, h2, h24]
    have h2 : Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ)) ≤ 3 * cStar := by
      have hinv : Real.sqrt B * B ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; simp
      calc Real.exp (dtpcCapNats lam₀ A A) * B ^ (-(1 / 2 : ℝ))
          ≤ (3 * cStar * Real.sqrt B) * B ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hLM_bd (Real.rpow_nonneg hB_pos.le _)
        _ = 3 * cStar * (Real.sqrt B * B ^ (-(1 / 2 : ℝ))) := by ring
        _ = 3 * cStar := by rw [hinv, mul_one]
    have h3 : 24 * cStar ≤ Real.sqrt B * δ := (div_le_iff₀ hδ).mp h1
    linarith only [h2, h3]
  by_cases htriv : (Real.sqrt 3 - 1) * cStar - δ / 2 ≤ 0
  · have hlhs : ((Real.sqrt 3 - 1) * cStar - δ) * Real.sqrt B ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [htriv, hδ]) (Real.sqrt_nonneg B)
    exact hlhs.trans (Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (w'.nonneg i))
  · push Not at htriv
    have h3le : Real.sqrt 3 - 1 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have h1m_nn : 0 ≤ 1 - C₃ * B ^ (-(1 / 12 : ℝ)) := by
      have h3 : δ / 2 < cStar := by
        have hmul := mul_le_mul_of_nonneg_right h3le hcStar_pos.le
        linarith only [htriv, hmul]
      have hC3_le : C₃ * B ^ (-(1 / 12 : ℝ)) ≤ 1 / 4 := by
        have h1 : C₃ * B ^ (-(1 / 12 : ℝ)) * cStar ≤ (1 / 4) * cStar := by linarith only [hC3_small, h3]
        exact le_of_mul_le_mul_right h1 hcStar_pos
      linarith only [hC3_le]
    have hcheb_mul := mul_le_mul_of_nonneg_left hcheb_global (Real.exp_pos (dtpcCapNats lam₀ A A)).le
    rw [Finset.mul_sum, mul_add, Finset.mul_sum] at hcheb_mul
    have hqA_lb : (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * (((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B) ≤
        ∑ y ∈ I_in, opt.rescaledQ y :=
      (mul_le_mul_of_nonneg_left hq_sum_lb h1m_nn).trans hqA_ge_q
    have hprod_ge : ((Real.sqrt 3 - 1) * cStar - δ / 2 - δ / 8) * Real.sqrt B ≤
        (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * (((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B) := by
      have h1 : C₃ * B ^ (-(1 / 12 : ℝ)) * ((Real.sqrt 3 - 1) * cStar - δ / 2) ≤ δ / 8 := by
        have ha : (Real.sqrt 3 - 1) * cStar - δ / 2 ≤ cStar := by
          have := mul_le_mul_of_nonneg_right h3le hcStar_pos.le; linarith only [this, hδ]
        have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg hC₃.le (Real.rpow_nonneg hB_pos.le (-(1 / 12 : ℝ))))
        linarith only [hb, hC3_small]
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg B)
      have heq : (1 - C₃ * B ^ (-(1 / 12 : ℝ))) * (((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B) =
          ((Real.sqrt 3 - 1) * cStar - δ / 2) * Real.sqrt B -
          (C₃ * B ^ (-(1 / 12 : ℝ)) * ((Real.sqrt 3 - 1) * cStar - δ / 2)) * Real.sqrt B := by ring
      linarith only [heq, hmul]
    have hrtB_pos := Real.sqrt_nonneg B
    linarith only [hcheb_mul, hq'_ge_qA, hqA_lb, hprod_ge, hε_small, hcheb_small, hrtB_pos, hδ]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

