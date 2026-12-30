/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundAndTradeoff

/-!
# Corollary 1 (Intermediate Constant, eq. (28)) & Theorem 3 (Complete, eqs. (20)–(21))

Completes Handover Items **7** (`thm:a23-lower`) and **7b** (`cor:tradeoff` eq. (28)) of
`paper/poisson-channel-support-bounds/main.tex`:
1. `cor1_const_gt_0116`: certified inequality `(116 / 1000 : ℝ) < (√3 - 1) / (2π)`.
2. **`corollary1_intermediate_liminf_full`** (eq. (28)):
   when `log(1/ε_A) / log A → ∞` and `log(1/ε_A) / A^{1/3} → 0`,
   `liminf N_{ε_A}(λ₀, A) / √(A log(1/ε_A)) ≥ (√3 - 1) / (2π)`.
3. **`theorem3_a23_lower_full`** (eq. (20)):
   for every `λ₀ ≥ 0` and `β > 0`, `liminf #{atoms in [B/4, 3B/4]} / A^{2/3} ≥ c(β) > 0`.
4. **`theorem3_exact_lower_full`** (eq. (21)):
   for every `λ₀ ≥ 0`, `liminf #{opt atoms in [B/4, 3B/4]} / A^{2/3} ≥ c(∞) > 0.00057`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Corollary 1 Intermediate Constant (eq. (28)) -/

/-- Certified inequality `(116 / 1000 : ℝ) < (√3 - 1) / (2π)`. -/
theorem cor1_const_gt_0116 : (116 / 1000 : ℝ) < (Real.sqrt 3 - 1) / (2 * Real.pi) := by
  have hpi : Real.pi < 3142 / 1000 := by linarith [Real.pi_lt_d4]
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1732 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

private lemma tendsto_sqrt_atTop_t3 {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x => Real.sqrt (f x)) atTop atTop := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hf
  exact h.congr fun x => by dsimp only [Function.comp_apply]; rw [Real.sqrt_eq_rpow]

set_option maxHeartbeats 1200000 in
/-- **Corollary 1 (Intermediate-Regime Lower Constant, eq. (28)):**
    Fix `λ₀ ≥ 0`. If `ε : ℝ → ℝ` satisfies `0 < ε A < 1` eventually, `log(1/ε A) / log A → ∞`,
    and `log(1/ε A) / A^{1/3} → 0`, then for every `δ > 0`, eventually
    `((√3 - 1) / (2π) - δ) * √(A * log(1 / ε A)) ≤ minSupportEps lam₀ A A (ε A)`. -/
theorem corollary1_intermediate_liminf_full (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀)
    (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A))
    {ε : ℝ → ℝ}
    (hε_pos : ∀ᶠ A : ℝ in atTop, 0 < ε A ∧ ε A ≤ 1 / 2)
    (hε_log : Tendsto (fun A : ℝ => Real.log (1 / ε A) / Real.log A) atTop atTop)
    (hε_sub : Tendsto (fun A : ℝ => Real.log (1 / ε A) / A ^ ((1 : ℝ) / 3)) atTop (nhds 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop,
      ((Real.sqrt 3 - 1) / (2 * Real.pi) - δ) * Real.sqrt (A * Real.log (1 / ε A)) ≤
        (minSupportEps lam₀ A A (ε A) : ℝ) := by
  have hcStar_pos : 0 < cStar := by unfold cStar; positivity
  have h31_pos : 0 < Real.sqrt 3 - 1 := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  -- Choose small margin `η ∈ (0, 1/4)` and large `σ > 1` so `(1 - η)^3 / √κ ≥ 1 - δ / ((√3 - 1)/(2π))`!
  set C₀ := (Real.sqrt 3 - 1) / (2 * Real.pi)
  have hC0_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  set γ : ℝ := min (1 / 4) (δ / (12 * C₀))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  -- Choose `σ > 1` with `κ = σ^2 / (σ^2 - 1) ≤ (1 + γ)^2`, e.g., `σ = max 2 (1 / √γ + 1)`:
  set σ : ℝ := max 2 (1 / Real.sqrt γ + 1)
  have hσ_ge2 : 2 ≤ σ := le_max_left _ _
  have hσ_gt1 : 1 < σ := by linarith
  have hσ2_pos : 0 < σ ^ 2 - 1 := by nlinarith
  set κ : ℝ := σ ^ 2 / (σ ^ 2 - 1)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_le : κ ≤ 1 + γ := by
    dsimp only [κ]
    rw [div_le_iff₀ hσ2_pos]
    have h1 : 1 / Real.sqrt γ ≤ σ - 1 := by linarith [le_max_right 2 (1 / Real.sqrt γ + 1)]
    have h2 : 1 / γ ≤ (σ - 1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rwa [div_pow, one_pow, Real.sq_sqrt hγ_pos.le] at this
    have h3 : 1 ≤ γ * (σ - 1) ^ 2 := (div_le_iff₀ hγ_pos).mp h2 |> fun h => by linarith
    have h4 : (σ - 1) ^ 2 ≤ σ ^ 2 - 1 := by nlinarith
    nlinarith
  have hsqrt_κ_le : Real.sqrt κ ≤ 1 + γ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg γ]⟩
  -- Pull Theorem 2, Reference Deconv, Middle-Half Mass, and LM bounds:
  obtain ⟨B₀_f, C_f, hB0_f, hCf_pos, hflat_all⟩ := theorem2_exp_flatness_full hρ hlam
  obtain ⟨B₁_ref, _, href_all⟩ := reference_deconv_integral_le hρ hlam (δ := γ * cStar / 2) (by positivity)
  obtain ⟨B₀_m, ε₀_m, _, hε0_m, hmass_all⟩ :=
    middle_half_mass_lower_bound hρ hlam hLM (δ := γ * (Real.sqrt 3 - 1) * cStar) (by positivity)
  obtain ⟨A_LM, hA_LM⟩ := eventually_atTop.mp
    (hLM.exp_cap_div_sqrt_tendsto.eventually (Iic_mem_nhds (by linarith : 2 * cStar < 3 * cStar)))
  set a₀ : ℝ := 1 / 100000
  -- Choose `2 κ τ^2 = (1/2) ℓ - log B` (as in `main.tex` line 533)!
  have hev_ℓ_big : ∀ᶠ A : ℝ in atTop, 4 * Real.log (A + lam₀) / γ ≤ Real.log (1 / ε A) := by
    have hratio : Tendsto (fun A : ℝ => Real.log (A + lam₀) / Real.log A) atTop (nhds 1) := by
      have h1 : ∀ᶠ A : ℝ in atTop, Real.log (A + lam₀) / Real.log A ≤ 1 + Real.log 2 / Real.log A := by
        filter_upwards [eventually_ge_atTop (max 2 lam₀)] with A hA
        have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
        have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
        have hle : A + lam₀ ≤ 2 * A := by linarith [le_max_right 2 lam₀]
        have hlog_le : Real.log (A + lam₀) ≤ Real.log 2 + Real.log A := by
          rw [← Real.log_mul (by norm_num) (by linarith)]; exact Real.log_le_log (by linarith) hle
        rw [div_le_iff₀ hlogA, add_mul, one_mul, div_mul_cancel₀ _ hlogA.ne']; linarith
      have h2 : ∀ᶠ A : ℝ in atTop, 1 ≤ Real.log (A + lam₀) / Real.log A := by
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with A hA
        have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
        rw [one_le_div hlogA]; exact Real.log_le_log (by linarith) (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop |>.const_add 1) h2 h1
    filter_upwards [hε_log.eventually_ge_atTop (8 / γ), hratio.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop (2 : ℝ)] with A h1 h2 hA2
    have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlogA] at h1
    rw [div_le_iff₀ hlogA] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 / γ by positivity)
    have hEq : 4 / γ * (2 * Real.log A) = 8 / γ * Real.log A := by ring
    have hEq2 : 4 * Real.log (A + lam₀) / γ = 4 / γ * Real.log (A + lam₀) := by ring
    linarith
  have hev_ℓ_small : ∀ᶠ A : ℝ in atTop, Real.log (1 / ε A) ≤ (a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) := by
    filter_upwards [hε_sub.eventually (Iic_mem_nhds (show (0 : ℝ) < a₀ / 2 by positivity)),
      eventually_ge_atTop (1 : ℝ)] with A h1 hA1
    have hA_pos : 0 < A := by linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hA_pos _)] at h1
    have hAB : A ^ (1 / 3 : ℝ) ≤ (A + lam₀) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hA_pos.le (by linarith) (by norm_num)
    nlinarith [show (0 : ℝ) < a₀ / 2 by positivity]
  have hev_ε_small : ∀ᶠ A : ℝ in atTop, ε A ≤ ε₀_m := by
    filter_upwards [hε_pos, hev_ℓ_big, eventually_ge_atTop (max 2 (Real.exp (Real.log (1 / ε₀_m) + 1)))] with A hεp hℓ hA
    have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
    have hlog_ge : Real.log (1 / ε₀_m) + 1 ≤ Real.log A :=
      (Real.le_log_iff_exp_le (by linarith)).mpr ((le_max_right _ _).trans hA)
    have hlogB : Real.log A ≤ Real.log (A + lam₀) := Real.log_le_log (by linarith) (by linarith)
    have h4 : Real.log (1 / ε₀_m) ≤ Real.log (1 / ε A) := by
      have h4γ : (1 : ℝ) ≤ 4 / γ := by rw [le_div_iff₀ hγ_pos]; linarith
      have hlogA_nn : 0 ≤ Real.log (A + lam₀) := Real.log_nonneg (by linarith)
      have h1 : Real.log (A + lam₀) ≤ 4 * Real.log (A + lam₀) / γ := by
        rw [le_div_iff₀ hγ_pos]; nlinarith
      linarith
    have hexp := Real.exp_le_exp.mpr h4
    rw [Real.exp_log (div_pos one_pos hε0_m), Real.exp_log (div_pos one_pos hεp.1), one_div, one_div] at hexp
    exact (inv_le_inv₀ hε0_m hεp.1).mp hexp
  have hev_err : ∀ᶠ A : ℝ in atTop,
      let B := A + lam₀
      1 ≤ A ∧ B₀_f ≤ B ∧ B₁_ref ≤ B ∧ B₀_m ≤ B ∧ A_LM ≤ A ∧
      2200 / Real.sqrt B ≤ (γ * cStar * Real.pi / 6) ∧
      2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
        Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) * B ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 ∧
      2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar) *
        B ^ (-(1 / 2 : ℝ)) * B ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 ∧
      4 * σ * Real.sqrt Real.pi * (260 * Real.sqrt B) *
        Real.exp ((a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / (4 * (σ ^ 2 - 1))) * B ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 := by
    have h1 : ∀ᶠ A : ℝ in atTop, 1 ≤ A ∧ B₀_f ≤ A + lam₀ ∧ B₁_ref ≤ A + lam₀ ∧ B₀_m ≤ A + lam₀ ∧ A_LM ≤ A := by
      filter_upwards [eventually_ge_atTop (max (max 1 (max B₀_f B₁_ref)) (max B₀_m A_LM))] with A hA
      exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hA,
        by linarith [(((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA],
        by linarith [(((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA],
        by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hA],
        ((le_max_right _ _).trans (le_max_right _ _)).trans hA⟩
    have h2 : ∀ᶠ A : ℝ in atTop, 2200 / Real.sqrt (A + lam₀) ≤ γ * cStar * Real.pi / 6 :=
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop_t3 (tendsto_id.atTop_add tendsto_const_nhds))).eventually
        (Iic_mem_nhds (by positivity))
    have h3 : ∀ᶠ A : ℝ in atTop,
        2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f * (A + lam₀) ^ (5 / 2 : ℝ) *
          Real.exp (-(a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ)) * (A + lam₀) ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 := by
      have ht_u : Tendsto (fun A : ℝ => (A + lam₀) ^ (1 / 3 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_id.atTop_add tendsto_const_nhds)
      have ht_exp : Tendsto (fun u : ℝ => u ^ (8 : ℕ) * Real.exp (-(a₀ / 2) * u)) atTop (nhds 0) := by
        have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
          (Tendsto.const_mul_atTop (show (0 : ℝ) < a₀ / 2 by positivity) tendsto_id)).div_const ((a₀ / 2) ^ (8 : ℕ))
        rw [zero_div] at h
        exact h.congr fun u => by
          dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, ← neg_mul]
          field_simp [show a₀ / 2 ≠ 0 by positivity]; dsimp only [a₀]; ring
      have ht0 := (ht_exp.comp ht_u).const_mul (2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f)
      rw [mul_zero] at ht0
      filter_upwards [h1, ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < γ * cStar * Real.pi / 6))] with A h1A hA3
      have hB_pos : 0 < A + lam₀ := by linarith [h1A.1]
      have hpow : (A + lam₀) ^ (5 / 2 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ) = ((A + lam₀) ^ (1 / 3 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_add hB_pos, ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
      dsimp only [Function.comp_apply] at hA3
      calc _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f *
              (((A + lam₀) ^ (5 / 2 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ)) * Real.exp (-(a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ))) := by ring
        _ = _ := by rw [hpow]
        _ ≤ γ * cStar * Real.pi / 6 := hA3
    have h4 : ∀ᶠ A : ℝ in atTop,
        2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar) *
          (A + lam₀) ^ (-(1 / 2 : ℝ)) * (A + lam₀) ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 := by
      have ht := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := lam₀)))).const_mul
        (2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar))
      rw [mul_zero] at ht
      filter_upwards [h1, ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < γ * cStar * Real.pi / 6))] with A h1A hA4
      have hB_pos : 0 < A + lam₀ := by linarith [h1A.1]
      have hpow : (A + lam₀) ^ (-(1 / 2 : ℝ)) * (A + lam₀) ^ (1 / 6 : ℝ) = (A + lam₀) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hB_pos]; congr 1; norm_num
      dsimp only [Function.comp_apply, id_eq] at hA4
      rw [mul_assoc _ ((A + lam₀) ^ (-(1 / 2 : ℝ))), hpow]; exact hA4
    have h5 : ∀ᶠ A : ℝ in atTop,
        4 * σ * Real.sqrt Real.pi * (260 * Real.sqrt (A + lam₀)) *
          Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / (4 * (σ ^ 2 - 1))) *
          (A + lam₀) ^ (1 / 6 : ℝ) ≤ γ * cStar * Real.pi / 6 := by
      set c_tail := 1 / (8 * (σ ^ 2 - 1))
      have hct_pos : 0 < c_tail := by dsimp only [c_tail]; positivity
      have ht_u : Tendsto (fun A : ℝ => Real.sqrt (A + lam₀)) atTop atTop :=
        tendsto_sqrt_atTop_t3 (tendsto_id.atTop_add tendsto_const_nhds)
      have ht_exp : Tendsto (fun u : ℝ => u ^ (2 : ℕ) * Real.exp (-c_tail * u)) atTop (nhds 0) := by
        have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop hct_pos tendsto_id)).div_const (c_tail ^ (2 : ℕ))
        rw [zero_div] at h
        exact h.congr fun u => by dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, ← neg_mul]; field_simp [hct_pos.ne']
      have ht0 := (ht_exp.comp ht_u).const_mul (4 * σ * Real.sqrt Real.pi * 260)
      rw [mul_zero] at ht0
      have hdom : ∀ᶠ A : ℝ in atTop, (a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) ≤ c_tail * Real.sqrt (A + lam₀) := by
        have ht_r := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := lam₀)))
        filter_upwards [h1, ht_r.eventually_ge_atTop ((a₀ / 2) / c_tail)] with A h1A hA'
        have hB_pos : 0 < A + lam₀ := by linarith [h1A.1]
        have hrt : Real.sqrt (A + lam₀) = (A + lam₀) ^ (1 / 3 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
        dsimp only [Function.comp_apply, id_eq] at hA'
        rw [div_le_iff₀ hct_pos] at hA'
        rw [hrt]; nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
      filter_upwards [h1, hdom, ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < γ * cStar * Real.pi / 6))] with A h1A hdA hA5
      have hB1 : 1 ≤ A + lam₀ := by linarith [h1A.1]
      have hB16 : (A + lam₀) ^ (1 / 6 : ℝ) ≤ Real.sqrt (A + lam₀) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      have hexp : Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / (4 * (σ ^ 2 - 1))) ≤
          Real.exp (-c_tail * Real.sqrt (A + lam₀)) := by
        apply Real.exp_le_exp.mpr
        have hEq : Real.sqrt (A + lam₀) / (4 * (σ ^ 2 - 1)) = 2 * (c_tail * Real.sqrt (A + lam₀)) := by
          dsimp only [c_tail]; field_simp [hσ2_pos.ne']; ring
        rw [hEq]; linarith [hdA]
      dsimp only [Function.comp_apply] at hA5
      calc _ = 4 * σ * Real.sqrt Real.pi * 260 *
              ((Real.sqrt (A + lam₀) * (A + lam₀) ^ (1 / 6 : ℝ)) *
                Real.exp ((a₀ / 2) * (A + lam₀) ^ (1 / 3 : ℝ) - Real.sqrt (A + lam₀) / (4 * (σ ^ 2 - 1)))) := by ring
        _ ≤ 4 * σ * Real.sqrt Real.pi * 260 *
              (Real.sqrt (A + lam₀) ^ (2 : ℕ) * Real.exp (-c_tail * Real.sqrt (A + lam₀))) := by
            rw [sq (Real.sqrt (A + lam₀))]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hB16 (Real.sqrt_nonneg (A + lam₀))) hexp (Real.exp_pos _).le (by positivity))
              (by positivity)
        _ ≤ γ * cStar * Real.pi / 6 := hA5
    filter_upwards [h1, h2, h3, h4, h5] with A h1A h2A h3A h4A h5A
    exact ⟨h1A.1, h1A.2.1, h1A.2.2.1, h1A.2.2.2.1, h1A.2.2.2.2, h2A, h3A, h4A, h5A⟩
  -- Assemble the lower bound eventually as `A → ∞`!
  filter_upwards [hε_pos, hev_ℓ_big, hev_ℓ_small, hev_ε_small, hev_err, eventually_ge_atTop (100 : ℝ)] with A hεp hℓ_big hℓ_sm hε_sm herr hA100
  obtain ⟨hA1, hB_f, hB_ref, hB_m, hA_LM', h2A, h3A, h4A, h5A⟩ := herr
  set B := A + lam₀
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hA_pos : 0 < A := by linarith
  set ℓ := Real.log (1 / ε A)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by dsimp [B]; linarith)
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ_big
  have h2κτ2_pos : 0 < (1 / 2 : ℝ) * ℓ - Real.log B := by
    have h1 : 4 * Real.log B ≤ γ * ℓ := by
      have := (div_le_iff₀ hγ_pos).mp hℓ_big
      dsimp only [B, ℓ]; linarith
    nlinarith
  set τ : ℝ := Real.sqrt (((1 / 2 : ℝ) * ℓ - Real.log B) / (2 * κ))
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have h2κτ2 : 2 * κ * τ ^ 2 = (1 / 2 : ℝ) * ℓ - Real.log B := by
    dsimp only [τ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hκ_pos.ne']
  have hτ_ge1 : 1 ≤ τ := by
    refine Real.one_le_sqrt.mpr ?_
    rw [one_le_div (by positivity)]
    have h1 : 4 * Real.log B ≤ γ * ℓ := by
      have := (div_le_iff₀ hγ_pos).mp hℓ_big
      dsimp only [B, ℓ]; linarith
    have hlogB_ge4 : 4 ≤ Real.log B := by
      have : Real.exp 4 ≤ B := by
        have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have h := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
        rw [← Real.exp_nat_mul] at h; norm_num at h; dsimp [B]; linarith
      exact (Real.le_log_iff_exp_le hB_pos).mpr this
    nlinarith
  have hτ_le_B16 : τ ≤ B ^ (1 / 6 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
    norm_num; dsimp only [a₀] at hℓ_sm
    have hκ_ge1 : 1 ≤ κ := by dsimp only [κ]; rw [one_le_div hσ2_pos]; linarith
    nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
  obtain ⟨opt⟩ := hOpt A hA1
  have hLM_bd : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt B := by
    have h := hA_LM A hA_LM'; rwa [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)] at h
  set S_eps : Set ℕ := { k : ℕ | ∃ (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧ (∑ i : Fin k, w.pmf i * pts i) ≤ A ∧
    dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts w ≤ ε A }
  have hne : S_eps.Nonempty := by
    obtain ⟨k', pts', w', hpts', hmean, hgap, _⟩ :=
      proposition1_eps_capacity_support_bound hlam hA_pos hA_pos.le le_rfl hεp.1 hεp.2
    exact ⟨k', pts', w', hpts', hmean, hgap⟩
  set k' := minSupportEps lam₀ A A (ε A)
  have hmem : k' ∈ S_eps := Nat.sInf_mem hne
  obtain ⟨pts', w', hpts', _, hgap⟩ := hmem
  have hmass := hmass_all hA1 hB_m hεp.1.le hε_sm opt pts' hpts' w' hgap
  obtain ⟨hflat_opt, _⟩ := hflat_all (A := A) hA1 hB_f opt
  have hatom : ∀ u₀ : ℝ, B / 4 ≤ u₀ → u₀ ≤ 3 * B / 4 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
        Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i ≤ (1 + 2 * γ) * cStar * (Real.pi / τ) := by
    intro u₀ hu1 hu2
    set θ := u₀ / B
    have hθ1 : (1 / 4 : ℝ) ≤ θ := (le_div_iff₀ hB_pos).mpr (by linarith)
    have hθ2 : θ ≤ 3 / 4 := (div_le_iff₀ hB_pos).mpr (by linarith)
    have hz_eq : rootCoord u₀ = 2 * Real.sqrt (θ * B) := by
      unfold rootCoord; dsimp only [θ]; rw [div_mul_cancel₀ u₀ hB_pos.ne']
    have hz1 : Real.sqrt B ≤ rootCoord u₀ := by
      rw [hz_eq, Real.sqrt_mul (by linarith)]
      have : (1 / 2 : ℝ) ≤ Real.sqrt θ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      nlinarith [Real.sqrt_nonneg B]
    have hz2 : rootCoord u₀ ≤ Real.sqrt (3 * B) := by
      rw [hz_eq]
      have : 4 * (θ * B) ≤ 3 * B := by dsimp only [θ]; rw [div_mul_cancel₀ _ hB_pos.ne']; linarith
      have hrt := Real.sqrt_le_sqrt this
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at hrt
      exact hrt
    have hflat_u := (hflat_opt hθ1 hθ2).2.2; rw [← hz_eq] at hflat_u
    obtain ⟨hG_sup, hG_loc⟩ := local_l2_and_sup_G_bound hρ hlam hA1 hεp.1.le hCf_pos hLM_bd opt pts' hpts' w' hgap hu1 hu2 hflat_u
    have hdeconv := deconv_atom_mass_bound hρ hlam hA_pos hτ_pos hσ_gt1 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
      (by positivity) (by unfold cStar; positivity) pts' w' hG_sup hG_loc
    have href := href_all hB_ref hz1 hz2 hτ_pos hσ_gt1
    have hl2 := (l2_deconvKernel_le hτ_pos hσ_gt1).2
    have htail := tail_l1_deconvKernel_le hτ_pos hσ_gt1 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
    have hK_rt : Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) ≤
        Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hl2
      have hexp_sq : Real.exp (4 * κ * τ ^ 2) = Real.exp (2 * κ * τ ^ 2) ^ (2 : ℕ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [Real.sqrt_mul (by positivity), hexp_sq, Real.sqrt_sq (Real.exp_pos _).le] at h1
      exact h1
    have hkH_ge : a₀ * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) * gammaWeightH θ θ := by
      have hH := gammaWeightH_diag_gt_00125 hθ1 hθ2
      have hk_ge : (9 / 10000 : ℝ) * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) := by
        have h1 := Nat.sub_one_lt_floor ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ))
        have hB24 : (10 : ℝ) ^ 24 ≤ B := hB0_f.trans hB_f
        have hB13 : (10 : ℝ) ^ 8 ≤ B ^ (1 / 3 : ℝ) := by
          have ha := Real.rpow_le_rpow (by positivity) hB24 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
          rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num)] at ha; norm_num at ha ⊢; exact ha
        unfold gammaWeightK; linarith
      dsimp only [a₀]; nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
    have he1 : 2200 / (τ ^ 2 * Real.sqrt B) ≤ (γ * cStar * Real.pi / 6) / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ_pos]
      have hmul := mul_le_mul_of_nonneg_left h2A (Real.sqrt_nonneg B)
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hB_pos).ne'] at hmul
      have hτ_le_sq : τ ≤ τ ^ 2 := by nlinarith only [hτ_ge1]
      calc 2200 * τ ≤ (Real.sqrt B * (γ * cStar * Real.pi / 6)) * τ := mul_le_mul_of_nonneg_right hmul hτ_pos.le
        _ ≤ (Real.sqrt B * (γ * cStar * Real.pi / 6)) * τ ^ 2 := mul_le_mul_of_nonneg_left hτ_le_sq (by positivity)
        _ = (γ * cStar * Real.pi / 6) * (τ ^ 2 * Real.sqrt B) := by ring
    have he2 : 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) *
        (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) ≤
        (γ * cStar * Real.pi / 6) / τ := by
      rw [le_div_iff₀ hτ_pos]
      have hexp : Real.exp (2 * κ * τ ^ 2) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) ≤
          Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
      calc _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
              (Real.exp (2 * κ * τ ^ 2) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) * τ := by ring
        _ ≤ 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.sqrt C_f * B ^ (5 / 2 : ℝ) *
              Real.exp (-(a₀ / 2) * B ^ (1 / 3 : ℝ)) * B ^ (1 / 6 : ℝ) := by gcongr
        _ ≤ γ * cStar * Real.pi / 6 := h3A
    have he3 : 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) *
        (12 * cStar * Real.sqrt B * Real.sqrt (ε A)) ≤ (γ * cStar * Real.pi / 6) / τ := by
      rw [le_div_iff₀ hτ_pos]
      have hcancel : Real.exp (2 * κ * τ ^ 2) * (Real.sqrt B * Real.sqrt (ε A)) = B ^ (-(1 / 2 : ℝ)) := by
        rw [h2κτ2, Real.exp_sub, Real.exp_log hB_pos]
        have hε_rt : Real.sqrt (ε A) = (Real.exp ((1 / 2 : ℝ) * ℓ))⁻¹ := by
          have hlog : ℓ = -Real.log (ε A) := by
            dsimp only [ℓ]; rw [Real.log_div one_ne_zero hεp.1.ne', Real.log_one, zero_sub]
          rw [hlog, ← Real.exp_neg, Real.sqrt_eq_rpow]
          calc ε A ^ ((1 : ℝ) / 2) = Real.exp (Real.log (ε A)) ^ ((1 : ℝ) / 2) := by rw [Real.exp_log hεp.1]
            _ = Real.exp (Real.log (ε A) * (1 / 2)) := by rw [← Real.exp_mul]
            _ = Real.exp (-((1 / 2 : ℝ) * -Real.log (ε A))) := by congr 1; ring
        rw [hε_rt, Real.sqrt_eq_rpow, Real.rpow_neg hB_pos.le]
        have hB1 : B = B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hB_pos]; norm_num
        have hne1 : Real.exp ((1 / 2 : ℝ) * ℓ) ≠ 0 := (Real.exp_pos _).ne'
        have hne2 : B ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
        calc Real.exp ((1 / 2 : ℝ) * ℓ) / B * (B ^ (1 / 2 : ℝ) * (Real.exp ((1 / 2 : ℝ) * ℓ))⁻¹)
            = (Real.exp ((1 / 2 : ℝ) * ℓ) * (Real.exp ((1 / 2 : ℝ) * ℓ))⁻¹) * (B ^ (1 / 2 : ℝ) / B) := by ring
          _ = 1 * (B ^ (1 / 2 : ℝ) / (B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ))) := by rw [mul_inv_cancel₀ hne1, ← hB1]
          _ = (B ^ (1 / 2 : ℝ))⁻¹ := by field_simp [hne2]
      calc _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar) *
              (Real.exp (2 * κ * τ ^ 2) * (Real.sqrt B * Real.sqrt (ε A))) * τ := by ring
        _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar) *
              B ^ (-(1 / 2 : ℝ)) * τ := by rw [hcancel]
        _ ≤ 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (12 * cStar) *
              B ^ (-(1 / 2 : ℝ)) * B ^ (1 / 6 : ℝ) := by gcongr
        _ ≤ γ * cStar * Real.pi / 6 := h4A
    have he4 : 2 * (∫ t in {t : ℝ | B ^ (1 / 4 : ℝ) ≤ |t|}, |deconvKernel τ σ t|) * (260 * Real.sqrt B) ≤
        (γ * cStar * Real.pi / 6) / τ := by
      rw [le_div_iff₀ hτ_pos]
      have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
      rw [hB12] at htail
      calc _ ≤ 2 * (2 * σ * Real.sqrt Real.pi * Real.exp (2 * κ * τ ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1)))) * (260 * Real.sqrt B) * τ := by gcongr
        _ ≤ 4 * σ * Real.sqrt Real.pi * (260 * Real.sqrt B) *
              Real.exp ((a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / (4 * (σ ^ 2 - 1))) * B ^ (1 / 6 : ℝ) := by
            have hexp : Real.exp (2 * κ * τ ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1))) ≤
                Real.exp ((a₀ / 2) * B ^ (1 / 3 : ℝ) - Real.sqrt B / (4 * (σ ^ 2 - 1))) :=
              Real.exp_le_exp.mpr (by linarith)
            calc _ = 4 * σ * Real.sqrt Real.pi * (260 * Real.sqrt B) *
                    Real.exp (2 * κ * τ ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1))) * τ := by ring
              _ ≤ _ := by gcongr
        _ ≤ γ * cStar * Real.pi / 6 := h5A
    have hloc_split : 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) *
        (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
          12 * cStar * Real.sqrt B * Real.sqrt (ε A)) ≤ (γ * cStar * Real.pi / 3) / τ := by
      calc 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ σ t) ^ 2) *
            (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
              12 * cStar * Real.sqrt B * Real.sqrt (ε A))
          ≤ 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) *
            (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
              12 * cStar * Real.sqrt B * Real.sqrt (ε A)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) *
              (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ))) +
            2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ ^ 2) *
              (12 * cStar * Real.sqrt B * Real.sqrt (ε A)) := by rw [mul_add]
        _ ≤ (γ * cStar * Real.pi / 6) / τ + (γ * cStar * Real.pi / 6) / τ := add_le_add he2 he3
        _ = (γ * cStar * Real.pi / 3) / τ := by ring
    have hcomb_rhs : (cStar + γ * cStar / 2) * (Real.pi / τ) + (γ * cStar * Real.pi / 6) / τ +
        (γ * cStar * Real.pi / 3) / τ + (γ * cStar * Real.pi / 6) / τ ≤ (1 + 2 * γ) * cStar * (Real.pi / τ) := by
      have hEq : (cStar + γ * cStar / 2) * (Real.pi / τ) + (γ * cStar * Real.pi / 6) / τ +
          (γ * cStar * Real.pi / 3) / τ + (γ * cStar * Real.pi / 6) / τ =
          (1 + 7 * γ / 6) * cStar * (Real.pi / τ) := by ring
      rw [hEq]; gcongr; linarith
    linarith
  have hcard_ge := card_ge_mass_div_max_atom (show 0 < (1 + 2 * γ) * cStar * (Real.pi / τ) by positivity) pts' w' hmass hatom
  have hcard_le : (((Finset.univ.filter (fun i : Fin k' => B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4)).image
      (fun i => pts' i + lam₀)).card : ℝ) ≤ (k' : ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
  -- Lower bound `τ ≥ (1 - γ) * √(ℓ / (4 κ))`:
  have hτ_lb : (1 - γ) / (2 * (1 + γ)) * Real.sqrt ℓ ≤ τ := by
    have h1 : (1 - γ) ^ 2 * (ℓ / 2) ≤ (1 / 2 : ℝ) * ℓ - Real.log B := by
      have h2 : 4 * Real.log B ≤ γ * ℓ := by
        have := (div_le_iff₀ hγ_pos).mp hℓ_big
        dsimp only [B, ℓ]; linarith
      nlinarith
    have h2 : ((1 - γ) / (2 * Real.sqrt κ) * Real.sqrt ℓ) ^ 2 ≤ ((1 / 2 : ℝ) * ℓ - Real.log B) / (2 * κ) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hℓ_pos.le, div_mul_eq_mul_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1, hκ_pos]
    have h3 : (1 - γ) / (2 * Real.sqrt κ) * Real.sqrt ℓ ≤ τ :=
      (Real.le_sqrt_of_sq_le h2)
    have h4 : (1 - γ) / (2 * (1 + γ)) ≤ (1 - γ) / (2 * Real.sqrt κ) :=
      div_le_div_of_nonneg_left (by linarith only [hγ_le]) (by positivity) (by linarith only [hsqrt_κ_le])
    exact (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg ℓ)).trans h3
  have hdiv_eq : (((Real.sqrt 3 - 1) * cStar - γ * (Real.sqrt 3 - 1) * cStar) * Real.sqrt B) / ((1 + 2 * γ) * cStar * (Real.pi / τ)) =
      (1 - γ) / (1 + 2 * γ) * ((Real.sqrt 3 - 1) / Real.pi) * (τ * Real.sqrt B) := by
    field_simp [hcStar_pos.ne', Real.pi_pos.ne', hτ_pos.ne', show 1 + 2 * γ ≠ 0 by positivity]
  have hconst_ge : C₀ - δ ≤ (1 - γ) ^ 2 / ((1 + 2 * γ) * (1 + γ)) * C₀ := by
    have h1 : 1 - 12 * γ ≤ (1 - γ) ^ 2 / ((1 + 2 * γ) * (1 + γ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hγ_pos, hγ_le, sq_nonneg γ, mul_nonneg hγ_pos.le (sq_nonneg γ)]
    have h2 : 12 * γ * C₀ ≤ δ := by
      have : γ ≤ δ / (12 * C₀) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
    nlinarith only [h1, h2, hC0_pos]
  have hrt_le : Real.sqrt (A * ℓ) ≤ Real.sqrt ℓ * Real.sqrt B := by
    rw [Real.sqrt_mul hA_pos.le, mul_comm]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [B]; linarith)) (Real.sqrt_nonneg _)
  have hfinal : (C₀ - δ) * Real.sqrt (A * ℓ) ≤ (1 - γ) / (1 + 2 * γ) * ((Real.sqrt 3 - 1) / Real.pi) * (τ * Real.sqrt B) := by
    have h1γ_nn : 0 ≤ 1 - γ := by linarith only [hγ_le]
    calc (C₀ - δ) * Real.sqrt (A * ℓ)
        ≤ ((1 - γ) ^ 2 / ((1 + 2 * γ) * (1 + γ)) * C₀) * (Real.sqrt ℓ * Real.sqrt B) := by
          by_cases hneg : C₀ - δ ≤ 0
          · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)).trans (by positivity)
          · exact mul_le_mul hconst_ge hrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (1 - γ) / (1 + 2 * γ) * ((Real.sqrt 3 - 1) / Real.pi) * (((1 - γ) / (2 * (1 + γ)) * Real.sqrt ℓ) * Real.sqrt B) := by
          dsimp only [C₀]; field_simp [Real.pi_pos.ne', show 1 + γ ≠ 0 by positivity, show 1 + 2 * γ ≠ 0 by positivity]
      _ ≤ (1 - γ) / (1 + 2 * γ) * ((Real.sqrt 3 - 1) / Real.pi) * (τ * Real.sqrt B) := by gcongr
  linarith

/-! ## 2. Theorem 3 (Complete `Ω(A^{2/3})` Lower Bound, eqs. (20)–(21)) -/

/-- Limiting integrand `f_β(ξ) = √(min(2 · 10^{-3} · H_{ξ^2}(ξ^2), β))` of Theorem 3 (eq. (20)). -/
noncomputable def theorem3IntegrandBeta (β ξ : ℝ) : ℝ :=
  Real.sqrt (min (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ ^ 2) (ξ ^ 2)) β)

lemma theorem3IntegrandBeta_antitoneOn (β : ℝ) :
    AntitoneOn (theorem3IntegrandBeta β) (Icc (1 / 2 : ℝ) (Real.sqrt 3 / 2)) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  unfold theorem3IntegrandBeta
  apply Real.sqrt_le_sqrt
  apply min_le_min_right
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : 0 < ξ₁ ^ 2 := by nlinarith [hξ₁.1]
  have h2 : ξ₁ ^ 2 ≤ ξ₂ ^ 2 := pow_le_pow_left₀ (by linarith [hξ₁.1]) hle 2
  have h3 : ξ₂ ^ 2 ≤ 7 / 8 := by
    have h := pow_le_pow_left₀ (by linarith [hξ₂.1]) hξ₂.2 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith
  exact gammaWeightH_diag_antitone h1 h2 h3

lemma theorem3ConstBeta_eq_inf {β : ℝ} (hβ : 1 ≤ β) :
    theorem3ConstBeta β = theorem3ConstInf := by
  unfold theorem3ConstBeta theorem3ConstInf
  congr 1; refine intervalIntegral.integral_congr fun ξ hξ => ?_
  have hba : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  rw [uIcc_of_le hba] at hξ
  unfold theorem3Integrand
  have h1 : (1 / 4 : ℝ) ≤ ξ ^ 2 := by nlinarith [hξ.1]
  have h2 : ξ ^ 2 ≤ 3 / 4 := by
    have h := pow_le_pow_left₀ (by linarith [hξ.1]) hξ.2 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith
  have hlt := gammaWeightH_diag_lt_125 h1 h2
  rw [min_eq_left (by linarith)]

set_option maxHeartbeats 2400000 in
/-- **Theorem 3 (Complete, eq. (20)):**
    Fix `λ₀ ≥ 0`, `β > 0`, and `δ > 0`. Eventually as `A → ∞`, for every feasible finite input
    `(k', pts', w')` on `[0, A]` with capacity gap `C_A - I(P'; W) ≤ exp(-β A^{1/3})`,
    the number of distinct support points in `[B/4, 3B/4]` is at least `(c(β) - δ) * A^{2/3}`. -/
theorem theorem3_a23_lower_full (hρ : DigammaInfDivInput) {lam₀ β δ : ℝ}
    (hlam : 0 ≤ lam₀) (hβ : 0 < β) (hδ : 0 < δ)
    (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A)) :
    ∀ᶠ A : ℝ in atTop,
      ∀ {k' : ℕ} (pts' : Fin k' → ℝ) (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')),
        dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ Real.exp (-β * A ^ ((1 : ℝ) / 3)) →
        (theorem3ConstBeta β - δ) * A ^ ((2 : ℝ) / 3) ≤
          (((Finset.univ.filter (fun i : Fin k' =>
              (A + lam₀) / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * (A + lam₀) / 4)).image
            (fun i => pts' i + lam₀)).card : ℝ) := by
  have hcStar_pos : 0 < cStar := by unfold cStar; positivity
  set L_int := Real.sqrt 3 / 2 - 1 / 2
  have hL_pos : 0 < L_int := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    dsimp only [L_int]; linarith
  -- Step 1: Choose `N ≥ 1` large enough that the right-endpoint Riemann sum of `f_β` on `[1/2, √3/2]`
  -- is within `δ / 4` of `theorem3ConstBeta β`!
  -- Because `f_β` is antitone on `[1/2, √3/2]`, `∫ f_β - rightRiemannSum(N) ≤ (f_β(1/2) - f_β(√3/2)) * L_int / N`!
  set f := theorem3IntegrandBeta β
  have hf_anti := theorem3IntegrandBeta_antitoneOn β
  have hf_min_pos : 0 < f (Real.sqrt 3 / 2) := by
    unfold f theorem3IntegrandBeta
    refine Real.sqrt_pos.mpr (lt_min ?_ hβ)
    have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]; linarith [gammaWeightH_diag_gt_00125 (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) le_rfl]
  have hf_max_nn : 0 ≤ f (1 / 2) := Real.sqrt_nonneg _
  set N : ℕ := max 1 (Nat.ceil (4 * (f (1 / 2) + 1) * L_int / (Real.pi * δ)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let ξ : ℕ → ℝ := fun j => 1 / 2 + (j : ℝ) * L_int / (N : ℝ)
  have hξ_mem : ∀ j ≤ N, ξ j ∈ Icc (1 / 2 : ℝ) (Real.sqrt 3 / 2) := fun j hj => by
    dsimp only [ξ]
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    constructor
    · have : 0 ≤ (j : ℝ) * L_int / (N : ℝ) := by positivity
      linarith
    · have : (j : ℝ) * L_int / (N : ℝ) ≤ L_int := by rw [div_le_iff₀ hN_pos]; nlinarith
      dsimp only [L_int] at this; linarith
  have hriemann : theorem3ConstBeta β - δ / 4 ≤
      (1 / Real.pi) * ∑ j ∈ Finset.range N, (L_int / (N : ℝ)) * f (ξ (j + 1)) := by
    -- On each subinterval `[ξ j, ξ (j+1)]`, `f t ≤ f (ξ j)` (antitone), so
    -- `∫_{ξ j}^{ξ (j+1)} f ≤ (L_int / N) * f (ξ j)`. Summing over `j ∈ range N` gives
    -- `∫ f - ∑ (L_int/N) f(ξ (j+1)) ≤ (L_int / N) * (f (1/2) - f (√3/2)) ≤ π δ / 4`!
    have hcont : ContinuousOn f (Icc (1 / 2) (Real.sqrt 3 / 2)) := by
      intro x hx
      have hx0 : 0 < x ^ 2 := by nlinarith [hx.1]
      unfold f theorem3IntegrandBeta gammaWeightH
      have hinner : ContinuousAt (fun x : ℝ => 2 * (1 / 1000 : ℝ) *
          (Real.log (x ^ 2 / (7 / 8 : ℝ)) + (7 / 8 - x ^ 2) / x ^ 2)) x :=
        continuousAt_const.mul ((((continuousAt_id.pow 2).div_const _).log (div_pos hx0 (by norm_num)).ne').add
          ((continuousAt_const.sub (continuousAt_id.pow 2)).div (continuousAt_id.pow 2) hx0.ne'))
      have hmin : ContinuousAt (fun x : ℝ => Real.sqrt (min (2 * (1 / 1000 : ℝ) *
          (Real.log (x ^ 2 / (7 / 8 : ℝ)) + (7 / 8 - x ^ 2) / x ^ 2)) β)) x :=
        ContinuousAt.sqrt (continuous_min.continuousAt.comp (hinner.prodMk continuousAt_const))
      exact hmin.continuousWithinAt
    have hsplit_int : ∫ x in (1 / 2 : ℝ)..(Real.sqrt 3 / 2), f x =
        ∑ j ∈ Finset.range N, ∫ x in ξ j..ξ (j + 1), f x := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := ξ) (f := f) (n := N)
        (fun j hj => by
          have hdiff : ξ (j + 1) - ξ j = L_int / (N : ℝ) := by dsimp only [ξ]; push_cast; ring
          have hpos_d : 0 < L_int / (N : ℝ) := by positivity
          have hle_j : ξ j ≤ ξ (j + 1) := by linarith only [hdiff, hpos_d]
          have hsub : uIcc (ξ j) (ξ (j + 1)) ⊆ Icc (1 / 2) (Real.sqrt 3 / 2) := by
            rw [uIcc_of_le hle_j]
            exact fun x hx => ⟨(hξ_mem j (by omega)).1.trans hx.1, hx.2.trans (hξ_mem (j + 1) (by omega)).2⟩
          exact (hcont.mono hsub).intervalIntegrable (μ := volume))
      have hξ0 : ξ 0 = 1 / 2 := by simp [ξ]
      have hξN : ξ N = Real.sqrt 3 / 2 := by
        dsimp only [ξ, L_int]; rw [mul_div_cancel_left₀ _ hN_pos.ne']; ring
      rw [hξ0, hξN] at hsum; exact hsum.symm
    have hle_left : ∑ j ∈ Finset.range N, ∫ x in ξ j..ξ (j + 1), f x ≤
        ∑ j ∈ Finset.range N, (L_int / (N : ℝ)) * f (ξ j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hdiff : ξ (j + 1) - ξ j = L_int / (N : ℝ) := by dsimp only [ξ]; push_cast; ring
      have hpos_d : 0 < L_int / (N : ℝ) := by positivity
      have hle_j : ξ j ≤ ξ (j + 1) := by linarith only [hdiff, hpos_d]
      have hsub : uIcc (ξ j) (ξ (j + 1)) ⊆ Icc (1 / 2) (Real.sqrt 3 / 2) := by
        rw [uIcc_of_le hle_j]; exact fun x hx => ⟨(hξ_mem j (by omega)).1.trans hx.1, hx.2.trans (hξ_mem (j + 1) (by omega)).2⟩
      have h1 := intervalIntegral.integral_mono_on hle_j
        ((hcont.mono hsub).intervalIntegrable (μ := volume)) intervalIntegrable_const
        (fun x hx => hf_anti (hξ_mem j (by omega)) ⟨(hξ_mem j (by omega)).1.trans hx.1, hx.2.trans (hξ_mem (j + 1) (by omega)).2⟩ hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hdiff : ξ (j + 1) - ξ j = L_int / (N : ℝ) := by dsimp only [ξ]; push_cast; ring
      rwa [hdiff] at h1
    have htele : (∑ j ∈ Finset.range N, (L_int / (N : ℝ)) * f (ξ j)) -
        (∑ j ∈ Finset.range N, (L_int / (N : ℝ)) * f (ξ (j + 1))) =
        (L_int / (N : ℝ)) * (f (1 / 2) - f (Real.sqrt 3 / 2)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
      congr 1
      have hsum_tel := Finset.sum_range_sub' (fun j => f (ξ j)) N
      have hξ0 : ξ 0 = 1 / 2 := by simp [ξ]
      have hξN : ξ N = Real.sqrt 3 / 2 := by dsimp only [ξ, L_int]; rw [mul_div_cancel_left₀ _ hN_pos.ne']; ring
      rw [hξ0, hξN] at hsum_tel; linarith [Finset.sum_sub_distrib (s := Finset.range N) (f := fun j => f (ξ j)) (g := fun j => f (ξ (j + 1)))]
    have hN_ge : 4 * (f (1 / 2) + 1) * L_int / (Real.pi * δ) ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (4 * (f (1 / 2) + 1) * L_int / (Real.pi * δ)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_right 1 _
      exact (Nat.le_ceil _).trans h1
    have herr_riem : (L_int / (N : ℝ)) * (f (1 / 2) - f (Real.sqrt 3 / 2)) ≤ Real.pi * δ / 4 := by
      rw [div_le_iff₀ (by positivity)] at hN_ge
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      nlinarith
    change (1 / Real.pi) * (∫ x in (1 / 2 : ℝ)..(Real.sqrt 3 / 2), f x) - δ / 4 ≤ _
    rw [hsplit_int, one_div, inv_mul_eq_div, inv_mul_eq_div, sub_le_iff_le_add,
      div_le_iff₀ Real.pi_pos, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne']
    linarith
  -- Step 2: Choose small margin `γ > 0` and large `σ > 1`, and apply `subinterval_mass_lower_bound` + `deconv_atom_mass_bound`
  -- on each of the `N` subintervals `[ξ_j^2 B, ξ_{j+1}^2 B]`!
  set C_riem := (1 / Real.pi) * ∑ j ∈ Finset.range N, (L_int / (N : ℝ)) * f (ξ (j + 1))
  have hCriem_nn : 0 ≤ C_riem := by
    dsimp only [C_riem]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  set γ : ℝ := min (1 / 8) (δ / (10 * (C_riem + 1)))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have h1γ : 0 < 1 - γ := by linarith [min_le_left (1 / 8 : ℝ) (δ / (10 * (C_riem + 1)))]
  set σ : ℝ := max 2 (1 / Real.sqrt γ + 1)
  have hσ_gt1 : 1 < σ := by linarith [le_max_left 2 (1 / Real.sqrt γ + 1)]
  have hσ2_pos : 0 < σ ^ 2 - 1 := by nlinarith
  set κ : ℝ := σ ^ 2 / (σ ^ 2 - 1)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hsqrt_κ_le : Real.sqrt κ ≤ 1 + γ := by
    have hκ_le : κ ≤ 1 + γ := by
      dsimp only [κ]; rw [div_le_iff₀ hσ2_pos]
      have h1 : 1 / Real.sqrt γ ≤ σ - 1 := by linarith [le_max_right 2 (1 / Real.sqrt γ + 1)]
      have h2 : 1 / γ ≤ (σ - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        rwa [div_pow, one_pow, Real.sq_sqrt hγ_pos.le] at this
      have h3 : 1 ≤ γ * (σ - 1) ^ 2 := (div_le_iff₀ hγ_pos).mp h2 |> fun h => by linarith
      nlinarith [show (σ - 1) ^ 2 ≤ σ ^ 2 - 1 by nlinarith]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg γ]⟩
  -- Pull Theorem 2, Reference Deconv, LM, and `subinterval_mass_lower_bound` for each `j ∈ range N`!
  obtain ⟨B₀_f, C_f, hB0_f, hCf_pos, hflat_all⟩ := theorem2_exp_flatness_full hρ hlam
  obtain ⟨B₁_ref, _, href_all⟩ := reference_deconv_integral_le hρ hlam (δ := γ * cStar / 4) (by positivity)
  obtain ⟨A_LM, hA_LM⟩ := eventually_atTop.mp
    (hLM.exp_cap_div_sqrt_tendsto.eventually (Iic_mem_nhds (by linarith : 2 * cStar < 3 * cStar)))
  -- Extract a single `∀ᶠ A` simultaneously giving `subinterval_mass_lower_bound` for all `j ∈ Finset.range N`!
  have hsub_all : ∀ j ∈ Finset.range N,
      ∀ᶠ A : ℝ in atTop,
        ∀ (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
          (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')),
          dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ Real.exp (-β * A ^ ((1 : ℝ) / 3)) →
          ((2 * (ξ (j + 1) - ξ j)) * cStar - γ * (2 * (ξ (j + 1) - ξ j)) * cStar) * Real.sqrt (A + lam₀) ≤
            ∑ i ∈ Finset.univ.filter (fun i => ξ j ^ 2 * (A + lam₀) ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ ξ (j + 1) ^ 2 * (A + lam₀)),
              Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hξj := hξ_mem j (by omega)
    have hξj1 := hξ_mem (j + 1) (by omega)
    have hlt : ξ j < ξ (j + 1) := by
      have hdiff : ξ (j + 1) - ξ j = L_int / (N : ℝ) := by dsimp only [ξ]; push_cast; ring
      have : 0 < L_int / (N : ℝ) := by positivity
      linarith
    have ha : (1 / 4 : ℝ) ≤ ξ j ^ 2 := by nlinarith [hξj.1]
    have hab : ξ j ^ 2 < ξ (j + 1) ^ 2 := by nlinarith [hξj.1]
    have hb : ξ (j + 1) ^ 2 ≤ 3 / 4 := by
      have h := pow_le_pow_left₀ (by linarith [hξj1.1]) hξj1.2 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith
    obtain ⟨B₀_j, ε₀_j, _, hε0_j, hmass_j⟩ :=
      subinterval_mass_lower_bound hρ hlam ha hab hb hLM (δ := γ * (2 * (ξ (j + 1) - ξ j)) * cStar) (by positivity)
    have hev_ε : ∀ᶠ A : ℝ in atTop, Real.exp (-β * A ^ ((1 : ℝ) / 3)) ≤ ε₀_j := by
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hβ (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)))
      filter_upwards [ht.eventually (Iic_mem_nhds hε0_j)] with A hA
      simpa [neg_mul] using hA
    filter_upwards [eventually_ge_atTop (max 1 B₀_j), hev_ε] with A hA hεA opt k' pts' hpts' w' hgap
    have hm := hmass_j ((le_max_left _ _).trans hA) (by linarith [(le_max_right 1 B₀_j).trans hA]) (Real.exp_pos _).le hεA opt pts' hpts' w' hgap
    rw [Real.sqrt_sq (by linarith [hξj1.1]), Real.sqrt_sq (by linarith [hξj.1])] at hm
    convert hm using 2; ring
  have hsub_fin : ∀ᶠ A : ℝ in atTop, ∀ j ∈ Finset.range N,
      ∀ (opt : ShamaiOptimizer lam₀ A) {k' : ℕ} (pts' : Fin k' → ℝ)
        (hpts' : ∀ i, 0 ≤ pts' i ∧ pts' i ≤ A) (w' : ProbDist (Fin k')),
        dtpcCapNats lam₀ A A - dtpcMINats lam₀ pts' w' ≤ Real.exp (-β * A ^ ((1 : ℝ) / 3)) →
        ((1 - γ) * (2 * (L_int / (N : ℝ))) * cStar) * Real.sqrt (A + lam₀) ≤
          ∑ i ∈ Finset.univ.filter (fun i => ξ j ^ 2 * (A + lam₀) ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ ξ (j + 1) ^ 2 * (A + lam₀)),
            Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := by
    filter_upwards [Filter.eventually_all_finset (Finset.range N) |>.mpr hsub_all] with A hA j hj opt k' pts' hpts' w' hgap
    have hdiff : ξ (j + 1) - ξ j = L_int / (N : ℝ) := by dsimp only [ξ]; push_cast; ring
    have hm := hA j hj opt pts' hpts' w' hgap
    rw [hdiff] at hm; convert hm using 2; ring
  -- Step 3: For each subinterval `j`, choose `τ_j` with
  -- `2 κ τ_j^2 = (1 / 2) * (1 - γ)^2 * f(ξ_{j+1})^2 * B^(1/3)`,
  -- which is strictly below `(1/2) * min(2 k H_θ(θ), β A^{1/3}) - 10 log B` for all `θ ∈ [ξ_j^2, ξ_{j+1}^2]`!
  set c_min_sq : ℝ := f (Real.sqrt 3 / 2) ^ 2
  have hcmin_pos : 0 < c_min_sq := sq_pos_of_pos hf_min_pos
  have hev_main : ∀ᶠ A : ℝ in atTop,
      let B := A + lam₀
      1 ≤ A ∧ B₀_f ≤ B ∧ B₁_ref ≤ B ∧ A_LM ≤ A ∧
      -- `(1 - γ) * B^(1/3) ≤ A^(1/3)` and `2 k ≥ (1 - γ) * 2 * 10^{-3} * B^(1/3)`
      (1 - γ) * B ^ (1 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) ∧
      (1 - γ) * (2 * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) ≤ 2 * (gammaWeightK B : ℝ) ∧
      -- Error margin: `exp(-γ * c_min_sq * B^(1/3) / 4)` crushes `B^3` and `2200 / √B` is tiny!
      ∀ j ∈ Finset.range N,
        let τ_j := (1 - γ) / (2 * Real.sqrt κ) * f (ξ (j + 1)) * B ^ (1 / 6 : ℝ)
        2200 / (τ_j ^ 2 * Real.sqrt B) ≤ (γ * cStar * Real.pi / 4) / τ_j ∧
        2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) *
          Real.exp (2 * κ * τ_j ^ 2) *
          (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) +
           12 * cStar * Real.sqrt B * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ))) ≤
          (γ * cStar * Real.pi / 4) / τ_j ∧
        2 * (2 * σ * Real.sqrt Real.pi * Real.exp (2 * κ * τ_j ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1)))) * (260 * Real.sqrt B) ≤
          (γ * cStar * Real.pi / 4) / τ_j := by
    have h1 : ∀ᶠ A : ℝ in atTop, 1 ≤ A ∧ B₀_f ≤ A + lam₀ ∧ B₁_ref ≤ A + lam₀ ∧ A_LM ≤ A := by
      filter_upwards [eventually_ge_atTop (max (max 1 B₀_f) (max B₁_ref A_LM))] with A hA
      exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hA,
        by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hA],
        by linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hA],
        ((le_max_right _ _).trans (le_max_right _ _)).trans hA⟩
    have hAB_13 : ∀ᶠ A : ℝ in atTop, (1 - γ) * (A + lam₀) ^ (1 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) := by
      have ht : Tendsto (fun A : ℝ => (A / (A + lam₀)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
        have hdiv : Tendsto (fun A : ℝ => A / (A + lam₀)) atTop (nhds 1) := by
          have h := (tendsto_const_nhds (x := lam₀)).div_atTop tendsto_id |>.const_add (1 : ℝ)
          rw [add_zero] at h
          have hinv := h.inv₀ one_ne_zero; rw [inv_one] at hinv
          refine hinv.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
          dsimp only [Function.comp_apply, id_eq]
          field_simp [hA.ne', show A + lam₀ ≠ 0 by linarith]
        have hrp : ContinuousAt (fun x : ℝ => x ^ (1 / 3 : ℝ)) 1 :=
          continuousAt_id.rpow_const (Or.inl one_ne_zero)
        simpa [Real.one_rpow, Function.comp_def] using hrp.tendsto.comp hdiv
      filter_upwards [h1, ht.eventually (Ici_mem_nhds (show 1 - γ < 1 by linarith))] with A h1A hA'
      have hA_pos : 0 < A := by linarith [h1A.1]
      have hB_pos : 0 < A + lam₀ := by linarith
      rw [Real.div_rpow hA_pos.le hB_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _)] at hA'
      exact hA'
    have hk_ev : ∀ᶠ A : ℝ in atTop, (1 - γ) * (2 * (1 / 1000 : ℝ) * (A + lam₀) ^ (1 / 3 : ℝ)) ≤ 2 * (gammaWeightK (A + lam₀) : ℝ) := by
      have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := lam₀)))
      filter_upwards [ht.eventually_ge_atTop (1000 / γ)] with A hA'
      dsimp only [Function.comp_apply, id_eq] at hA'
      have hfl := Nat.sub_one_lt_floor ((1 / 1000 : ℝ) * (A + lam₀) ^ (1 / 3 : ℝ))
      rw [div_le_iff₀ hγ_pos] at hA'
      unfold gammaWeightK; linarith
    have hj_ev : ∀ j ∈ Finset.range N, ∀ᶠ A : ℝ in atTop,
        let B := A + lam₀
        let τ_j := (1 - γ) / (2 * Real.sqrt κ) * f (ξ (j + 1)) * B ^ (1 / 6 : ℝ)
        2200 / (τ_j ^ 2 * Real.sqrt B) ≤ (γ * cStar * Real.pi / 4) / τ_j ∧
        2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) *
          Real.exp (2 * κ * τ_j ^ 2) *
          (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) +
           12 * cStar * Real.sqrt B * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ))) ≤
          (γ * cStar * Real.pi / 4) / τ_j ∧
        2 * (2 * σ * Real.sqrt Real.pi * Real.exp (2 * κ * τ_j ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1)))) * (260 * Real.sqrt B) ≤
          (γ * cStar * Real.pi / 4) / τ_j := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hf_j_pos : 0 < f (ξ (j + 1)) := lt_of_lt_of_le hf_min_pos
        (hf_anti (hξ_mem (j + 1) (by omega)) ⟨by dsimp only [L_int] at hL_pos; linarith, le_rfl⟩ (hξ_mem (j + 1) (by omega)).2)
      set c_j := (1 - γ) / (2 * Real.sqrt κ) * f (ξ (j + 1))
      have hcj_pos : 0 < c_j := by dsimp only [c_j]; positivity
      -- Notice `2 * κ * τ_j^2 = (1 / 2) * (1 - γ)^2 * f(ξ_{j+1})^2 * B^(1/3)`!
      -- So `2 κ τ_j^2 - (1/2)(1 - γ) f(ξ_{j+1})^2 B^(1/3) = -(1/2) γ (1 - γ) f(ξ_{j+1})^2 B^(1/3)`!
      set rate_j := (1 / 2 : ℝ) * γ * (1 - γ) * f (ξ (j + 1)) ^ 2
      have hrate_pos : 0 < rate_j := by dsimp only [rate_j]; positivity
      have he1 : ∀ᶠ A : ℝ in atTop, 2200 / (c_j * (A + lam₀) ^ (2 / 3 : ℝ)) ≤ γ * cStar * Real.pi / 4 := by
        have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := lam₀)))
        exact (tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hcj_pos ht)).eventually (Iic_mem_nhds (by positivity))
      have he2 : ∀ᶠ A : ℝ in atTop,
          2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (Real.sqrt C_f + 12 * cStar) * c_j *
            ((A + lam₀) ^ (1 / 3 : ℝ)) ^ (8 : ℕ) * Real.exp (-rate_j * (A + lam₀) ^ (1 / 3 : ℝ)) ≤ γ * cStar * Real.pi / 4 := by
        have ht_u : Tendsto (fun A : ℝ => (A + lam₀) ^ (1 / 3 : ℝ)) atTop atTop :=
          (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp (tendsto_id.atTop_add tendsto_const_nhds)
        have ht_exp : Tendsto (fun u : ℝ => u ^ (8 : ℕ) * Real.exp (-rate_j * u)) atTop (nhds 0) := by
          have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
            (Tendsto.const_mul_atTop hrate_pos tendsto_id)).div_const (rate_j ^ (8 : ℕ))
          rw [zero_div] at h
          exact h.congr fun u => by dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, ← neg_mul]; field_simp [hrate_pos.ne']
        have ht0 := (ht_exp.comp ht_u).const_mul (2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (Real.sqrt C_f + 12 * cStar) * c_j)
        rw [mul_zero] at ht0
        filter_upwards [ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < γ * cStar * Real.pi / 4))] with A hA
        dsimp only [Function.comp_apply] at hA; linarith
      have he3 : ∀ᶠ A : ℝ in atTop,
          4 * σ * Real.sqrt Real.pi * 260 * c_j * Real.sqrt (A + lam₀) ^ (2 : ℕ) *
            Real.exp (-(1 / (8 * (σ ^ 2 - 1))) * Real.sqrt (A + lam₀)) ≤ γ * cStar * Real.pi / 4 := by
        set c_t := 1 / (8 * (σ ^ 2 - 1))
        have hct_pos : 0 < c_t := by dsimp only [c_t]; positivity
        have ht_u : Tendsto (fun A : ℝ => Real.sqrt (A + lam₀)) atTop atTop :=
          tendsto_sqrt_atTop_t3 (tendsto_id.atTop_add tendsto_const_nhds)
        have ht_exp : Tendsto (fun u : ℝ => u ^ (2 : ℕ) * Real.exp (-c_t * u)) atTop (nhds 0) := by
          have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
            (Tendsto.const_mul_atTop hct_pos tendsto_id)).div_const (c_t ^ (2 : ℕ))
          rw [zero_div] at h
          exact h.congr fun u => by dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, ← neg_mul]; field_simp [hct_pos.ne']
        have ht0 := (ht_exp.comp ht_u).const_mul (4 * σ * Real.sqrt Real.pi * 260 * c_j)
        rw [mul_zero] at ht0
        filter_upwards [ht0.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < γ * cStar * Real.pi / 4))] with A hA
        dsimp only [Function.comp_apply] at hA; linarith
      have hdom_t : ∀ᶠ A : ℝ in atTop, (1 / 2 : ℝ) * (1 - γ) ^ 2 * f (ξ (j + 1)) ^ 2 * (A + lam₀) ^ (1 / 3 : ℝ) ≤
          (1 / (8 * (σ ^ 2 - 1))) * Real.sqrt (A + lam₀) := by
        have ht_r := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := lam₀)))
        filter_upwards [h1, ht_r.eventually_ge_atTop (((1 / 2 : ℝ) * (1 - γ) ^ 2 * f (ξ (j + 1)) ^ 2) / (1 / (8 * (σ ^ 2 - 1))))] with A h1A hA'
        have hB_pos : 0 < A + lam₀ := by linarith [h1A.1]
        have hrt : Real.sqrt (A + lam₀) = (A + lam₀) ^ (1 / 3 : ℝ) * (A + lam₀) ^ (1 / 6 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
        dsimp only [Function.comp_apply, id_eq] at hA'
        rw [div_le_iff₀ (show 0 < 1 / (8 * (σ ^ 2 - 1)) by positivity)] at hA'
        rw [hrt]; nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 3 : ℝ)]
      filter_upwards [h1, he1, he2, he3, hdom_t] with A h1A h1e h2e h3e hd
      set B := A + lam₀
      have hB1 : 1 ≤ B := by dsimp [B]; linarith [h1A.1]
      have hB_pos : 0 < B := by linarith
      set τ_j := c_j * B ^ (1 / 6 : ℝ)
      have hτ_pos : 0 < τ_j := by dsimp only [τ_j]; positivity
      have h2κτ : 2 * κ * τ_j ^ 2 = (1 / 2 : ℝ) * (1 - γ) ^ 2 * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ) := by
        dsimp only [τ_j, c_j]
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hκ_pos.le, ← Real.rpow_natCast (B ^ (1 / 6 : ℝ)) 2,
          ← Real.rpow_mul hB_pos.le]
        norm_num; field_simp [hκ_pos.ne']; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ (by positivity) hτ_pos]
        have hB23 : τ_j * Real.sqrt B = c_j * B ^ (2 / 3 : ℝ) := by
          dsimp only [τ_j]; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hB_pos]; norm_num
        rw [div_le_iff₀ (by positivity)] at h1e
        calc 2200 * τ_j ≤ (γ * cStar * Real.pi / 4 * (c_j * B ^ (2 / 3 : ℝ))) * τ_j :=
              mul_le_mul_of_nonneg_right h1e hτ_pos.le
          _ = (γ * cStar * Real.pi / 4) * (τ_j * Real.sqrt B * τ_j) := by rw [← hB23]; ring
          _ = (γ * cStar * Real.pi / 4) * (τ_j ^ 2 * Real.sqrt B) := by ring
      · rw [le_div_iff₀ hτ_pos]
        have hexp_eq : Real.exp (2 * κ * τ_j ^ 2) * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) =
            Real.exp (-rate_j * B ^ (1 / 3 : ℝ)) := by
          rw [← Real.exp_add, h2κτ]; congr 1; dsimp only [rate_j]; ring
        have hrt_le : Real.sqrt B ≤ B ^ (5 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        have hpow8 : B ^ (5 / 2 : ℝ) * B ^ (1 / 6 : ℝ) = (B ^ (1 / 3 : ℝ)) ^ (8 : ℕ) := by
          rw [← Real.rpow_add hB_pos, ← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
        calc _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) *
                (Real.sqrt C_f * B ^ (5 / 2 : ℝ) + 12 * cStar * Real.sqrt B) *
                (Real.exp (2 * κ * τ_j ^ 2) * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ))) * (c_j * B ^ (1 / 6 : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) *
                ((Real.sqrt C_f + 12 * cStar) * B ^ (5 / 2 : ℝ)) *
                Real.exp (-rate_j * B ^ (1 / 3 : ℝ)) * (c_j * B ^ (1 / 6 : ℝ)) := by
              rw [hexp_eq]; gcongr; nlinarith
          _ = 2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * (Real.sqrt C_f + 12 * cStar) * c_j *
                (B ^ (5 / 2 : ℝ) * B ^ (1 / 6 : ℝ)) * Real.exp (-rate_j * B ^ (1 / 3 : ℝ)) := by ring
          _ = _ := by rw [hpow8]
          _ ≤ γ * cStar * Real.pi / 4 := h2e
      · rw [le_div_iff₀ hτ_pos]
        have hB16 : B ^ (1 / 6 : ℝ) ≤ Real.sqrt B := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        have hexp : Real.exp (2 * κ * τ_j ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1))) ≤
            Real.exp (-(1 / (8 * (σ ^ 2 - 1))) * Real.sqrt B) := by
          apply Real.exp_le_exp.mpr; rw [h2κτ]
          have hEq : Real.sqrt B / (4 * (σ ^ 2 - 1)) = 2 * ((1 / (8 * (σ ^ 2 - 1))) * Real.sqrt B) := by
            field_simp [hσ2_pos.ne']; ring
          rw [hEq]; dsimp only [B]; linarith [hd]
        calc _ = 4 * σ * Real.sqrt Real.pi * 260 * c_j * (Real.sqrt B * B ^ (1 / 6 : ℝ)) *
                Real.exp (2 * κ * τ_j ^ 2 - Real.sqrt B / (4 * (σ ^ 2 - 1))) := by ring
          _ ≤ 4 * σ * Real.sqrt Real.pi * 260 * c_j * (Real.sqrt B * Real.sqrt B) *
                Real.exp (-(1 / (8 * (σ ^ 2 - 1))) * Real.sqrt B) := by gcongr
          _ = 4 * σ * Real.sqrt Real.pi * 260 * c_j * Real.sqrt B ^ (2 : ℕ) *
                Real.exp (-(1 / (8 * (σ ^ 2 - 1))) * Real.sqrt B) := by rw [← sq]
          _ ≤ γ * cStar * Real.pi / 4 := h3e
    filter_upwards [h1, hAB_13, hk_ev, (Filter.eventually_all_finset (Finset.range N)).mpr hj_ev] with A h1A hAB hk hjA
    exact ⟨h1A.1, h1A.2.1, h1A.2.2.1, h1A.2.2.2, hAB, hk, hjA⟩
  -- Step 4: Combine subinterval atom counts (remembering at most `N - 1` shared endpoints can be double-counted, which is `O(1) = o(A^{2/3})`!)
  have hev_N_small : ∀ᶠ A : ℝ in atTop, (N : ℝ) ≤ (δ / 4) * A ^ ((2 : ℝ) / 3) := by
    have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).const_mul_atTop (show (0 : ℝ) < δ / 4 by positivity)
    exact ht.eventually_ge_atTop (N : ℝ)
  filter_upwards [hev_main, hsub_fin, hev_N_small] with A hmain hsub hN_sm k' pts' hpts' w' hgap
  obtain ⟨hA1, hB_f, hB_ref, hA_LM', hAB, hk_lb, hj_err⟩ := hmain
  set B := A + lam₀
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  obtain ⟨opt⟩ := hOpt A hA1
  have hLM_bd : Real.exp (dtpcCapNats lam₀ A A) ≤ 3 * cStar * Real.sqrt B := by
    have h := hA_LM A hA_LM'; rwa [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos)] at h
  obtain ⟨hflat_opt, _⟩ := hflat_all (A := A) hA1 hB_f opt
  -- Count atoms in each half-open/closed subinterval `S_j = {u ∈ S_all | ξ_j^2 B ≤ u ∧ u ≤ ξ_{j+1}^2 B}`!
  set S_all := (Finset.univ.filter (fun i : Fin k' => B / 4 ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ 3 * B / 4)).image
    (fun i => pts' i + lam₀)
  let S_j : ℕ → Finset ℝ := fun j => S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u ≤ ξ (j + 1) ^ 2 * B)
  -- Each `S_j` has cardinality `≥ (1 - γ)^2 / ((1 + γ)^2 * π) * (L_int / N) * f(ξ_{j+1}) * B^(2/3)`:
  have hcard_j : ∀ j ∈ Finset.range N,
      ((1 - γ) ^ 2 / ((1 + γ) ^ 2 * Real.pi)) * (L_int / (N : ℝ)) * f (ξ (j + 1)) * B ^ ((2 : ℝ) / 3) ≤ ((S_j j).card : ℝ) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hξj := hξ_mem j (by omega)
    have hξj1 := hξ_mem (j + 1) (by omega)
    have hf_j_pos : 0 < f (ξ (j + 1)) := lt_of_lt_of_le hf_min_pos
      (hf_anti (hξ_mem (j + 1) (by omega)) ⟨by dsimp only [L_int] at hL_pos; linarith, le_rfl⟩ (hξ_mem (j + 1) (by omega)).2)
    set τ_j := (1 - γ) / (2 * Real.sqrt κ) * f (ξ (j + 1)) * B ^ (1 / 6 : ℝ)
    have hτ_pos : 0 < τ_j := by dsimp only [τ_j]; positivity
    obtain ⟨he1, he2, he3⟩ := hj_err j hj
    have hmass_j := hsub j hj opt pts' hpts' w' hgap
    -- Upper bound on every atom `u₀ ∈ [ξ_j^2 B, ξ_{j+1}^2 B]`:
    have hatom_j : ∀ u₀ : ℝ, ξ j ^ 2 * B ≤ u₀ → u₀ ≤ ξ (j + 1) ^ 2 * B →
        ∑ i ∈ Finset.univ.filter (fun i : Fin k' => pts' i + lam₀ = u₀),
          Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i ≤ (1 + γ) * cStar * (Real.pi / τ_j) := by
      intro u₀ hu1 hu2
      set θ := u₀ / B
      have hθ_lo : ξ j ^ 2 ≤ θ := (le_div_iff₀ hB_pos).mpr hu1
      have hθ_hi : θ ≤ ξ (j + 1) ^ 2 := (div_le_iff₀ hB_pos).mpr hu2
      have hθ1 : (1 / 4 : ℝ) ≤ θ := le_trans (by nlinarith [hξj.1]) hθ_lo
      have hθ2 : θ ≤ 3 / 4 := hθ_hi.trans (by
        have h := pow_le_pow_left₀ (by linarith [hξj1.1]) hξj1.2 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith)
      have hz_eq : rootCoord u₀ = 2 * Real.sqrt (θ * B) := by unfold rootCoord; dsimp only [θ]; rw [div_mul_cancel₀ u₀ hB_pos.ne']
      have hz1 : Real.sqrt B ≤ rootCoord u₀ := by
        rw [hz_eq, Real.sqrt_mul (by linarith)]
        have : (1 / 2 : ℝ) ≤ Real.sqrt θ := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
        nlinarith [Real.sqrt_nonneg B]
      have hz2 : rootCoord u₀ ≤ Real.sqrt (3 * B) := by
        rw [hz_eq]
        have : 4 * (θ * B) ≤ 3 * B := by nlinarith [hθ2, hB_pos]
        have hrt := Real.sqrt_le_sqrt this
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at hrt
        exact hrt
      have hflat_u := (hflat_opt hθ1 hθ2).2.2; rw [← hz_eq] at hflat_u
      have hu_lo : B / 4 ≤ u₀ := by have h := (le_div_iff₀ hB_pos).mp hθ1; linarith only [h]
      have hu_hi : u₀ ≤ 3 * B / 4 := by have h := (div_le_iff₀ hB_pos).mp hθ2; linarith only [h]
      obtain ⟨hG_sup, hG_loc⟩ := local_l2_and_sup_G_bound hρ hlam hA1 (Real.exp_pos _).le hCf_pos hLM_bd opt pts' hpts' w' hgap
        hu_lo hu_hi hflat_u
      have hdeconv := deconv_atom_mass_bound hρ hlam hA_pos hτ_pos hσ_gt1 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
        (by positivity) (by unfold cStar; positivity) pts' w' hG_sup hG_loc
      have href := href_all hB_ref hz1 hz2 hτ_pos hσ_gt1
      have hl2 := (l2_deconvKernel_le hτ_pos hσ_gt1).2
      have htail := tail_l1_deconvKernel_le hτ_pos hσ_gt1 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
      have hK_rt : Real.sqrt (∫ t : ℝ, (deconvKernel τ_j σ t) ^ 2) ≤
          Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ_j ^ 2) := by
        have h1 := Real.sqrt_le_sqrt hl2
        have hexp_sq : Real.exp (4 * κ * τ_j ^ 2) = Real.exp (2 * κ * τ_j ^ 2) ^ (2 : ℕ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [Real.sqrt_mul (by positivity), hexp_sq, Real.sqrt_sq (Real.exp_pos _).le] at h1
        exact h1
      -- Compare `k H_θ(θ)` and `(1/2) β A^(1/3)` with `(1/2)(1 - γ) f(ξ_{j+1})^2 B^(1/3)`:
      have hlo_j1 : (1 / 4 : ℝ) ≤ ξ (j + 1) ^ 2 := by nlinarith only [hξj1.1]
      have hhi_j1 : ξ (j + 1) ^ 2 ≤ 3 / 4 := by
        have h := pow_le_pow_left₀ (by linarith only [hξj1.1]) hξj1.2 2
        rw [div_pow, Real.sq_sqrt (by norm_num)] at h; linarith only [h]
      have hfj_sq : f (ξ (j + 1)) ^ 2 = min (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2)) β := by
        unfold f theorem3IntegrandBeta
        exact Real.sq_sqrt (le_min (by linarith only [gammaWeightH_diag_gt_00125 hlo_j1 hhi_j1]) hβ.le)
      have hrate1 : (1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) * gammaWeightH θ θ := by
        have hH_ge : gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2) ≤ gammaWeightH θ θ :=
          gammaWeightH_diag_antitone (by linarith only [hθ1]) hθ_hi (by linarith only [hhi_j1])
        have hmin1 : f (ξ (j + 1)) ^ 2 ≤ 2 * (1 / 1000 : ℝ) * gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2) := by
          rw [hfj_sq]; exact min_le_left _ _
        have hH_nn : 0 ≤ gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2) := by
          linarith only [gammaWeightH_diag_gt_00125 hlo_j1 hhi_j1]
        have h1 : (1 - γ) * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) ≤ (gammaWeightK B : ℝ) := by linarith only [hk_lb]
        calc (1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)
            ≤ (1 / 2 : ℝ) * (1 - γ) * (2 * (1 / 1000 : ℝ) * gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2)) * B ^ (1 / 3 : ℝ) := by gcongr
          _ = ((1 - γ) * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) * gammaWeightH (ξ (j + 1) ^ 2) (ξ (j + 1) ^ 2) := by ring
          _ ≤ (gammaWeightK B : ℝ) * gammaWeightH θ θ := mul_le_mul h1 hH_ge hH_nn (Nat.cast_nonneg _)
      have hrate2 : (1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * β * A ^ (1 / 3 : ℝ) := by
        have hmin2 : f (ξ (j + 1)) ^ 2 ≤ β := by rw [hfj_sq]; exact min_le_right _ _
        calc (1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)
            ≤ (1 / 2 : ℝ) * β * ((1 - γ) * B ^ (1 / 3 : ℝ)) := by
              have hnn : 0 ≤ (1 - γ) * B ^ (1 / 3 : ℝ) := by positivity
              nlinarith only [hmin2, hnn]
          _ ≤ (1 / 2 : ℝ) * β * A ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hAB (by positivity)
      have hrt_eps : Real.sqrt (Real.exp (-β * A ^ ((1 : ℝ) / 3))) ≤
          Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; apply Real.exp_le_exp.mpr; linarith
      have hB12 : (B ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le, Real.sqrt_eq_rpow]; norm_num
      rw [hB12] at htail
      have hloc_bd : 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ_j σ t) ^ 2) *
          (Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
            12 * cStar * Real.sqrt B * Real.sqrt (Real.exp (-β * A ^ ((1 : ℝ) / 3)))) ≤
          (γ * cStar * Real.pi / 4) / τ_j := by
        have h1 : Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) ≤
            Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-((gammaWeightK B : ℝ) * gammaWeightH θ θ)) +
            12 * cStar * Real.sqrt B * Real.sqrt (Real.exp (-β * A ^ ((1 : ℝ) / 3))) ≤
            Real.sqrt C_f * B ^ (5 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) +
            12 * cStar * Real.sqrt B * Real.exp (-(1 / 2 : ℝ) * (1 - γ) * f (ξ (j + 1)) ^ 2 * B ^ (1 / 3 : ℝ)) := by gcongr
        exact (mul_le_mul (by linarith only [hK_rt] : 2 * Real.sqrt (∫ t : ℝ, (deconvKernel τ_j σ t) ^ 2) ≤
          2 * Real.sqrt ((σ ^ 2 / Real.sqrt (σ ^ 2 - 1)) * Real.sqrt Real.pi) * Real.exp (2 * κ * τ_j ^ 2)) h2 (by positivity) (by positivity)).trans he2
      have htail_bd : 2 * (∫ t in {t : ℝ | B ^ (1 / 4 : ℝ) ≤ |t|}, |deconvKernel τ_j σ t|) * (260 * Real.sqrt B) ≤
          (γ * cStar * Real.pi / 4) / τ_j :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by norm_num)) (by positivity)).trans he3
      have hsum_rhs : (cStar + γ * cStar / 4) * (Real.pi / τ_j) + (γ * cStar * Real.pi / 4) / τ_j +
          (γ * cStar * Real.pi / 4) / τ_j + (γ * cStar * Real.pi / 4) / τ_j = (1 + γ) * cStar * (Real.pi / τ_j) := by ring
      linarith only [hdeconv, href, he1, hloc_bd, htail_bd, hsum_rhs]
    -- Divide `hmass_j` by `(1 + γ) * cStar * (π / τ_j)`:
    set U_j := (1 + γ) * cStar * (Real.pi / τ_j)
    have hUj_pos : 0 < U_j := by dsimp only [U_j]; positivity
    have hmass_div : ((1 - γ) * (2 * (L_int / (N : ℝ))) * cStar * Real.sqrt B) / U_j ≤ ((S_j j).card : ℝ) := by
      rw [div_le_iff₀ hUj_pos]
      set Idx_j := Finset.univ.filter (fun i : Fin k' => ξ j ^ 2 * B ≤ pts' i + lam₀ ∧ pts' i + lam₀ ≤ ξ (j + 1) ^ 2 * B)
      have hmaps : ∀ i ∈ Idx_j, pts' i + lam₀ ∈ S_j j := fun i hi => by
        have h1 := (Finset.mem_filter.mp hi).2
        have hlo : B / 4 ≤ pts' i + lam₀ := by
          have hsq : (1 / 4 : ℝ) ≤ ξ j ^ 2 := by nlinarith only [hξj.1]
          nlinarith only [hsq, hB_pos, h1.1]
        have hhi : pts' i + lam₀ ≤ 3 * B / 4 := h1.2.trans (by
          have h := pow_le_pow_left₀ (by linarith only [hξj1.1]) hξj1.2 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at h; nlinarith only [h, hB_pos])
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩), h1⟩
      calc ((1 - γ) * (2 * (L_int / (N : ℝ))) * cStar) * Real.sqrt B
          ≤ ∑ i ∈ Idx_j, Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i := hmass_j
        _ = ∑ u₀ ∈ S_j j, ∑ i ∈ Idx_j.filter (fun i => pts' i + lam₀ = u₀),
              Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ ≤ ∑ _u₀ ∈ S_j j, U_j := by
            refine Finset.sum_le_sum fun u₀ hu₀ => ?_
            have hu_mem := (Finset.mem_filter.mp hu₀).2
            calc ∑ i ∈ Idx_j.filter (fun i => pts' i + lam₀ = u₀), Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i
                ≤ ∑ i ∈ Finset.univ.filter (fun i => pts' i + lam₀ = u₀), Real.exp (dtpcCapNats lam₀ A A) * w'.pmf i :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2)
                    (fun i _ _ => mul_nonneg (Real.exp_pos _).le (w'.nonneg i))
              _ ≤ U_j := hatom_j u₀ hu_mem.1 hu_mem.2
        _ = ((S_j j).card : ℝ) * U_j := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB23 : B ^ (1 / 6 : ℝ) * Real.sqrt B = B ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
    have hsimp : ((1 - γ) * (2 * (L_int / (N : ℝ))) * cStar * Real.sqrt B) / U_j =
        ((1 - γ) ^ 2 / ((1 + γ) * Real.sqrt κ * Real.pi)) * (L_int / (N : ℝ)) * f (ξ (j + 1)) * B ^ ((2 : ℝ) / 3) := by
      dsimp only [U_j, τ_j]
      rw [← hB23]
      field_simp [hcStar_pos.ne', Real.pi_pos.ne', show 1 + γ ≠ 0 by positivity, (Real.sqrt_pos.mpr hκ_pos).ne']
    rw [hsimp] at hmass_div
    have hκ_step : (1 - γ) ^ 2 / ((1 + γ) ^ 2 * Real.pi) ≤ (1 - γ) ^ 2 / ((1 + γ) * Real.sqrt κ * Real.pi) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith only [hsqrt_κ_le, hγ_pos]) Real.pi_pos.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_step (by positivity)) hf_j_pos.le) (by positivity)).trans hmass_div
  -- Sum `hcard_j` over `j ∈ range N` and account for at most `N` boundary points `ξ (j + 1)^2 * B`:
  have hsum_card : (∑ j ∈ Finset.range N, ((S_j j).card : ℝ)) ≤ (S_all.card : ℝ) + (N : ℝ) := by
    have hnat : ∑ j ∈ Finset.range N, (S_j j).card ≤ S_all.card + N := by
      -- Each `u ∈ S_all` belongs to at most one `S_j` UNLESS `u = ξ(j+1)^2 * B` for some `j` (at most 1 extra per `j`)!
      have hstep : ∀ j ∈ Finset.range N, (S_j j).card ≤
          (S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B)).card + 1 := by
        intro j _
        have hsub : S_j j ⊆ insert (ξ (j + 1) ^ 2 * B) (S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B)) := by
          intro u hu
          have h1 := Finset.mem_filter.mp hu
          rcases eq_or_lt_of_le h1.2.2 with rfl | hlt
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h1.1, h1.2.1, hlt⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
          (fun j => S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B)) := by
        intro j₁ hj₁ j₂ hj₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hj_le : ξ (j₁ + 1) ≤ ξ j₂ := by
            dsimp only [ξ]
            have hcast : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j₂)
            have hstep : 0 < L_int / (N : ℝ) := by positivity
            have hmul : ((j₁ + 1 : ℕ) : ℝ) * (L_int / (N : ℝ)) ≤ (j₂ : ℝ) * (L_int / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hcast hstep.le
            have heq1 : ((j₁ + 1 : ℕ) : ℝ) * L_int / (N : ℝ) = ((j₁ + 1 : ℕ) : ℝ) * (L_int / (N : ℝ)) := by ring
            have heq2 : (j₂ : ℝ) * L_int / (N : ℝ) = (j₂ : ℝ) * (L_int / (N : ℝ)) := by ring
            linarith only [hmul, heq1, heq2]
          have hnn1 : 0 ≤ ξ (j₁ + 1) := by linarith only [(hξ_mem (j₁ + 1) (by have := Finset.mem_range.mp hj₁; omega)).1]
          have hsq : ξ (j₁ + 1) ^ 2 ≤ ξ j₂ ^ 2 := pow_le_pow_left₀ hnn1 hj_le 2
          nlinarith only [hsq, hB_pos, h1.2, h2.1]
        · have hj_le : ξ (j₂ + 1) ≤ ξ j₁ := by
            dsimp only [ξ]
            have hcast : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : j₂ + 1 ≤ j₁)
            have hstep : 0 < L_int / (N : ℝ) := by positivity
            have hmul : ((j₂ + 1 : ℕ) : ℝ) * (L_int / (N : ℝ)) ≤ (j₁ : ℝ) * (L_int / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hcast hstep.le
            have heq1 : ((j₂ + 1 : ℕ) : ℝ) * L_int / (N : ℝ) = ((j₂ + 1 : ℕ) : ℝ) * (L_int / (N : ℝ)) := by ring
            have heq2 : (j₁ : ℝ) * L_int / (N : ℝ) = (j₁ : ℝ) * (L_int / (N : ℝ)) := by ring
            linarith only [hmul, heq1, heq2]
          have hnn2 : 0 ≤ ξ (j₂ + 1) := by linarith only [(hξ_mem (j₂ + 1) (by have := Finset.mem_range.mp hj₂; omega)).1]
          have hsq : ξ (j₂ + 1) ^ 2 ≤ ξ j₁ ^ 2 := pow_le_pow_left₀ hnn2 hj_le 2
          nlinarith only [hsq, hB_pos, h2.2, h1.1]
      calc ∑ j ∈ Finset.range N, (S_j j).card
          ≤ ∑ j ∈ Finset.range N, ((S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B)).card + 1) :=
            Finset.sum_le_sum hstep
        _ = (∑ j ∈ Finset.range N, (S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B)).card) + N := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        _ = ((Finset.range N).biUnion (fun j => S_all.filter (fun u => ξ j ^ 2 * B ≤ u ∧ u < ξ (j + 1) ^ 2 * B))).card + N := by
            rw [Finset.card_biUnion hdisj]
        _ ≤ S_all.card + N :=
            Nat.add_le_add_right (Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ _)) N
    exact_mod_cast hnat
  have hsum_lb : ((1 - γ) ^ 2 / (1 + γ) ^ 2 * C_riem) * A ^ ((2 : ℝ) / 3) ≤ ∑ j ∈ Finset.range N, ((S_j j).card : ℝ) := by
    have hAB23 : A ^ ((2 : ℝ) / 3) ≤ B ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hA_pos.le (by dsimp [B]; linarith) (by norm_num)
    calc ((1 - γ) ^ 2 / (1 + γ) ^ 2 * C_riem) * A ^ ((2 : ℝ) / 3)
        ≤ ((1 - γ) ^ 2 / (1 + γ) ^ 2 * C_riem) * B ^ ((2 : ℝ) / 3) := by gcongr
      _ = ∑ j ∈ Finset.range N, ((1 - γ) ^ 2 / ((1 + γ) ^ 2 * Real.pi)) * (L_int / (N : ℝ)) * f (ξ (j + 1)) * B ^ ((2 : ℝ) / 3) := by
          dsimp only [C_riem]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (1 - γ) ^ 2 / (1 + γ) ^ 2 * (1 / Real.pi) = (1 - γ) ^ 2 / ((1 + γ) ^ 2 * Real.pi) := by
            rw [div_mul_div_comm, mul_one]
          calc (1 - γ) ^ 2 / (1 + γ) ^ 2 * (1 / Real.pi * (L_int / (N : ℝ) * f (ξ (j + 1)))) * B ^ ((2 : ℝ) / 3)
              = ((1 - γ) ^ 2 / (1 + γ) ^ 2 * (1 / Real.pi)) * (L_int / (N : ℝ)) * f (ξ (j + 1)) * B ^ ((2 : ℝ) / 3) := by ring
            _ = _ := by rw [h1]
      _ ≤ ∑ j ∈ Finset.range N, ((S_j j).card : ℝ) := Finset.sum_le_sum hcard_j
  have hconst_ge : C_riem - δ / 2 ≤ (1 - γ) ^ 2 / (1 + γ) ^ 2 * C_riem := by
    have h1 : 1 - 5 * γ ≤ (1 - γ) ^ 2 / (1 + γ) ^ 2 := by
      have hγ_le : γ ≤ 1 / 8 := min_le_left _ _
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hγ_pos, hγ_le, sq_nonneg γ, mul_nonneg hγ_pos.le (sq_nonneg γ)]
    have h2 : 5 * γ * C_riem ≤ δ / 2 := by
      have hγ_r : γ ≤ δ / (10 * (C_riem + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hγ_r; nlinarith only [hγ_r, hγ_pos, hCriem_nn]
    nlinarith only [h1, h2, hCriem_nn]
  have hA23_pos : 0 < A ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hA_pos ((2 : ℝ) / 3)
  nlinarith only [hriemann, hconst_ge, hsum_lb, hsum_card, hN_sm, hA23_pos]

/-- **Theorem 3 (Exact Optimizer Lower Bound, eq. (21)):**
    Fix `λ₀ ≥ 0` and `δ > 0`. Eventually as `A → ∞`, every exact `opt : ShamaiOptimizer lam₀ A`
    has at least `(theorem3ConstInf - δ) * A^{2/3}` distinct support points in `[B/4, 3B/4]`
    (with `theorem3ConstInf > 57 / 100000 > 0` by `theorem3ConstInf_pos`). -/
theorem theorem3_exact_lower_full (hρ : DigammaInfDivInput) {lam₀ δ : ℝ}
    (hlam : 0 ≤ lam₀) (hδ : 0 < δ)
    (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A)) :
    ∀ᶠ A : ℝ in atTop,
      ∀ (opt : ShamaiOptimizer lam₀ A),
        (theorem3ConstInf - δ) * A ^ ((2 : ℝ) / 3) ≤
          (((Finset.univ.filter (fun i : Fin opt.k =>
              (A + lam₀) / 4 ≤ opt.pts i + lam₀ ∧ opt.pts i + lam₀ ≤ 3 * (A + lam₀) / 4)).image
            (fun i => opt.pts i + lam₀)).card : ℝ) := by
  have h := theorem3_a23_lower_full hρ hlam (β := 1) one_pos hδ hLM hOpt
  rw [theorem3ConstBeta_eq_inf le_rfl] at h
  filter_upwards [h] with A hA opt
  exact hA opt.pts opt.pts_mem opt.w (by rw [opt.achieves, sub_self]; exact (Real.exp_pos _).le)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
