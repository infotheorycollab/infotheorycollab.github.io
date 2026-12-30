/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthLowCap
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Theorem3AndCor1Const

/-!
# Corollary 2 (Complete): Sublinearity Reduction and Two-Sided Sharpness at `A^{2/3}`

Closes Handover Item **11** (`cor:gap-sharp` of `paper/poisson-channel-support-bounds/main.tex`)
by combining `theorem7_part3_complete` (`GapDepthLowCap.lean`) and `theorem3_exact_lower_full`
(`Theorem3AndCor1Const.lean`):
1. **`corollary2_sublinearity_reduction_full`** (Part 1):
   if `δ ∈ (0, 1/2)` and `K_gap > 0` satisfy `Λ_A ≤ K_gap * A^{1 - 2δ}` for large `A`, then
   `opt.k = O_{λ₀}(A^{1 - δ} + √(A log A))`; in particular `Λ_A = O(A^{1/3})` implies `opt.k = O(A^{2/3})`.
2. **`corollary2_gap_depth_sharp_full`** (Part 2):
   unconditionally for every fixed `λ₀ ≥ 0`, any valid gap-depth bound `Λ_A` satisfies
   `Λ_A = Ω(A^{1/3})` eventually as `A → ∞`, and if `Λ_A = O(A^{1/3})` then `opt.k = Θ(A^{2/3})`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 600000 in
/-- **Corollary 2 (Part 1 — Sublinearity Reduction):**
    Fix `λ₀ ≥ 0`, `δ ∈ (0, 1/2)`, and `K_gap > 0`. There exist `C > 0` and `A₀ ≥ 1` such that
    for every `A ≥ A₀`, every `opt : ShamaiOptimizer lam₀ A`, and every `Λ_A ≥ 0` satisfying
    `Λ_A ≤ K_gap * A^{1 - 2δ}` and the gap-depth witness condition,
    `opt.k ≤ C * (A^{1 - δ} + √(A log A))`. -/
theorem corollary2_sublinearity_reduction_full {lam₀ δ K_gap : ℝ}
    (hlam : 0 ≤ lam₀) (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hKgap : 0 < K_gap) :
    ∃ (C A₀ : ℝ), 0 < C ∧ 2 ≤ A₀ ∧
      ∀ {A Λ_A : ℝ} (hA : A₀ ≤ A) (opt : ShamaiOptimizer lam₀ A)
        (hΛ_nn : 0 ≤ Λ_A) (hΛ_ub : Λ_A ≤ K_gap * A ^ (1 - 2 * δ))
        (hgap : ∀ s : ℝ, rootCoord lam₀ + 1 / 2 ≤ s → s ≤ rootCoord (A + lam₀) - 1 / 2 →
          ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
            complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 ∧
            Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)‖) ≤ Λ_A),
        (opt.k : ℝ) ≤ C * (A ^ (1 - δ) + Real.sqrt (A * Real.log A)) := by
  obtain ⟨K, C_low, hK1, hClow_pos, hthm7⟩ := theorem7_part3_complete hlam
  -- Eventually: `S ≥ 1`, `B ≤ 2 A`, `Λ' := max 2 (Λ_A + log(K (1 + B)^4)) ≤ B / 4`,
  -- and `4 √Λ' / e - 1 ≥ √Λ'` (since `Λ' ≥ 2`, `4 / e > 1.47`, wait: at `Λ' = 2`, `4√2/e - 1 ≈ 1.08 ≥ 0.5 √2`!).
  -- Specifically, for all `Λ' ≥ 2`, `4 √Λ' / e - 1 ≥ (1 / 2) √Λ'` since `4 / e - 1 / 2 > 0.97 > 1 / √2 ≈ 0.707`!
  have hdenom_ge : ∀ x : ℝ, 2 ≤ x → (1 / 2 : ℝ) * Real.sqrt x ≤ 4 * Real.sqrt x / Real.exp 1 - 1 := by
    intro x hx
    have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h4e : (147 / 100 : ℝ) ≤ 4 / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
    have hrt : (14 / 10 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : (147 / 100 : ℝ) * Real.sqrt x ≤ 4 * Real.sqrt x / Real.exp 1 := by
      rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right h4e (Real.sqrt_nonneg x)
    linarith
  have hev_A : ∀ᶠ A : ℝ in atTop,
      2 ≤ A ∧ 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀ ∧ A + lam₀ ≤ 2 * A ∧
      Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) ≤ 10 * Real.log A + Real.log K + 10 ∧
      K_gap * A ^ (1 - 2 * δ) + (10 * Real.log A + Real.log K + 10) ≤ (A + lam₀) / 4 ∧
      2 ≤ 10 * Real.log A + Real.log K + 10 := by
    have h1 : ∀ᶠ A : ℝ in atTop, 2 ≤ A ∧ A + lam₀ ≤ 2 * A ∧ 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀ := by
      filter_upwards [eventually_ge_atTop (max (max 2 lam₀) ((Real.sqrt lam₀ + 1) ^ 2))] with A hA
      have hA2 : 2 ≤ A := ((le_max_left _ _).trans (le_max_left _ _)).trans hA
      have hAlam : lam₀ ≤ A := ((le_max_right _ _).trans (le_max_left _ _)).trans hA
      have hrt : Real.sqrt lam₀ + 1 ≤ Real.sqrt (A + lam₀) := by
        rw [Real.le_sqrt (by positivity) (by linarith)]
        have : (Real.sqrt lam₀ + 1) ^ 2 ≤ A := (le_max_right _ _).trans hA
        linarith
      refine ⟨hA2, by linarith, ?_⟩; unfold rootCoord; linarith
    have h2 : ∀ᶠ A : ℝ in atTop, K_gap * A ^ (1 - 2 * δ) + (10 * Real.log A + Real.log K + 10) ≤ (A + lam₀) / 4 := by
      have ht1 : Tendsto (fun A : ℝ => K_gap * A ^ (1 - 2 * δ) / A) atTop (nhds 0) := by
        have h := (tendsto_rpow_neg_atTop (show 0 < 2 * δ by linarith)).const_mul K_gap
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hA]; congr 2; ring
      have ht2 : Tendsto (fun A : ℝ => (10 * Real.log A + Real.log K + 10) / A) atTop (nhds 0) := by
        have ha : Tendsto (fun A : ℝ => 10 * (Real.log A / A)) atTop (nhds 0) := by
          have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 10
          simpa using h
        have hb : Tendsto (fun A : ℝ => (Real.log K + 10) / A) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hab := ha.add hb
        rw [add_zero] at hab
        exact hab.congr fun A => by ring
      have htot := ht1.add ht2; rw [add_zero] at htot
      filter_upwards [eventually_gt_atTop (0 : ℝ), htot.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with A hA hle
      rw [← add_div, div_le_iff₀ hA] at hle; linarith
    filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 1)] with A h1A h2A hAe
    have hA_pos : 0 < A := by linarith [h1A.1]
    have hlogA : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hA_pos).mpr hAe
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
    have hlog_bd : Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) ≤ 10 * Real.log A + Real.log K + 10 := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      have h1B : 1 + (A + lam₀) ≤ 3 * A := by linarith [h1A.1, h1A.2.1]
      have hlog3A : Real.log (1 + (A + lam₀)) ≤ Real.log 3 + Real.log A := by
        rw [← Real.log_mul (by norm_num) hA_pos.ne']; exact Real.log_le_log (by linarith) h1B
      have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
      push_cast; linarith
    exact ⟨h1A.1, h1A.2.2, h1A.2.1, hlog_bd, h2A, by linarith⟩
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev_A
  set M_log := 10 + Real.log K + 10
  have hM_nn : 0 ≤ M_log := by dsimp only [M_log]; linarith [Real.log_nonneg hK1]
  set C : ℝ := 20 * (Real.sqrt K_gap + Real.sqrt M_log + K_gap + M_log + C_low + 10)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, max 2 A₀, hC_pos, le_max_left _ _, fun {A Λ_A} hA opt hΛ_nn hΛ_ub hgap => ?_⟩
  obtain ⟨hA2, hS1, hB2A, hlog_bd, hΛ_B4, hlog_ge2⟩ := hA₀ A ((le_max_right _ _).trans hA)
  have hA_pos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hlogA_ge : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) hA2
  have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogA_ge
  set Λ' := max 2 (Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)))
  have hΛ'2 : 2 ≤ Λ' := le_max_left _ _
  have hΛ'_ge : Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) ≤ Λ' := le_max_right _ _
  have hΛ'_le : Λ' ≤ (A + lam₀) / 4 := max_le (by linarith) (by linarith)
  have hthm := hthm7 hA1 opt hS1 hΛ'2 hΛ'_ge hΛ'_le hgap
  -- Bound `Λ' ≤ K_gap A^{1 - 2δ} + M_log * log A` (using `1 ≤ log A / log 2 ≤ 2 log A`):
  have hlogA_1 : 1 ≤ 2 * Real.log A := by linarith [Real.log_two_gt_d9]
  have hΛ'_ub : Λ' ≤ K_gap * A ^ (1 - 2 * δ) + 2 * M_log * Real.log A := by
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h1 : 10 * Real.log A + Real.log K + 10 ≤ 2 * M_log * Real.log A := by dsimp only [M_log]; nlinarith
    exact max_le (by linarith [Real.rpow_pos_of_pos hA_pos (1 - 2 * δ)]) (by linarith)
  -- Bound `√Λ' ≤ √K_gap * A^{1/2 - δ} + √(2 M_log) * √(log A)`:
  have hrt_Λ' : Real.sqrt Λ' ≤ Real.sqrt K_gap * A ^ (1 / 2 - δ) + Real.sqrt (2 * M_log) * Real.sqrt (Real.log A) := by
    have hsq : (Real.sqrt K_gap * A ^ (1 / 2 - δ) + Real.sqrt (2 * M_log) * Real.sqrt (Real.log A)) ^ 2 ≥
        K_gap * A ^ (1 - 2 * δ) + 2 * M_log * Real.log A := by
      have hpow : (A ^ (1 / 2 - δ)) ^ 2 = A ^ (1 - 2 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; congr 1; ring
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hKgap.le, hpow,
        Real.sq_sqrt (by linarith : 0 ≤ 2 * M_log), Real.sq_sqrt hlogA_pos.le]
      have hcross : 0 ≤ 2 * (Real.sqrt K_gap * A ^ (1 / 2 - δ)) * (Real.sqrt (2 * M_log) * Real.sqrt (Real.log A)) := by
        have : 0 ≤ A ^ (1 / 2 - δ) := Real.rpow_nonneg hA_pos.le _
        positivity
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hΛ'_ub.trans hsq⟩
  have hrtB_le : Real.sqrt (A + lam₀) ≤ 2 * Real.sqrt A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hA_pos.le]; linarith
  have hprod_rt : Real.sqrt A * Real.sqrt Λ' ≤ Real.sqrt K_gap * A ^ (1 - δ) + Real.sqrt (2 * M_log) * Real.sqrt (A * Real.log A) := by
    have h1 := mul_le_mul_of_nonneg_left hrt_Λ' (Real.sqrt_nonneg A)
    rw [mul_add] at h1
    have ha : Real.sqrt A * (Real.sqrt K_gap * A ^ (1 / 2 - δ)) = Real.sqrt K_gap * A ^ (1 - δ) := by
      rw [Real.sqrt_eq_rpow, ← mul_assoc, mul_comm (A ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add hA_pos]; congr 2; ring
    have hb : Real.sqrt A * (Real.sqrt (2 * M_log) * Real.sqrt (Real.log A)) =
        Real.sqrt (2 * M_log) * Real.sqrt (A * Real.log A) := by
      rw [Real.sqrt_mul hA_pos.le]; ring
    rwa [ha, hb] at h1
  have hA12_le : A ^ (1 - 2 * δ) ≤ A ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
  have hlogA_le_rt : Real.log A ≤ Real.sqrt (A * Real.log A) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : Real.log A ≤ A := by linarith [Real.log_le_sub_one_of_pos hA_pos]
    rw [sq]; exact mul_le_mul_of_nonneg_right h1 hlogA_pos.le
  have hlogB_le : Real.log (1 + (A + lam₀)) ≤ 4 * Real.log A := by
    have h1 : 1 + (A + lam₀) ≤ 3 * A := by linarith
    have h2 : Real.log (1 + (A + lam₀)) ≤ Real.log 3 + Real.log A := by
      rw [← Real.log_mul (by norm_num) hA_pos.ne']; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log 3 ≤ 3 * Real.log 2 := by
      have : (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
      rw [this]; exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hΛ'_tot : Λ' ≤ K_gap * A ^ (1 - δ) + 2 * M_log * Real.sqrt (A * Real.log A) := by
    have hM_nn : 0 ≤ M_log := by dsimp only [M_log]; linarith [Real.log_nonneg hK1]
    nlinarith
  have h2_le : (2 : ℝ) ≤ 2 * A ^ (1 - δ) := by
    have : 1 ≤ A ^ (1 - δ) := Real.one_le_rpow hA1 (by linarith)
    linarith
  have hterm1_tight : (Λ' + 1) * (rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1)) ≤
      6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by
    have hden := hdenom_ge Λ' hΛ'2
    have hΛ'1 : Λ' + 1 ≤ (3 / 2 : ℝ) * Λ' := by linarith
    have hdiv : rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1) ≤
        rootCoord (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ') :=
      div_le_div_of_nonneg_left (by unfold rootCoord; positivity) (by positivity) hden
    have hcalc : (3 / 2 : ℝ) * Λ' * (rootCoord (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ')) =
        6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by
      unfold rootCoord
      have hsq : Real.sqrt Λ' * Real.sqrt Λ' = Λ' := Real.mul_self_sqrt (by linarith)
      have hne : Real.sqrt Λ' ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      calc (3 / 2 : ℝ) * Λ' * (2 * Real.sqrt (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ'))
          = (3 / 2 : ℝ) * (Real.sqrt Λ' * Real.sqrt Λ') * (2 * Real.sqrt (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ')) := by rw [hsq]
        _ = 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by field_simp [hne]; ring
    exact (mul_le_mul hΛ'1 hdiv (div_nonneg (by unfold rootCoord; positivity) (by linarith [Real.sqrt_nonneg Λ'])) (by linarith)).trans_eq hcalc
  have hrt2M' : Real.sqrt (2 * M_log) ≤ (3 / 2 : ℝ) * Real.sqrt M_log := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg M_log]
  have h6_prod' : 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' ≤
      12 * Real.sqrt K_gap * A ^ (1 - δ) + 18 * Real.sqrt M_log * Real.sqrt (A * Real.log A) := by
    have h1 : 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' ≤ 12 * (Real.sqrt A * Real.sqrt Λ') := by nlinarith [Real.sqrt_nonneg Λ']
    nlinarith [Real.sqrt_nonneg (A * Real.log A)]
  have hC_expand : C * (A ^ (1 - δ) + Real.sqrt (A * Real.log A)) =
      20 * (Real.sqrt K_gap + Real.sqrt M_log + K_gap + M_log + C_low + 10) * A ^ (1 - δ) +
      20 * (Real.sqrt K_gap + Real.sqrt M_log + K_gap + M_log + C_low + 10) * Real.sqrt (A * Real.log A) := by
    dsimp only [C]; ring
  have hM_nn : 0 ≤ M_log := by dsimp only [M_log]; linarith [Real.log_nonneg hK1]
  have hA1δ_nn : 0 ≤ A ^ (1 - δ) := Real.rpow_nonneg hA_pos.le _
  have hrt_nn : 0 ≤ Real.sqrt (A * Real.log A) := Real.sqrt_nonneg _
  have heΛ : Real.exp 1 * Λ' ≤ 3 * Λ' := mul_le_mul_of_nonneg_right he3.le (by linarith)
  have hClog : C_low * Real.log (1 + (A + lam₀)) ≤ 4 * C_low * Real.sqrt (A * Real.log A) := by
    have h1 : Real.log (1 + (A + lam₀)) ≤ 4 * Real.sqrt (A * Real.log A) := by linarith
    exact (mul_le_mul_of_nonneg_left h1 hClow_pos.le).trans_eq (by ring)
  have hC_ge : 12 * Real.sqrt K_gap * A ^ (1 - δ) + 18 * Real.sqrt M_log * Real.sqrt (A * Real.log A) +
      5 * (K_gap * A ^ (1 - δ) + 2 * M_log * Real.sqrt (A * Real.log A)) + 2 * A ^ (1 - δ) +
      4 * C_low * Real.sqrt (A * Real.log A) ≤ C * (A ^ (1 - δ) + Real.sqrt (A * Real.log A)) := by
    rw [hC_expand]
    have h1 : (12 * Real.sqrt K_gap + 5 * K_gap + 2) * A ^ (1 - δ) ≤
        20 * (Real.sqrt K_gap + Real.sqrt M_log + K_gap + M_log + C_low + 10) * A ^ (1 - δ) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg K_gap, Real.sqrt_nonneg M_log]) hA1δ_nn
    have h2 : (18 * Real.sqrt M_log + 10 * M_log + 4 * C_low) * Real.sqrt (A * Real.log A) ≤
        20 * (Real.sqrt K_gap + Real.sqrt M_log + K_gap + M_log + C_low + 10) * Real.sqrt (A * Real.log A) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg K_gap, Real.sqrt_nonneg M_log]) hrt_nn
    linarith
  rw [mul_add] at hthm
  linarith only [hthm, hterm1_tight, h6_prod', heΛ, hΛ'_tot, h2_le, hClog, hC_ge]

/-- **Corollary 2 (Part 2 — Unconditional `Ω(A^{1/3})` Lower Bound on Gap Depth):**
    Fix `λ₀ ≥ 0`. There exists `c > 0` such that eventually as `A → ∞`, for every
    `opt : ShamaiOptimizer lam₀ A` and every valid gap-depth upper bound `Λ_A ≥ 0`,
    `c * A^{1/3} ≤ Λ_A`. -/
theorem corollary2_gap_depth_sharp_full (hρ : DigammaInfDivInput) {lam₀ : ℝ} (hlam : 0 ≤ lam₀)
    (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ A : ℝ in atTop,
        ∀ (opt : ShamaiOptimizer lam₀ A) (Λ_A : ℝ),
          0 ≤ Λ_A →
          (∀ s : ℝ, rootCoord lam₀ + 1 / 2 ≤ s → s ≤ rootCoord (A + lam₀) - 1 / 2 →
            ∃ t : ℝ, |t - s| ≤ 1 / 2 ∧
              complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ) ≠ 0 ∧
              Real.log (1 / ‖complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A) (t : ℂ)‖) ≤ Λ_A) →
          c * A ^ ((1 : ℝ) / 3) ≤ Λ_A := by
  obtain ⟨K, C_low, hK1, hClow_pos, hthm7⟩ := theorem7_part3_complete hlam
  have hcInf := theorem3ConstInf_pos
  have hthm3 := theorem3_exact_lower_full hρ hlam (δ := theorem3ConstInf / 2) (by linarith) hLM hOpt
  set c_lo := theorem3ConstInf / 2
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; linarith
  -- Choose `c = (c_lo / 40)^2 > 0`!
  set c : ℝ := (c_lo / 40) ^ 2
  refine ⟨c, by positivity, ?_⟩
  have hev_setup : ∀ᶠ A : ℝ in atTop,
      2 ≤ A ∧ 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀ ∧ A + lam₀ ≤ 2 * A ∧
      Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) ≤ (c / 2) * A ^ ((1 : ℝ) / 3) ∧
      2 * c * A ^ ((1 : ℝ) / 3) ≤ (A + lam₀) / 4 ∧
      (c_lo / 2) * A ^ ((2 : ℝ) / 3) ≥ 5 * (2 * c * A ^ ((1 : ℝ) / 3)) + 2 + C_low * Real.log (1 + (A + lam₀)) + 10 := by
    have h1 : ∀ᶠ A : ℝ in atTop, 2 ≤ A ∧ A + lam₀ ≤ 2 * A ∧ 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀ := by
      filter_upwards [eventually_ge_atTop (max (max 2 lam₀) ((Real.sqrt lam₀ + 1) ^ 2))] with A hA
      have hrt : Real.sqrt lam₀ + 1 ≤ Real.sqrt (A + lam₀) := by
        rw [Real.le_sqrt (by positivity) (by linarith [(le_max_left 2 lam₀).trans ((le_max_left _ _).trans hA)])]
        linarith [(le_max_right _ _).trans hA]
      exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hA,
        by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hA], by unfold rootCoord; linarith⟩
    have h2 : ∀ᶠ A : ℝ in atTop, Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) ≤ (c / 2) * A ^ ((1 : ℝ) / 3) := by
      have ht : Tendsto (fun A : ℝ => Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)) / A ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
        have ha : Tendsto (fun A : ℝ => (4 * Real.log (3 * A) + Real.log K) / A ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
          have hl : Tendsto (fun A : ℝ => Real.log A / A ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
            have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
              (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num))
            have h3 := h.const_mul (3 : ℝ); rw [mul_zero] at h3
            refine h3.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
            dsimp only [Function.comp_apply]; rw [pow_one, one_mul, add_zero, Real.log_rpow hA]; ring
          have hc : Tendsto (fun A : ℝ => (4 * Real.log 3 + Real.log K) / A ^ ((1 : ℝ) / 3)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
          have htot := (hl.const_mul 4).add hc
          rw [mul_zero, add_zero] at htot
          exact htot.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
            rw [Real.log_mul (by norm_num) hA.ne']; ring)
        refine squeeze_zero' ?_ ?_ ha
        · filter_upwards [h1] with A h1A
          exact div_nonneg (Real.log_nonneg (by have : 1 ≤ (1 + (A + lam₀)) ^ (4 : ℕ) := one_le_pow₀ (by linarith [h1A.1]); nlinarith))
            (Real.rpow_nonneg (by linarith [h1A.1]) _)
        · filter_upwards [h1] with A h1A
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [h1A.1]) _)
          rw [Real.log_mul (by linarith) (pow_ne_zero 4 (by linarith [h1A.1])), Real.log_pow]
          have : Real.log (1 + (A + lam₀)) ≤ Real.log (3 * A) := Real.log_le_log (by linarith [h1A.1]) (by linarith [h1A.1, h1A.2.1])
          push_cast; linarith
      filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Iic_mem_nhds (show 0 < c / 2 by positivity))] with A hA hle
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos hA _)] at hle
    have h3 : ∀ᶠ A : ℝ in atTop, 2 * c * A ^ ((1 : ℝ) / 3) ≤ (A + lam₀) / 4 := by
      have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).const_mul (2 * c)
      rw [mul_zero] at ht
      filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with A hA hle
      have h1 : 2 * c * A ^ ((1 : ℝ) / 3) ≤ (1 / 4 : ℝ) * A := by
        have hmul := mul_le_mul_of_nonneg_right hle hA.le
        have hpow : A ^ (-(2 / 3 : ℝ)) * A = A ^ ((1 : ℝ) / 3) := by
          conv_lhs => rhs; rw [← Real.rpow_one A]
          rw [← Real.rpow_add hA]; congr 1; norm_num
        rw [mul_assoc, hpow] at hmul; linarith
      linarith
    have h4 : ∀ᶠ A : ℝ in atTop,
        5 * (2 * c * A ^ ((1 : ℝ) / 3)) + 2 + C_low * Real.log (1 + (A + lam₀)) + 10 ≤ (c_lo / 2) * A ^ ((2 : ℝ) / 3) := by
      filter_upwards [h1, h2, eventually_ge_atTop (((10 * c + C_low * (c / 2) + 12) / (c_lo / 2) + 1) ^ (3 : ℕ))] with A h1A h2A hA_big
      have hA_pos : 0 < A := by linarith [h1A.1]
      have hA13 : (10 * c + C_low * (c / 2) + 12) / (c_lo / 2) ≤ A ^ ((1 : ℝ) / 3) := by
        have hpow := Real.rpow_le_rpow (by positivity) hA_big (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow; linarith
      have hlog1 : Real.log (1 + (A + lam₀)) ≤ (c / 2) * A ^ ((1 : ℝ) / 3) := by
        have h1' : 1 + (A + lam₀) ≤ K * (1 + (A + lam₀)) ^ (4 : ℕ) := by
          have : 1 + (A + lam₀) ≤ (1 + (A + lam₀)) ^ (4 : ℕ) := by
            have h := pow_le_pow_right₀ (by linarith [h1A.1] : (1 : ℝ) ≤ 1 + (A + lam₀)) (by norm_num : 1 ≤ 4)
            simpa using h
          nlinarith
        exact (Real.log_le_log (by linarith [h1A.1]) h1').trans h2A
      have hA13_ge1 : 1 ≤ A ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith [h1A.1]) (by norm_num)
      have hA23 : A ^ ((2 : ℝ) / 3) = A ^ ((1 : ℝ) / 3) * A ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hA_pos]; norm_num
      rw [div_le_iff₀ (by positivity)] at hA13
      rw [hA23]
      nlinarith [Real.rpow_pos_of_pos hA_pos ((1 : ℝ) / 3), mul_le_mul_of_nonneg_left hlog1 hClow_pos.le]
    filter_upwards [h1, h2, h3, h4] with A h1A h2A h3A h4A
    exact ⟨h1A.1, h1A.2.2, h1A.2.1, h2A, h3A, h4A⟩
  filter_upwards [hthm3, hev_setup, eventually_ge_atTop ((2 / c) ^ (3 : ℕ))] with A h3A hsetup hA_c opt Λ_A hΛ_nn hgap
  obtain ⟨hA2, hS1, hB2A, hlog_le, h2c_B4, htail_sm⟩ := hsetup
  have hA_pos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  by_contra hlt
  push_neg at hlt
  set Λ' := max 2 (Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)))
  have h2c_ge2 : 2 ≤ 2 * c * A ^ ((1 : ℝ) / 3) := by
    have hpow := Real.rpow_le_rpow (by positivity) hA_c (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow; norm_num at hpow
    rw [div_le_iff₀ (by positivity)] at hpow; linarith
  have hΛ'_ub : Λ' ≤ 2 * c * A ^ ((1 : ℝ) / 3) := max_le h2c_ge2 (by linarith)
  have hthm := hthm7 hA1 opt hS1 (le_max_left _ _) (le_max_right _ _) (hΛ'_ub.trans h2c_B4) hgap
  have hlow_k : c_lo * A ^ ((2 : ℝ) / 3) ≤ (opt.k : ℝ) := by
    have h1 := h3A opt
    have h2 : (((Finset.univ.filter (fun i : Fin opt.k => (A + lam₀) / 4 ≤ opt.pts i + lam₀ ∧
        opt.pts i + lam₀ ≤ 3 * (A + lam₀) / 4)).image (fun i => opt.pts i + lam₀)).card : ℝ) ≤ (opt.k : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
    dsimp only [c_lo] at h1 ⊢; linarith
  -- From `hthm`, `opt.k ≤ 6 √(A + lam₀) √Λ' + 5 Λ' + 2 + C_low log(1 + B)`!
  have hdenom : (1 / 2 : ℝ) * Real.sqrt Λ' ≤ 4 * Real.sqrt Λ' / Real.exp 1 - 1 := by
    have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h4e : (147 / 100 : ℝ) ≤ 4 / Real.exp 1 := by rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
    have hrt : (14 / 10 : ℝ) ≤ Real.sqrt Λ' := by rw [Real.le_sqrt (by norm_num) (by linarith [le_max_left 2 (Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)))])]; linarith [le_max_left 2 (Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)))]
    have h1 : (147 / 100 : ℝ) * Real.sqrt Λ' ≤ 4 * Real.sqrt Λ' / Real.exp 1 := by rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right h4e (Real.sqrt_nonneg _)
    linarith
  have hterm1 : (Λ' + 1) * (rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1)) ≤
      6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by
    have hΛ'2 : 2 ≤ Λ' := le_max_left _ _
    have hΛ'1 : Λ' + 1 ≤ (3 / 2 : ℝ) * Λ' := by linarith
    have hdiv : rootCoord (A + lam₀) / (4 * Real.sqrt Λ' / Real.exp 1 - 1) ≤
        rootCoord (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ') :=
      div_le_div_of_nonneg_left (by unfold rootCoord; positivity) (by positivity) hdenom
    have hcalc : (3 / 2 : ℝ) * Λ' * (rootCoord (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ')) =
        6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by
      unfold rootCoord
      have hsq : Real.sqrt Λ' * Real.sqrt Λ' = Λ' := Real.mul_self_sqrt (by linarith)
      have hne : Real.sqrt Λ' ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      calc (3 / 2 : ℝ) * Λ' * (2 * Real.sqrt (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ'))
          = (3 / 2 : ℝ) * (Real.sqrt Λ' * Real.sqrt Λ') * (2 * Real.sqrt (A + lam₀) / ((1 / 2 : ℝ) * Real.sqrt Λ')) := by rw [hsq]
        _ = 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' := by field_simp [hne]; ring
    exact (mul_le_mul hΛ'1 hdiv (div_nonneg (by unfold rootCoord; positivity) (by linarith [Real.sqrt_nonneg Λ'])) (by linarith)).trans_eq hcalc
  have hmain_term : 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ' < (c_lo / 2) * A ^ ((2 : ℝ) / 3) := by
    have hrtB : Real.sqrt (A + lam₀) ≤ 2 * Real.sqrt A := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [mul_pow, Real.sq_sqrt hA_pos.le]; linarith
    have hrtΛ : Real.sqrt Λ' ≤ Real.sqrt (2 * c) * A ^ ((1 : ℝ) / 6) := by
      have h1 := Real.sqrt_le_sqrt hΛ'_ub
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * c by positivity),
        Real.sqrt_eq_rpow (A ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hA_pos.le,
        show ((1 : ℝ) / 3) * (1 / 2) = 1 / 6 by norm_num] at h1
      exact h1
    have hrt2c : Real.sqrt (2 * c) < c_lo / 25 := by
      dsimp only [c]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have h2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      nlinarith
    have hA23 : Real.sqrt A * A ^ ((1 : ℝ) / 6) = A ^ ((2 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
    calc 6 * Real.sqrt (A + lam₀) * Real.sqrt Λ'
        ≤ 6 * (2 * Real.sqrt A) * (Real.sqrt (2 * c) * A ^ ((1 : ℝ) / 6)) := by gcongr
      _ = 12 * Real.sqrt (2 * c) * (Real.sqrt A * A ^ ((1 : ℝ) / 6)) := by ring
      _ = 12 * Real.sqrt (2 * c) * A ^ ((2 : ℝ) / 3) := by rw [hA23]
      _ < (c_lo / 2) * A ^ ((2 : ℝ) / 3) := by nlinarith [Real.rpow_pos_of_pos hA_pos ((2 : ℝ) / 3)]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [mul_add] at hthm
  linarith [mul_le_mul_of_nonneg_right he3.le (by linarith [le_max_left 2 (Λ_A + Real.log (K * (1 + (A + lam₀)) ^ (4 : ℕ)))] : (0 : ℝ) ≤ Λ')]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
