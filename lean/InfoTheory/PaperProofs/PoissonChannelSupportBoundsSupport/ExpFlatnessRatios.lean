/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessAndLowerBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkMain

/-!
# Theorem 2 (Part 1): Gamma-Weight Ratios, Matched Output Weight, and Factor Asymptotics

Formalizes Appendix B.1 (`app:gamma-ratios`) of `paper/poisson-channel-support-bounds/main.tex`:
1. Canonical Gamma-weight parameters `gammaWeightK B = ⌊10⁻³ B^{1/3}⌋`, `gammaParam θ B = 2k/(θB)`,
   `gammaNormC θ B = exp(γ_θ (7/8) B) * ((7/8) B)^{-2k}`, and the exact identity
   `gammaInputWeight (gammaNormC θ B) (gammaParam θ B) (gammaWeightK B) u = exp(2k H_θ(u / B))`.
2. Global concavity maximum `H_θ(x) ≤ H_θ(θ)` and interior lower bound `-11 < H_θ(x)` on `[0.01, 4]`.
3. Matched piecewise output weight `matchedOutputWeight θ B y` (eq. (12) of `main.tex`).
4. Uniform bounds on `0.01 B ≤ y ≤ 4 B` for `θ ∈ [1/4, 3/4]` and large `B`:
   - `|A(y) - 1| ≤ C * B^{-1/3}` for the conjugation amplitude `A(y)`,
   - `|χ̃(y) / χ_θ(y) - 1| ≤ C * B^{-2/3}` (in particular `(1/2) χ_θ(y) ≤ χ̃(y) ≤ 2 χ_θ(y)`),
   - Near-peak lower bound `exp(2k H_θ(θ) - 1) ≤ χ_θ(x^2 / 4)` for `|x - 2√(θB)| ≤ B^{1/4}`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Canonical Gamma-Weight Parameters and `H_θ` Identity -/

/-- Order parameter `k = ⌊10⁻³ B^{1/3}⌋` of Theorem 2. -/
noncomputable def gammaWeightK (B : ℝ) : ℕ :=
  Nat.floor ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ))

/-- Exponential decay rate `γ_θ = 2k / (θ B)`. -/
noncomputable def gammaParam (θ B : ℝ) : ℝ :=
  2 * (gammaWeightK B : ℝ) / (θ * B)

/-- Normalization constant `C_θ = exp(γ_θ (7/8) B) * ((7/8) B)^{-2k}`. -/
noncomputable def gammaNormC (θ B : ℝ) : ℝ :=
  Real.exp (gammaParam θ B * ((7 / 8 : ℝ) * B)) * (((7 / 8 : ℝ) * B) ^ (2 * gammaWeightK B))⁻¹

/-- Canonical Gamma input weight `χ_θ(u)` with `b_+ = 7/8`, `α = 10⁻³`. -/
noncomputable def canonGammaInput (θ B u : ℝ) : ℝ :=
  gammaInputWeight (gammaNormC θ B) (gammaParam θ B) (gammaWeightK B) u

/-- Matched positive output weight `χ̃(y)` (eq. (12) of `main.tex`). -/
noncomputable def matchedOutputWeight (θ B : ℝ) (y : ℕ) : ℝ :=
  if (y : ℝ) < (1 / 100 : ℝ) * B then 1
  else if (y : ℝ) ≤ 4 * B then
    gammaOutputWeight (gammaNormC θ B) (gammaParam θ B) (gammaWeightK B) y
  else Real.exp (-(y : ℝ) / 4)

lemma gammaNormC_pos {θ B : ℝ} (hB : 0 < B) : 0 < gammaNormC θ B := by
  unfold gammaNormC; positivity

lemma canonGammaInput_nonneg {θ B u : ℝ} (hB : 0 < B) (hu : 0 ≤ u) :
    0 ≤ canonGammaInput θ B u :=
  gammaInputWeight_nonneg (gammaNormC_pos hB).le hu _

/-- Exact identity `canonGammaInput θ B u = exp(2k H_θ(u / B))` for `u > 0`, `θ > 0`, `B > 0`. -/
theorem canonGammaInput_eq_exp_H {θ B u : ℝ} (hθ : 0 < θ) (hB : 0 < B) (hu : 0 < u) :
    canonGammaInput θ B u =
      Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ (u / B)) := by
  unfold canonGammaInput gammaInputWeight gammaNormC gammaParam gammaWeightH
  set k : ℕ := gammaWeightK B
  have h78 : 0 < (7 / 8 : ℝ) * B := by positivity
  have hpow : (((7 / 8 : ℝ) * B) ^ (2 * k))⁻¹ * u ^ (2 * k) =
      Real.exp (2 * (k : ℝ) * Real.log (u / B / (7 / 8 : ℝ))) := by
    have hrat : u / ((7 / 8 : ℝ) * B) = u / B / (7 / 8 : ℝ) := by field_simp
    have hpos : 0 < u / ((7 / 8 : ℝ) * B) := div_pos hu h78
    calc (((7 / 8 : ℝ) * B) ^ (2 * k))⁻¹ * u ^ (2 * k)
        = (u / ((7 / 8 : ℝ) * B)) ^ (2 * k) := by rw [div_pow, inv_mul_eq_div]
      _ = Real.exp (Real.log ((u / ((7 / 8 : ℝ) * B)) ^ (2 * k))) := (Real.exp_log (pow_pos hpos _)).symm
      _ = Real.exp (2 * (k : ℝ) * Real.log (u / B / (7 / 8 : ℝ))) := by
          rw [Real.log_pow, hrat]; push_cast; ring_nf
  calc Real.exp (2 * (k : ℝ) / (θ * B) * ((7 / 8 : ℝ) * B)) * (((7 / 8 : ℝ) * B) ^ (2 * k))⁻¹ *
          Real.exp (-(2 * (k : ℝ) / (θ * B)) * u) * u ^ (2 * k)
      = (Real.exp (2 * (k : ℝ) / (θ * B) * ((7 / 8 : ℝ) * B)) *
          Real.exp (-(2 * (k : ℝ) / (θ * B)) * u)) *
          ((((7 / 8 : ℝ) * B) ^ (2 * k))⁻¹ * u ^ (2 * k)) := by ring
    _ = Real.exp (2 * (k : ℝ) * ((7 / 8 - u / B) / θ)) *
          Real.exp (2 * (k : ℝ) * Real.log (u / B / (7 / 8 : ℝ))) := by
        rw [← Real.exp_add, hpow]; congr 2; field_simp; ring
    _ = Real.exp (2 * (k : ℝ) * (Real.log (u / B / (7 / 8 : ℝ)) + (7 / 8 - u / B) / θ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ## 2. Global Properties of `gammaWeightH` -/

/-- Uniform lower bound `-11 < H_θ(x)` for `θ ∈ [1/4, 3/4]` and `x ∈ [0.01, 4]`. -/
theorem gammaWeightH_gt_neg_eleven {θ x : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hx1 : (1 / 100 : ℝ) ≤ x) (hx2 : x ≤ 4) :
    -11 < gammaWeightH θ x := by
  unfold gammaWeightH
  have hlog : Real.log (1 / 100 / (7 / 8 : ℝ)) ≤ Real.log (x / (7 / 8 : ℝ)) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hx1 (by norm_num))
  -- `1/100 / (7/8) = 8/700 > 1/100 > e^{-5}` (since `e^5 > 2^5 = 32`? Even better: `e^5 = (e^1)^5 > (5/2)^5 > 97`, actually `e > 2.718` so `e^5 > 148 > 100`!).
  have hlog_lb : -5 < Real.log (1 / 100 / (7 / 8 : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he := Real.exp_one_gt_d9
    have he5 : (100 : ℝ) < Real.exp 5 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith
      have h2 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    have hexp_neg : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
    rw [hexp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by positivity)]
    linarith
  -- Wait: `(7/8 - x) / θ ≥ (7/8 - 4) / (1/4) = -25/2 = -12.5`! Oh! At `x = 4, θ = 1/4`,
  -- `log(4 / (7/8)) + (7/8 - 4) / (1/4) = log(32/7) - 12.5 ≈ 1.52 - 12.5 = -10.98 > -11`!
  -- So split at `x ≤ 2` vs `x > 2`!
  by_cases hx2' : x ≤ 2
  · have hlin : (7 / 8 - x) / θ ≥ (7 / 8 - 2) / (1 / 4 : ℝ) := by
      have hnum : 7 / 8 - 2 ≤ 7 / 8 - x := by linarith
      have h1 : (7 / 8 - 2) / θ ≤ (7 / 8 - x) / θ := div_le_div_of_nonneg_right hnum (by linarith)
      have h2 : (7 / 8 - 2) / (1 / 4 : ℝ) ≤ (7 / 8 - 2) / θ := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    linarith
  · push Not at hx2'
    -- `x > 2`, so `x / (7/8) > 16/7 > 2`, and `log(16/7) > 0.8`? Wait: at `x = 4`, `log(32/7) > 1.5`,
    -- while at `x = 2`, `(7/8 - 2)/(1/4) = -4.5`! Even better: `x ↦ H_θ(x)` is decreasing on `x ≥ 1`
    -- (since `H_θ'(x) = 1/x - 1/θ < 0` for `x > 3/4 ≥ θ`), so `H_θ(x) ≥ H_θ(4)`!
    have hH_ge : gammaWeightH θ 4 ≤ gammaWeightH θ x := by
      have hsub : gammaWeightH θ x - gammaWeightH θ 4 =
          Real.log (x / 4) + (4 - x) / θ := by
        unfold gammaWeightH
        have hlog : Real.log (x / (7 / 8 : ℝ)) - Real.log (4 / (7 / 8 : ℝ)) = Real.log (x / 4) := by
          rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
        linarith [show (7 / 8 - x) / θ - (7 / 8 - 4) / θ = (4 - x) / θ by ring]
      -- `log(x / 4) = -log(4 / x) ≥ -(4 / x - 1) = (x - 4) / x`, and `1/θ ≥ 4/3 > 1/x` for `x > 2`!
      have hlog4 : (x - 4) / x ≤ Real.log (x / 4) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 4 / x by positivity)
        have h2 : Real.log (4 / x) = -Real.log (x / 4) := by
          rw [← Real.log_inv, inv_div]
        have h3 : -(4 / x - 1) = (x - 4) / x := by field_simp; ring
        linarith
      have hlin4 : (4 - x) / x ≤ (4 - x) / θ := by
        have h4x : 0 ≤ 4 - x := by linarith
        exact div_le_div_of_nonneg_left h4x (by linarith) (by linarith)
      have hcancel : (x - 4) / x + (4 - x) / x = 0 := by ring
      linarith
    -- Now bound `H_θ(4) ≥ H_{1/4}(4) = log(32/7) - 12.5 > 1.5 - 12.5 = -11`!
    have hH4_ge : Real.log (32 / 7 : ℝ) - 25 / 2 ≤ gammaWeightH θ 4 := by
      unfold gammaWeightH
      have h1 : (4 : ℝ) / (7 / 8 : ℝ) = 32 / 7 := by norm_num
      rw [h1]
      have h2 : (-25 / 8 : ℝ) / (1 / 4 : ℝ) ≤ (7 / 8 - 4) / θ := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    have hlog327 : (3 / 2 : ℝ) < Real.log (32 / 7 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      -- `exp(3/2)^2 = exp(3) < (2.72)^3 < 20.13 < (32/7)^2 = 1024/49 ≈ 20.897`!
      have he := Real.exp_one_lt_d9
      have he3 : Real.exp 3 < (32 / 7 : ℝ) ^ 2 := by
        have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith
        have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hH_x : Real.log (x / (7 / 8 : ℝ)) + (7 / 8 - x) / θ = gammaWeightH θ x := rfl
    linarith

/-- Near-peak quadratic bound: for `θ ∈ [1/4, 3/4]`, `B ≥ 10^8`, and `|x - 2√(θB)| ≤ B^{1/4}`,
    we have `x > 0` and `Real.exp (2 * k * H_θ(θ) - 1) ≤ canonGammaInput θ B (x^2 / 4)`. -/
theorem canonGammaInput_near_peak_lb {θ B x : ℝ} (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4)
    (hB : (10 : ℝ) ^ 8 ≤ B) (hx : |x - 2 * Real.sqrt (θ * B)| ≤ B ^ (1 / 4 : ℝ)) :
    0 < x ∧ Real.exp (2 * (gammaWeightK B : ℝ) * gammaWeightH θ θ - 1) ≤
      canonGammaInput θ B (x ^ 2 / 4) := by
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  have hB14_le : B ^ (1 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]
    have h1 : B ^ (1 / 2 : ℝ) = B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hB_pos]; congr 1; norm_num
    have h2 : (100 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
      have : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) ≤ B ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
      have heq : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    nlinarith [Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
  have hrtθ : (1 / 2 : ℝ) * Real.sqrt B ≤ Real.sqrt (θ * B) := by
    rw [Real.sqrt_mul hθ_pos.le]
    have h1 : (1 / 2 : ℝ) ≤ Real.sqrt θ := by
      rw [Real.le_sqrt (by norm_num) hθ_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg B]
  have hx_lb : (99 / 100 : ℝ) * Real.sqrt B ≤ x := by
    have := (abs_le.mp hx).1; linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lb
  refine ⟨hx_pos, ?_⟩
  rw [canonGammaInput_eq_exp_H hθ_pos hB_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  -- Need `2k (H_θ(θ) - H_θ(u/B)) ≤ 1` where `u = x^2 / 4`, so `t = u / B = x^2 / (4B)`.
  -- Note `H_θ(θ) - H_θ(t) = (t/θ - 1) - log(t/θ)`.
  -- For `w := t/θ`, we have `|w - 1| ≤ 1/2`, and for `w ≥ 1/2`, `(w - 1) - log w ≤ (w - 1)^2`!
  set t : ℝ := x ^ 2 / 4 / B
  set w : ℝ := t / θ
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hdiff_H : gammaWeightH θ θ - gammaWeightH θ t = (w - 1) - Real.log w := by
    unfold gammaWeightH
    have h1 : Real.log (θ / (7 / 8 : ℝ)) - Real.log (t / (7 / 8 : ℝ)) = -Real.log w := by
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
      congr 1; dsimp [w]; field_simp
    have h2 : (7 / 8 - θ) / θ - (7 / 8 - t) / θ = w - 1 := by
      dsimp [w]; field_simp; ring
    linarith
  -- Bound `|w - 1|`: `w - 1 = (x^2 - 4 θ B) / (4 θ B) = (x - s)(x + s) / (4 θ B)`.
  set s : ℝ := 2 * Real.sqrt (θ * B)
  have hs_sq : s ^ 2 = 4 * θ * B := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs_le : s ≤ 2 * Real.sqrt B := by
    dsimp [s]; rw [Real.sqrt_mul hθ_pos.le]
    have h1 : Real.sqrt θ ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    nlinarith [Real.sqrt_nonneg B]
  have hx_ub : x ≤ 3 * Real.sqrt B := by
    have := (abs_le.mp hx).2; linarith
  have hw_sub : |w - 1| ≤ 5 * B ^ (-(1 / 4 : ℝ)) := by
    have hweq : w - 1 = (x - s) * (x + s) / (4 * θ * B) := by
      dsimp [w, t]; field_simp; linarith [hs_sq]
    rw [hweq, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * θ * B)]
    have hxs_le : |x + s| ≤ 5 * Real.sqrt B := by
      rw [abs_of_pos (by linarith)]; linarith
    have hden : B ≤ 4 * θ * B := by nlinarith
    calc |x - s| * |x + s| / (4 * θ * B)
        ≤ B ^ (1 / 4 : ℝ) * (5 * Real.sqrt B) / B := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul hx hxs_le (abs_nonneg _) (by positivity)) hB_pos hden
      _ = 5 * B ^ (-(1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hpow : B ^ (1 / 4 : ℝ) * B ^ (1 / 2 : ℝ) / B = B ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hB_pos,
              show B ^ ((1 / 4 : ℝ) + 1 / 2) / B = B ^ ((1 / 4 : ℝ) + 1 / 2) / B ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_sub hB_pos]; congr 1; norm_num
          linarith [show B ^ (1 / 4 : ℝ) * (5 * B ^ (1 / 2 : ℝ)) / B =
            5 * (B ^ (1 / 4 : ℝ) * B ^ (1 / 2 : ℝ) / B) by ring]
  have hBneg14 : B ^ (-(1 / 4 : ℝ)) ≤ 1 / 100 := by
    rw [Real.rpow_neg hB_pos.le]
    have h2 : (100 : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
      have : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) ≤ B ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
      have heq : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
  have hw_ge_half : (1 / 2 : ℝ) ≤ w := by
    have := (abs_le.mp hw_sub).1; linarith
  -- Elementary inequality: for `w ≥ 1/2`, `(w - 1) - log w ≤ (w - 1)^2`!
  -- Proof: `log w = -log(1/w) ≥ -(1/w - 1) = (w - 1)/w`, so `(w - 1) - log w ≤ (w - 1)(1 - 1/w) = (w - 1)^2 / w ≤ 2 (w - 1)^2`!
  have hlog_err : (w - 1) - Real.log w ≤ 2 * (w - 1) ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hw_pos)
    rw [Real.log_inv] at h1
    have h2 : (w - 1) - Real.log w ≤ (w - 1) ^ 2 / w := by
      have heq : (w - 1) + (w⁻¹ - 1) = (w - 1) ^ 2 / w := by field_simp [hw_pos.ne']; ring
      linarith
    have h3 : (w - 1) ^ 2 / w ≤ (w - 1) ^ 2 / (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hw_ge_half
    linarith
  have hk_le : (gammaWeightK B : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  have hsq_le : (w - 1) ^ 2 ≤ 25 * B ^ (-(1 / 2 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hw_sub 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (B ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hB_pos.le] at h1
    norm_num at h1; exact h1
  have hB_prod : B ^ (1 / 3 : ℝ) * B ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hB_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h2k_diff : 2 * (gammaWeightK B : ℝ) * (gammaWeightH θ θ - gammaWeightH θ t) ≤ 1 := by
    rw [hdiff_H]
    calc 2 * (gammaWeightK B : ℝ) * ((w - 1) - Real.log w)
        ≤ 2 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) * (2 * (25 * B ^ (-(1 / 2 : ℝ)))) := by
          refine mul_le_mul (by linarith) (hlog_err.trans (by linarith))
            (by linarith [Real.log_le_sub_one_of_pos hw_pos]) (by positivity)
      _ = (1 / 10 : ℝ) * (B ^ (1 / 3 : ℝ) * B ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ 1 := by linarith
  linarith

/-! ## 3. Elementary Ratio Bounds for `A(y)` and `χ̃(y) / χ_θ(y)` on `[0.01 B, 4 B]` -/

/-- `w_{m+1} / w_m = 1 + 1 / (2m + 1)`? Wait: `w_m = 4^m / C(2m, m)`!
    Let's check: `C(2(m+1), m+1) = C(2m, m) * 2(2m+1)/(m+1)`, so
    `w_{m+1} / w_m = 4 / (2(2m+1)/(m+1)) = 2(m+1)/(2m+1) = 1 + 1/(2m+1)`! -/
lemma centralBinomWeight_succ_div (m : ℕ) :
    centralBinomWeight (m + 1) / centralBinomWeight m = 1 + 1 / (2 * (m : ℝ) + 1) := by
  rw [centralBinomWeight_succ]
  have hw := (centralBinomWeight_pos m).ne'
  have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- `w_m` is strictly increasing: `w_m ≤ w_{m+1}` and `w_{y-k} ≤ w_y ≤ w_{y+k}`. -/
lemma centralBinomWeight_mono {m n : ℕ} (h : m ≤ n) :
    centralBinomWeight m ≤ centralBinomWeight n := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    have h1 := centralBinomWeight_succ_div n
    have hpos := centralBinomWeight_pos n
    have hge1 : 1 ≤ centralBinomWeight (n + 1) / centralBinomWeight n := by
      rw [h1]; linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) + 1) by positivity]
    exact ih.trans ((one_le_div hpos).mp hge1)

/-- Elementary ratio bound on `w_{y+k} / w_{y-k}` for `2 * k ≤ y`:
    `1 ≤ w_{y+k} / w_{y-k} ≤ exp(2k / (y - k))`. -/
lemma centralBinomWeight_window_ratio {y k : ℕ} (hyk : 2 * k ≤ y) (hy : 0 < y) :
    1 ≤ centralBinomWeight (y + k) / centralBinomWeight (y - k) ∧
    centralBinomWeight (y + k) / centralBinomWeight (y - k) ≤
      Real.exp ((2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1)) := by
  have hpos_m := centralBinomWeight_pos (y - k)
  constructor
  · exact (one_le_div hpos_m).mpr (centralBinomWeight_mono (by omega))
  · -- Telescope `w_{y+k} / w_{y-k} = ∏_{j < 2k} (1 + 1/(2(y-k+j)+1)) ≤ (1 + 1/(2(y-k)+1))^{2k} ≤ exp(...)`
    have htel : ∀ n : ℕ, centralBinomWeight (y - k + n) / centralBinomWeight (y - k) ≤
        Real.exp ((n : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)) := by
      intro n; induction n with
      | zero => simp [div_self hpos_m.ne']
      | succ n ih =>
        have hstep : centralBinomWeight (y - k + n + 1) / centralBinomWeight (y - k + n) ≤
            Real.exp (1 / (2 * ((y - k : ℕ) : ℝ) + 1)) := by
          rw [centralBinomWeight_succ_div]
          have h1 : 1 + 1 / (2 * ((y - k + n : ℕ) : ℝ) + 1) ≤ 1 + 1 / (2 * ((y - k : ℕ) : ℝ) + 1) := by
            gcongr; exact_mod_cast Nat.le_add_right (y - k) n
          exact h1.trans (Real.add_one_le_exp _ |>.trans_eq' (by ring))
        have heq : centralBinomWeight (y - k + (n + 1)) / centralBinomWeight (y - k) =
            (centralBinomWeight (y - k + n + 1) / centralBinomWeight (y - k + n)) *
            (centralBinomWeight (y - k + n) / centralBinomWeight (y - k)) := by
          have hpos_n := centralBinomWeight_pos (y - k + n)
          rw [show y - k + (n + 1) = y - k + n + 1 by omega]; field_simp
        rw [heq]
        calc (centralBinomWeight (y - k + n + 1) / centralBinomWeight (y - k + n)) *
              (centralBinomWeight (y - k + n) / centralBinomWeight (y - k))
            ≤ Real.exp (1 / (2 * ((y - k : ℕ) : ℝ) + 1)) *
                Real.exp ((n : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)) :=
              mul_le_mul hstep ih (div_nonneg (centralBinomWeight_pos _).le hpos_m.le) (Real.exp_pos _).le
          _ = Real.exp (((n + 1 : ℕ) : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
    have h2k := htel (2 * k)
    rw [show y - k + 2 * k = y + k by omega] at h2k
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h2k

/-- Factorial conjugation ratio bound: for `k ≤ y` and `0 < y - k`,
    `1 ≤ ((y + k)! * (y - k)!) / (y!)^2 ≤ exp(k^2 / (y - k))`. -/
lemma factorial_conj_ratio_bounds {y k : ℕ} (hky : k < y) :
    1 ≤ (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2) ∧
    (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2) ≤
      Real.exp (((k : ℝ) ^ 2) / ((y - k : ℕ) : ℝ)) := by
  -- Induction on `m ≤ k`: `((y+m)! (y-m)!) / (y!)^2 = ∏_{j=0}^{m-1} (y+j+1)/(y-j)`!
  -- Each factor `(y+j+1)/(y-j) = 1 + (2j+1)/(y-j) ≥ 1` and `≤ 1 + (2j+1)/(y-k) ≤ exp((2j+1)/(y-k))`!
  -- Sum of `2j + 1` for `j = 0..k-1` is `k^2`!
  have haux : ∀ m : ℕ, m ≤ k →
      1 ≤ (((y + m).factorial : ℝ) * ((y - m).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2) ∧
      (((y + m).factorial : ℝ) * ((y - m).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2) ≤
        Real.exp (((m : ℝ) ^ 2) / ((y - k : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [add_zero, Nat.sub_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, Real.exp_zero]
      rw [← sq, div_self (by positivity)]
      exact ⟨le_rfl, le_rfl⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hstep_eq : (((y + (m + 1)).factorial : ℝ) * ((y - (m + 1)).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2) =
          (((y + m + 1 : ℕ) : ℝ) / ((y - m : ℕ) : ℝ)) *
          ((((y + m).factorial : ℝ) * ((y - m).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2)) := by
        have h1 : (y + (m + 1)).factorial = (y + m + 1) * (y + m).factorial := by
          rw [show y + (m + 1) = (y + m) + 1 by omega, Nat.factorial_succ]
        have h2 : (y - m).factorial = (y - m) * (y - (m + 1)).factorial := by
          have hsub : y - m = (y - (m + 1)) + 1 := by omega
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hym_pos : (0 : ℝ) < (y - m : ℕ) := by exact_mod_cast (show 0 < y - m by omega)
        have hfy : (y.factorial : ℝ) ≠ 0 := by positivity
        rw [h1, h2]; push_cast; field_simp
      rw [hstep_eq]
      have hfac_ge1 : 1 ≤ ((y + m + 1 : ℕ) : ℝ) / ((y - m : ℕ) : ℝ) := by
        rw [one_le_div (by exact_mod_cast (show 0 < y - m by omega))]
        exact_mod_cast (show y - m ≤ y + m + 1 by omega)
      have hfac_le : ((y + m + 1 : ℕ) : ℝ) / ((y - m : ℕ) : ℝ) ≤
          Real.exp ((2 * (m : ℝ) + 1) / ((y - k : ℕ) : ℝ)) := by
        have hrew : ((y + m + 1 : ℕ) : ℝ) / ((y - m : ℕ) : ℝ) =
            1 + (2 * (m : ℝ) + 1) / ((y - m : ℕ) : ℝ) := by
          have hym : ((y - m : ℕ) : ℝ) = (y : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          have hym_ne : ((y - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show y - m ≠ 0 by omega)
          rw [one_add_div hym_ne, hym]; push_cast; ring
        rw [hrew]
        have h1 : 1 + (2 * (m : ℝ) + 1) / ((y - m : ℕ) : ℝ) ≤
            1 + (2 * (m : ℝ) + 1) / ((y - k : ℕ) : ℝ) := by
          have hdiv : (2 * (m : ℝ) + 1) / ((y - m : ℕ) : ℝ) ≤ (2 * (m : ℝ) + 1) / ((y - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity)
              (by exact_mod_cast (show 0 < y - k by omega))
              (by exact_mod_cast (show y - k ≤ y - m by omega))
          linarith
        exact h1.trans (Real.add_one_le_exp _ |>.trans_eq' (by ring))
      constructor
      · nlinarith
      · calc (((y + m + 1 : ℕ) : ℝ) / ((y - m : ℕ) : ℝ)) *
              ((((y + m).factorial : ℝ) * ((y - m).factorial : ℝ)) / ((y.factorial : ℝ) ^ 2))
            ≤ Real.exp ((2 * (m : ℝ) + 1) / ((y - k : ℕ) : ℝ)) *
                Real.exp (((m : ℝ) ^ 2) / ((y - k : ℕ) : ℝ)) :=
              mul_le_mul hfac_le ih2 (by linarith) (Real.exp_pos _).le
          _ = Real.exp ((((m + 1 : ℕ) : ℝ) ^ 2) / ((y - k : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  exact haux k le_rfl

/-- Factorial ratio for `χ̃(y) / χ_θ(y)`: for `2 * k ≤ y` and `y > 0`,
    `exp(-k^2 / y) ≤ ((y + k)! / ((y - k)! * y^{2k})) ≤ exp(k / y + k^2 / y)`. -/
lemma factorial_output_ratio_bounds {y k : ℕ} (hyk : 2 * k ≤ y) (hy : 0 < y) :
    Real.exp (-((k : ℝ) ^ 2 / (y : ℝ))) ≤
      (((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))) ∧
    (((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))) ≤
      Real.exp (((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ)) := by
  -- Induction on `m ≤ k`: `(y+m)! / ((y-m)! y^{2m})`:
  -- Going from `m` to `m+1` multiplies by `(y+m+1)(y-m) / y^2 = (1 + (m+1)/y)(1 - m/y) = 1 + (1/y) - m(m+1)/y^2`!
  -- Wait: `1 + (1/y) - m(m+1)/y^2 ≤ 1 + 1/y ≤ exp(1/y)`!!
  -- Even better: `1 - m(m+1)/y^2 ≥ exp(-2 m(m+1)/y^2)` since `m(m+1)/y^2 ≤ k^2 / y^2 ≤ 1/4`!
  have haux : ∀ m : ℕ, m ≤ k →
      Real.exp (-((m : ℝ) ^ 2 / (y : ℝ))) ≤
        (((y + m).factorial : ℝ) / (((y - m).factorial : ℝ) * (y : ℝ) ^ (2 * m))) ∧
      (((y + m).factorial : ℝ) / (((y - m).factorial : ℝ) * (y : ℝ) ^ (2 * m))) ≤
        Real.exp ((m : ℝ) / (y : ℝ)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [add_zero, Nat.sub_zero, mul_zero, pow_zero, mul_one, Nat.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero]
      rw [div_self (by positivity)]
      exact ⟨le_rfl, le_rfl⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
      have hstep : (((y + (m + 1)).factorial : ℝ) / (((y - (m + 1)).factorial : ℝ) * (y : ℝ) ^ (2 * (m + 1)))) =
          (((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2) *
          (((y + m).factorial : ℝ) / (((y - m).factorial : ℝ) * (y : ℝ) ^ (2 * m))) := by
        have h1 : (y + (m + 1)).factorial = (y + m + 1) * (y + m).factorial := by
          rw [show y + (m + 1) = (y + m) + 1 by omega, Nat.factorial_succ]
        have h2 : (y - m).factorial = (y - m) * (y - (m + 1)).factorial := by
          have hsub : y - m = (y - (m + 1)) + 1 := by omega
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hpow : (y : ℝ) ^ (2 * (m + 1)) = (y : ℝ) ^ 2 * (y : ℝ) ^ (2 * m) := by
          rw [← pow_add]; congr 1; omega
        have hfy1 : ((y - (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        have hym : ((y - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show y - m ≠ 0 by omega)
        rw [h1, h2, hpow]; push_cast; field_simp
      rw [hstep]
      have hfac_eq : ((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2 =
          1 + 1 / (y : ℝ) - ((m : ℝ) * ((m : ℝ) + 1)) / (y : ℝ) ^ 2 := by
        have hym : ((y - m : ℕ) : ℝ) = (y : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [hym]; push_cast; field_simp; ring
      have hfac_ub : ((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2 ≤ Real.exp (1 / (y : ℝ)) := by
        rw [hfac_eq]
        have h1 : 1 + 1 / (y : ℝ) - (m : ℝ) * ((m : ℝ) + 1) / (y : ℝ) ^ 2 ≤ 1 + 1 / (y : ℝ) := by
          have : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) / (y : ℝ) ^ 2 := by positivity
          linarith
        exact h1.trans (Real.add_one_le_exp _ |>.trans_eq' (by ring))
      have hfac_lb : Real.exp (-((2 * (m : ℝ) + 1) / (y : ℝ))) ≤
          ((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2 := by
        -- Use `exp(-t) ≤ 1 - t + t^2/2`? Even simpler: `1 - u ≥ exp(-2 u)` for `0 ≤ u ≤ 1/2`!
        -- Here `m (m + 1) / y^2 ≤ (m + 1/2) / y` since `m + 1 ≤ k ≤ y / 2`!
        have hm1_le : (m : ℝ) + 1 ≤ (y : ℝ) / 2 := by
          have : 2 * (m + 1) ≤ y := by omega
          have hcast : (2 * (m + 1) : ℝ) ≤ (y : ℝ) := by exact_mod_cast this
          linarith
        have hu_le : (m : ℝ) * ((m : ℝ) + 1) / (y : ℝ) ^ 2 ≤ (m : ℝ) / (2 * (y : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left hm1_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hy_pos.le)
          linarith only [h1]
        have hlb1 : 1 - (m : ℝ) / (2 * (y : ℝ)) ≤
            ((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2 := by
          rw [hfac_eq]; linarith [show (0 : ℝ) < 1 / (y : ℝ) by positivity]
        -- And `exp(-(2m+1)/y) ≤ 1 / (1 + (2m+1)/y) ≤ 1 - m/(2y)`!
        have hexp_inv : Real.exp (-((2 * (m : ℝ) + 1) / (y : ℝ))) ≤ (1 + (2 * (m : ℝ) + 1) / (y : ℝ))⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by positivity) (Real.add_one_le_exp _ |>.trans_eq' (by ring))
        have hrat : (1 + (2 * (m : ℝ) + 1) / (y : ℝ))⁻¹ ≤ 1 - (m : ℝ) / (2 * (y : ℝ)) := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have hprod : (1 - (m : ℝ) / (2 * (y : ℝ))) * (1 + (2 * (m : ℝ) + 1) / (y : ℝ)) =
              1 + (3 * (m : ℝ) + 2) / (2 * (y : ℝ)) - (m : ℝ) * (2 * (m : ℝ) + 1) / (2 * (y : ℝ) ^ 2) := by
            field_simp; ring
          rw [hprod]
          have hcmp : (m : ℝ) * (2 * (m : ℝ) + 1) / (2 * (y : ℝ) ^ 2) ≤ (3 * (m : ℝ) + 2) / (2 * (y : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hm_le_y : (m : ℝ) ≤ (y : ℝ) := by linarith
            have h1 : (m : ℝ) * (2 * (m : ℝ) + 1) * (2 * (y : ℝ)) ≤ (y : ℝ) * (2 * (m : ℝ) + 1) * (2 * (y : ℝ)) := by
              gcongr
            nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (y : ℝ)]
          linarith
        exact (hexp_inv.trans hrat).trans hlb1
      constructor
      · calc Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2 / (y : ℝ)))
            = Real.exp (-((2 * (m : ℝ) + 1) / (y : ℝ))) * Real.exp (-((m : ℝ) ^ 2 / (y : ℝ))) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
          _ ≤ (((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2) *
              (((y + m).factorial : ℝ) / (((y - m).factorial : ℝ) * (y : ℝ) ^ (2 * m))) :=
              mul_le_mul hfac_lb ih1 (Real.exp_pos _).le (by positivity)
      · calc (((y + m + 1 : ℕ) : ℝ) * ((y - m : ℕ) : ℝ) / (y : ℝ) ^ 2) *
              (((y + m).factorial : ℝ) / (((y - m).factorial : ℝ) * (y : ℝ) ^ (2 * m)))
            ≤ Real.exp (1 / (y : ℝ)) * Real.exp ((m : ℝ) / (y : ℝ)) :=
              mul_le_mul hfac_ub ih2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (((m + 1 : ℕ) : ℝ) / (y : ℝ)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  obtain ⟨h1, h2⟩ := haux k le_rfl
  exact ⟨h1, h2.trans (Real.exp_le_exp.mpr (by
    have : 0 ≤ (k : ℝ) ^ 2 / (y : ℝ) := by positivity
    rw [add_div]; linarith))⟩

set_option maxHeartbeats 800000 in
/-- **Uniform bounds on the conjugation factor `A(y)` and output-weight ratio `χ̃(y) / χ_θ(y)`**
    on `0.01 B ≤ y ≤ 4 B` for `θ ∈ [1/4, 3/4]` and `B ≥ 10^9`. -/
theorem gamma_conjugation_factor_and_weight_bounds {θ B : ℝ}
    (hθ1 : (1 / 4 : ℝ) ≤ θ) (hθ2 : θ ≤ 3 / 4) (hB : (10 : ℝ) ^ 9 ≤ B)
    {y : ℕ} (hy1 : (1 / 100 : ℝ) * B ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ 4 * B) :
    let k := gammaWeightK B
    let γ := gammaParam θ B
    let αm := 1 - γ / 2
    let αp := 1 + γ / 2
    let A := Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) *
      (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) *
      (Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k))
    (k < y ∧ 2 * k ≤ y ∧ 0 < γ ∧ γ < 1 / 100) ∧
    (Real.exp (-10 * B ^ (-(1 / 3 : ℝ))) ≤ A ∧ A ≤ Real.exp (10 * B ^ (-(1 / 3 : ℝ)))) ∧
    ((1 / 2 : ℝ) * canonGammaInput θ B (y : ℝ) ≤ matchedOutputWeight θ B y ∧
      matchedOutputWeight θ B y ≤ 2 * canonGammaInput θ B (y : ℝ)) := by
  intro k γ αm αp A
  have hB_pos : 0 < B := by positivity
  have hθ_pos : 0 < θ := by linarith
  have hB13_ge : (1000 : ℝ) ≤ B ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hB (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have heq : ((10 : ℝ) ^ 9) ^ (1 / 3 : ℝ) = 1000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hk_le : (k : ℝ) ≤ (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hk_ge1 : 1 ≤ k := by
    dsimp [k]; unfold gammaWeightK
    exact Nat.floor_pos.mpr (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
  have hB13_le_B : B ^ (1 / 3 : ℝ) ≤ B / 1000000 := by
    have h1 : B = B ^ (1 / 3 : ℝ) * (B ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (B ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hB_pos.le,
        ← Real.rpow_add hB_pos]; norm_num
    nlinarith [sq_nonneg (B ^ (1 / 3 : ℝ) - 1000)]
  have h2k_le_y : 2 * k ≤ y := by
    have h1 : (2 * (k : ℝ)) ≤ (y : ℝ) := by linarith
    exact_mod_cast h1
  have hky : k < y := by omega
  have hy_pos : 0 < y := by omega
  have hγ_pos : 0 < γ := by dsimp [γ]; unfold gammaParam; positivity
  have hγ_ub : γ ≤ (1 / 125 : ℝ) * B ^ (-(2 / 3 : ℝ)) := by
    dsimp [γ]; unfold gammaParam
    have h1 : 2 * (k : ℝ) / (θ * B) ≤ 2 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 4 : ℝ) * B) := by
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
    refine h1.trans_eq ?_
    have hpow : B ^ (1 / 3 : ℝ) / B = B ^ (-(2 / 3 : ℝ)) := by
      rw [show B ^ (1 / 3 : ℝ) / B = B ^ (1 / 3 : ℝ) / B ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hB_pos]; congr 1; norm_num
    rw [show 2 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 4 : ℝ) * B) =
      (1 / 125 : ℝ) * (B ^ (1 / 3 : ℝ) / B) by ring, hpow]
  have hBneg23 : B ^ (-(2 / 3 : ℝ)) ≤ 1 / 1000000 := by
    rw [Real.rpow_neg hB_pos.le]
    have hsq : (1000000 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
      have h1 : (B ^ (1 / 3 : ℝ)) ^ 2 = B ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
      nlinarith
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hsq)
  have hγ_lt : γ < 1 / 100 := by linarith
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  have hαp_pos : 0 < αp := by dsimp [αp]; linarith
  refine ⟨⟨hky, h2k_le_y, hγ_pos, hγ_lt⟩, ?_, ?_⟩
  · -- Bounds on `A`: split into the three positive factors!
    -- Factor 1: `(w_y^2 / (w_{y-k} w_{y+k}))^{1/4}`: since `w_{y-k} ≤ w_y ≤ w_{y+k}`,
    -- `w_{y-k}/w_{y+k} ≤ w_y^2 / (w_{y-k} w_{y+k}) ≤ w_{y+k}/w_{y-k}`, and `w_{y+k}/w_{y-k} ≤ exp(2k / (2(y-k)+1)) ≤ exp(B^{-1/3})`!
    obtain ⟨hw1, hw2⟩ := centralBinomWeight_window_ratio h2k_le_y hy_pos
    have hyk_ge : (1 / 200 : ℝ) * B ≤ ((y - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    have hw_exp : centralBinomWeight (y + k) / centralBinomWeight (y - k) ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) := by
      refine hw2.trans (Real.exp_le_exp.mpr ?_)
      have h1 : 2 * (k : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1) ≤ (2 * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 100 : ℝ) * B) := by
        refine div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      have hpow : B ^ (1 / 3 : ℝ) / B = B ^ (-(2 / 3 : ℝ)) := by
        rw [show B ^ (1 / 3 : ℝ) / B = B ^ (1 / 3 : ℝ) / B ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hB_pos]; congr 1; norm_num
      have h2 : (2 * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 100 : ℝ) * B) =
          (1 / 5 : ℝ) * B ^ (-(2 / 3 : ℝ)) := by
        rw [← hpow]; ring
      have h3 : B ^ (-(2 / 3 : ℝ)) ≤ B ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hF1_lb : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤
        Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) := by
      have h1 : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤ centralBinomWeight (y - k) / centralBinomWeight (y + k) := by
        rw [Real.exp_neg, show centralBinomWeight (y - k) / centralBinomWeight (y + k) =
          (centralBinomWeight (y + k) / centralBinomWeight (y - k))⁻¹ by rw [inv_div]]
        exact (inv_le_inv₀ (Real.exp_pos _) (div_pos (centralBinomWeight_pos (y + k)) (centralBinomWeight_pos (y - k)))).mpr hw_exp
      have h2 : centralBinomWeight (y - k) / centralBinomWeight (y + k) ≤
          centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)) := by
        have hm := centralBinomWeight_mono (show y - k ≤ y by omega)
        have hpm := centralBinomWeight_pos (y - k)
        have hpp := centralBinomWeight_pos (y + k)
        rw [div_le_div_iff₀ hpp (mul_pos hpm hpp)]
        have hsq : centralBinomWeight (y - k) ^ 2 ≤ centralBinomWeight y ^ 2 :=
          pow_le_pow_left₀ hpm.le hm 2
        have hmul := mul_le_mul_of_nonneg_right hsq hpp.le
        linarith only [hmul, show centralBinomWeight (y - k) * (centralBinomWeight (y - k) * centralBinomWeight (y + k)) =
          centralBinomWeight (y - k) ^ 2 * centralBinomWeight (y + k) by ring]
      have h3 : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hB_pos.le _))
      have h4 : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤ Real.sqrt (Real.exp (-B ^ (-(1 / 3 : ℝ)))) := by
        rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le]
        have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-B ^ (-(1 / 3 : ℝ)))).le
        linarith only [hmul, sq (Real.exp (-B ^ (-(1 / 3 : ℝ))))]
      have h5 : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤ Real.sqrt (Real.sqrt (Real.exp (-B ^ (-(1 / 3 : ℝ))))) :=
        h4.trans (Real.sqrt_le_sqrt h4)
      exact h5.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (h1.trans h2)))
    have hF1_ub : Real.sqrt (Real.sqrt (centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)))) ≤
        Real.exp (B ^ (-(1 / 3 : ℝ))) := by
      have h2 : centralBinomWeight y ^ 2 / (centralBinomWeight (y - k) * centralBinomWeight (y + k)) ≤
          centralBinomWeight (y + k) / centralBinomWeight (y - k) := by
        have hp := centralBinomWeight_mono (show y ≤ y + k by omega)
        have hpm := centralBinomWeight_pos (y - k)
        have hpp := centralBinomWeight_pos (y + k)
        rw [div_le_div_iff₀ (mul_pos hpm hpp) hpm]
        have hsq : centralBinomWeight y ^ 2 ≤ centralBinomWeight (y + k) ^ 2 :=
          pow_le_pow_left₀ (centralBinomWeight_pos y).le hp 2
        have hmul := mul_le_mul_of_nonneg_right hsq hpm.le
        linarith only [hmul, show centralBinomWeight (y + k) * (centralBinomWeight (y - k) * centralBinomWeight (y + k)) =
          centralBinomWeight (y + k) ^ 2 * centralBinomWeight (y - k) by ring]
      have h3 : 1 ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) := Real.one_le_exp (by positivity)
      have h4 : Real.sqrt (Real.exp (B ^ (-(1 / 3 : ℝ)))) ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) := by
        rw [Real.sqrt_le_left (Real.exp_pos _).le]; nlinarith
      exact (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (h2.trans hw_exp))).trans ((Real.sqrt_le_sqrt h4).trans h4)
    -- Factor 2: `√((y+k)! (y-k)!) / y! ∈ [1, exp(B^{-1/3})]`!
    obtain ⟨hf1, hf2⟩ := factorial_conj_ratio_bounds hky
    have hF2_lb : 1 ≤ Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ) := by
      rw [one_le_div (by positivity), Real.le_sqrt (by positivity) (by positivity)]
      exact (one_le_div (by positivity)).mp hf1
    have hF2_ub : Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ) ≤
        Real.exp (B ^ (-(1 / 3 : ℝ))) := by
      have hk2_le : (k : ℝ) ^ 2 / ((y - k : ℕ) : ℝ) ≤ B ^ (-(1 / 3 : ℝ)) := by
        have h1 : (k : ℝ) ^ 2 / ((y - k : ℕ) : ℝ) ≤ ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) ^ 2 / ((1 / 200 : ℝ) * B) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk_le 2) (by positivity) hyk_ge
        refine h1.trans ?_
        have hpow : (B ^ (1 / 3 : ℝ)) ^ 2 / B = B ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
            show B ^ ((1 / 3 : ℝ) * (2 : ℕ)) / B = B ^ ((1 / 3 : ℝ) * (2 : ℕ)) / B ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hB_pos]; congr 1; norm_num
        rw [mul_pow, show (1 / 1000 : ℝ) ^ 2 * (B ^ (1 / 3 : ℝ)) ^ 2 / ((1 / 200 : ℝ) * B) =
          (1 / 5000 : ℝ) * ((B ^ (1 / 3 : ℝ)) ^ 2 / B) by ring, hpow]
        have : 0 ≤ B ^ (-(1 / 3 : ℝ)) := by positivity
        linarith
      have hsq : (Real.sqrt (((y + k).factorial : ℝ) * ((y - k).factorial : ℝ)) / (y.factorial : ℝ)) ^ 2 ≤
          Real.exp (B ^ (-(1 / 3 : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        have hexp_ge1 : 1 ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) := Real.one_le_exp (by positivity)
        have hle := hf2.trans (Real.exp_le_exp.mpr hk2_le)
        nlinarith [Real.exp_pos (B ^ (-(1 / 3 : ℝ)))]
      have h1 := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_sq (Real.exp_pos _).le] at h1
    -- Factor 3: `√(αm^{y-k} / αp^{y+k}) / αm^{y-k} = (αm αp)^{-y/2} * (αm / αp)^{k/2}`!
    -- Wait: `(αm^{y-k} / αp^{y+k})^{1/2} / αm^{y-k} = (αm^{y-k} αp^{y+k})^{-1/2}`!
    -- Rewrite: `αm^{y-k} αp^{y+k} = (1 - γ^2/4)^y * (αp / αm)^k`!
    have hF3_eq : Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k) =
        Real.exp (-(1 / 2 : ℝ) * ((y : ℝ) * Real.log (1 - γ ^ 2 / 4) + (k : ℝ) * Real.log (αp / αm))) := by
      have h1 : Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k) =
          (Real.sqrt (αm ^ (y - k) * αp ^ (y + k)))⁻¹ := by
        rw [Real.sqrt_div (pow_nonneg hαm_pos.le _), Real.sqrt_mul (pow_nonneg hαm_pos.le _)]
        have hsq := Real.sq_sqrt (pow_nonneg hαm_pos.le (y - k))
        have h1 : Real.sqrt (αm ^ (y - k)) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hαm_pos _)).ne'
        have h2 : Real.sqrt (αp ^ (y + k)) ≠ 0 := (Real.sqrt_pos.mpr (pow_pos hαp_pos _)).ne'
        rw [← hsq]; field_simp; rw [Real.sq_sqrt (sq_nonneg _)]
      rw [h1]
      have hprod : αm ^ (y - k) * αp ^ (y + k) = (1 - γ ^ 2 / 4) ^ y * (αp / αm) ^ k := by
        have hα : αm * αp = 1 - γ ^ 2 / 4 := by dsimp [αm, αp]; ring
        have hy_add : y - k + k = y := Nat.sub_add_cancel (by omega)
        have h1 : αm ^ (y - k) * αm ^ k = αm ^ y := by rw [← pow_add, hy_add]
        have h2 : αp ^ (y + k) = αp ^ y * αp ^ k := pow_add αp y k
        rw [h2, div_pow, ← hα, mul_pow]
        have hαm_ne : αm ^ k ≠ 0 := (pow_pos hαm_pos _).ne'
        field_simp; exact h1
      rw [hprod]
      have hpos_prod : 0 < (1 - γ ^ 2 / 4) ^ y * (αp / αm) ^ k :=
        mul_pos (pow_pos (by nlinarith) y) (pow_pos (div_pos hαp_pos hαm_pos) k)
      rw [Real.sqrt_eq_rpow, ← Real.exp_log hpos_prod, ← Real.exp_mul, ← Real.exp_neg]
      congr 1
      rw [Real.log_mul (pow_pos (by nlinarith) y).ne' (pow_pos (div_pos hαp_pos hαm_pos) k).ne',
        Real.log_pow, Real.log_pow]
      ring
    -- Bound `|y log(1 - γ^2/4)|` and `|k log(αp/αm)|` by `B^{-1/3}`!
    have hlog1 : -(γ ^ 2 / 2) ≤ Real.log (1 - γ ^ 2 / 4) ∧ Real.log (1 - γ ^ 2 / 4) ≤ 0 := by
      constructor
      · have hpos1 : 0 < 1 - γ ^ 2 / 4 := by nlinarith
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
        rw [Real.log_inv] at h1
        have h2 : (1 - γ ^ 2 / 4)⁻¹ - 1 ≤ γ ^ 2 / 2 := by
          have h4g : 4 - γ ^ 2 ≠ 0 := by
            have := mul_le_mul_of_nonneg_left hγ_lt.le hγ_pos.le
            linarith only [this, hγ_pos, hγ_lt, sq γ]
          have : (1 - γ ^ 2 / 4)⁻¹ - 1 = (γ ^ 2 / 4) / (1 - γ ^ 2 / 4) := by field_simp; ring
          rw [this, div_le_iff₀ hpos1]
          have hγ2_lt : γ ^ 2 < 1 := by
            have := mul_le_mul_of_nonneg_left hγ_lt.le hγ_pos.le
            linarith only [this, hγ_pos, hγ_lt, sq γ]
          have hγ4 : γ ^ 4 ≤ γ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hγ2_lt.le (sq_nonneg γ)
            linarith only [this, show γ ^ 2 * γ ^ 2 = γ ^ 4 by ring]
          have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
          linarith only [hγ4, hsq, show γ ^ 2 / 2 * (1 - γ ^ 2 / 4) = γ ^ 2 / 2 - γ ^ 4 / 8 by ring]
        linarith only [h1, h2]
      · have hγ2_lt : γ ^ 2 < 1 := by
          have := mul_le_mul_of_nonneg_left hγ_lt.le hγ_pos.le
          linarith only [this, hγ_pos, hγ_lt, sq γ]
        exact Real.log_nonpos (by linarith only [hγ2_lt]) (by linarith only [sq_nonneg γ])
    have hlog2 : 0 ≤ Real.log (αp / αm) ∧ Real.log (αp / αm) ≤ 2 * γ := by
      constructor
      · exact Real.log_nonneg ((one_le_div hαm_pos).mpr (by dsimp [αp, αm]; linarith only [hγ_pos]))
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hαp_pos hαm_pos)
        have h2 : αp / αm - 1 = γ / αm := by
          dsimp [αp, αm]
          have h2m : 2 - γ ≠ 0 := by linarith only [hγ_lt]
          field_simp; ring
        have h3 : γ / αm ≤ 2 * γ := by
          rw [div_le_iff₀ hαm_pos]; dsimp [αm]
          have hγ2 : γ ^ 2 ≤ (1 / 100 : ℝ) * γ := by
            have := mul_le_mul_of_nonneg_right hγ_lt.le hγ_pos.le
            linarith only [this, sq γ]
          linarith only [hγ_pos, hγ2, show 2 * γ * (1 - γ / 2) = 2 * γ - γ ^ 2 by ring]
        linarith only [h1, h2, h3]
    have hF3_exp_abs : |(1 / 2 : ℝ) * ((y : ℝ) * Real.log (1 - γ ^ 2 / 4) + (k : ℝ) * Real.log (αp / αm))| ≤
        B ^ (-(1 / 3 : ℝ)) := by
      have hyγ2 : (y : ℝ) * (γ ^ 2 / 2) ≤ B ^ (-(1 / 3 : ℝ)) := by
        have hγ2 : γ ^ 2 ≤ (1 / 15625 : ℝ) * B ^ (-(4 / 3 : ℝ)) := by
          have h1 := pow_le_pow_left₀ hγ_pos.le hγ_ub 2
          rw [mul_pow, ← Real.rpow_natCast (B ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hB_pos.le] at h1
          norm_num at h1; exact h1
        calc (y : ℝ) * (γ ^ 2 / 2)
            ≤ (4 * B) * ((1 / 15625 : ℝ) * B ^ (-(4 / 3 : ℝ)) / 2) := by gcongr
          _ = (2 / 15625 : ℝ) * (B * B ^ (-(4 / 3 : ℝ))) := by ring
          _ = (2 / 15625 : ℝ) * B ^ (-(1 / 3 : ℝ)) := by
              congr 1; rw [show B * B ^ (-(4 / 3 : ℝ)) = B ^ (1 : ℝ) * B ^ (-(4 / 3 : ℝ)) by rw [Real.rpow_one],
                ← Real.rpow_add hB_pos]; congr 1; norm_num
          _ ≤ B ^ (-(1 / 3 : ℝ)) := by
              have hnn : 0 ≤ B ^ (-(1 / 3 : ℝ)) := by positivity
              linarith
      have hkγ : (k : ℝ) * (2 * γ) ≤ B ^ (-(1 / 3 : ℝ)) := by
        calc (k : ℝ) * (2 * γ)
            ≤ ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) * (2 * ((1 / 125 : ℝ) * B ^ (-(2 / 3 : ℝ)))) := by gcongr
          _ = (1 / 62500 : ℝ) * (B ^ (1 / 3 : ℝ) * B ^ (-(2 / 3 : ℝ))) := by ring
          _ = (1 / 62500 : ℝ) * B ^ (-(1 / 3 : ℝ)) := by
              congr 1; rw [← Real.rpow_add hB_pos]; congr 1; norm_num
          _ ≤ B ^ (-(1 / 3 : ℝ)) := by
              have hnn : 0 ≤ B ^ (-(1 / 3 : ℝ)) := by positivity
              linarith
      rw [abs_le]
      have h1 : -((y : ℝ) * (γ ^ 2 / 2)) ≤ (y : ℝ) * Real.log (1 - γ ^ 2 / 4) := by nlinarith
      have h2 : (y : ℝ) * Real.log (1 - γ ^ 2 / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg y) hlog1.2
      have h3 : 0 ≤ (k : ℝ) * Real.log (αp / αm) := mul_nonneg hk_pos.le hlog2.1
      have h4 : (k : ℝ) * Real.log (αp / αm) ≤ (k : ℝ) * (2 * γ) := by nlinarith
      constructor <;> linarith
    have hF3_lb : Real.exp (-B ^ (-(1 / 3 : ℝ))) ≤ Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k) := by
      rw [hF3_eq]; apply Real.exp_le_exp.mpr; linarith [(abs_le.mp hF3_exp_abs).2]
    have hF3_ub : Real.sqrt (αm ^ (y - k) / αp ^ (y + k)) / αm ^ (y - k) ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) := by
      rw [hF3_eq]; apply Real.exp_le_exp.mpr; linarith [(abs_le.mp hF3_exp_abs).1]
    constructor
    · calc Real.exp (-10 * B ^ (-(1 / 3 : ℝ)))
          ≤ Real.exp (-B ^ (-(1 / 3 : ℝ))) * 1 * Real.exp (-B ^ (-(1 / 3 : ℝ))) := by
            rw [mul_one, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ B ^ (-(1 / 3 : ℝ)) := by positivity
            linarith
        _ ≤ A := mul_le_mul (mul_le_mul hF1_lb hF2_lb zero_le_one (by positivity)) hF3_lb
            (Real.exp_pos _).le (by positivity)
    · calc A ≤ Real.exp (B ^ (-(1 / 3 : ℝ))) * Real.exp (B ^ (-(1 / 3 : ℝ))) * Real.exp (B ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul (mul_le_mul hF1_ub hF2_ub (by positivity) (Real.exp_pos _).le) hF3_ub
              (by positivity) (by positivity)
        _ ≤ Real.exp (10 * B ^ (-(1 / 3 : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ B ^ (-(1 / 3 : ℝ)) := by positivity
            linarith
  · -- Bounds on `matchedOutputWeight θ B y` vs `canonGammaInput θ B y`:
    have hnot1 : ¬ ((y : ℝ) < (1 / 100 : ℝ) * B) := not_lt.mpr hy1
    unfold matchedOutputWeight
    rw [if_neg hnot1, if_pos hy2]
    -- Ratio `χ̃(y) / χ_θ(y) = √(w_{y-k}/w_{y+k}) * ((y+k)!/((y-k)! y^{2k})) * (αm^{y-k}/αp^{y+k} * exp(γ y))`!
    unfold gammaOutputWeight canonGammaInput gammaInputWeight
    have hchi_pos : 0 < gammaNormC θ B * Real.exp (-γ * (y : ℝ)) * (y : ℝ) ^ (2 * k) := by
      have := gammaNormC_pos (θ := θ) hB_pos; positivity
    have hratio_eq : gammaNormC θ B * Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) *
          (((y + k).factorial : ℝ) / ((y - k).factorial : ℝ)) * (αm ^ (y - k) / αp ^ (y + k)) =
        (Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) *
          (((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))) *
          (αm ^ (y - k) / αp ^ (y + k) * Real.exp (γ * (y : ℝ)))) *
        (gammaNormC θ B * Real.exp (-γ * (y : ℝ)) * (y : ℝ) ^ (2 * k)) := by
      have hy_ne : (y : ℝ) ^ (2 * k) ≠ 0 := (pow_pos (by exact_mod_cast hy_pos) _).ne'
      have hexp : Real.exp (γ * (y : ℝ)) * Real.exp (-γ * (y : ℝ)) = 1 := by
        rw [← Real.exp_add, show γ * (y : ℝ) + -γ * (y : ℝ) = 0 by ring, Real.exp_zero]
      field_simp; rw [mul_assoc _ (Real.exp (γ * ↑y)) (Real.exp (-(γ * ↑y))),
        show -(γ * (y : ℝ)) = -γ * (y : ℝ) by ring, hexp, mul_one]
    rw [hratio_eq]
    -- Show each of the 3 factors lies in `[exp(-1/5), exp(1/5)]`, so product ∈ `[exp(-3/5), exp(3/5)] ⊆ [1/2, 2]`!
    obtain ⟨hw1, hw2⟩ := centralBinomWeight_window_ratio h2k_le_y hy_pos
    have hyk_ge : (1 / 200 : ℝ) * B ≤ ((y - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    have hw_exp : centralBinomWeight (y + k) / centralBinomWeight (y - k) ≤ Real.exp (1 / 5 : ℝ) := by
      refine hw2.trans (Real.exp_le_exp.mpr ?_)
      have h1 : 2 * (k : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1) ≤ (2 * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 100 : ℝ) * B) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      have hpow : B ^ (1 / 3 : ℝ) / B = B ^ (-(2 / 3 : ℝ)) := by
        rw [show B ^ (1 / 3 : ℝ) / B = B ^ (1 / 3 : ℝ) / B ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hB_pos]; congr 1; norm_num
      rw [show (2 * (1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) / ((1 / 100 : ℝ) * B) =
        (1 / 5 : ℝ) * (B ^ (1 / 3 : ℝ) / B) by ring, hpow] at h1
      linarith
    have hR1 : Real.exp (-(1 / 5 : ℝ)) ≤ Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) ∧
        Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k)) ≤ 1 := by
      constructor
      · have h1 : Real.exp (-(1 / 5 : ℝ)) ≤ centralBinomWeight (y - k) / centralBinomWeight (y + k) := by
          rw [Real.exp_neg, show centralBinomWeight (y - k) / centralBinomWeight (y + k) =
            (centralBinomWeight (y + k) / centralBinomWeight (y - k))⁻¹ by rw [inv_div]]
          exact (inv_le_inv₀ (Real.exp_pos _) (div_pos (centralBinomWeight_pos (y + k)) (centralBinomWeight_pos (y - k)))).mpr hw_exp
        have h2 : Real.exp (-(1 / 5 : ℝ)) ≤ Real.sqrt (Real.exp (-(1 / 5 : ℝ))) := by
          rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le]
          have : Real.exp (-(1 / 5 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          nlinarith [Real.exp_pos (-(1 / 5 : ℝ))]
        exact h2.trans (Real.sqrt_le_sqrt h1)
      · rw [Real.sqrt_le_one, div_le_one (centralBinomWeight_pos _)]
        exact centralBinomWeight_mono (by omega)
    obtain ⟨hfr1, hfr2⟩ := factorial_output_ratio_bounds h2k_le_y hy_pos
    have hk2_y : ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) ≤ 1 / 5 := by
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith
      have h2 : ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) ≤ (2 * ((1 / 1000 : ℝ) * B ^ (1 / 3 : ℝ)) ^ 2) / ((1 / 100 : ℝ) * B) :=
        div_le_div₀ (by positivity) (by nlinarith [pow_le_pow_left₀ (by positivity) hk_le 2]) (by positivity) hy1
      have hpow : (B ^ (1 / 3 : ℝ)) ^ 2 / B = B ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le,
          show B ^ ((1 / 3 : ℝ) * (2 : ℕ)) / B = B ^ ((1 / 3 : ℝ) * (2 : ℕ)) / B ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hB_pos]; congr 1; norm_num
      have hBneg13 : B ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      rw [mul_pow, show 2 * ((1 / 1000 : ℝ) ^ 2 * (B ^ (1 / 3 : ℝ)) ^ 2) / ((1 / 100 : ℝ) * B) =
        (1 / 5000 : ℝ) * ((B ^ (1 / 3 : ℝ)) ^ 2 / B) by ring, hpow] at h2
      linarith
    have hR2 : Real.exp (-(1 / 5 : ℝ)) ≤
        (((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))) ∧
        (((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))) ≤ Real.exp (1 / 5 : ℝ) :=
      ⟨(Real.exp_le_exp.mpr (by
          have : (k : ℝ) ^ 2 / (y : ℝ) ≤ ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith)).trans hfr1,
       hfr2.trans (Real.exp_le_exp.mpr hk2_y)⟩
    -- Factor 3: `αm^{y-k} / αp^{y+k} * exp(γ y) = exp((y-k) log αm - (y+k) log αp + γ y)`!
    -- Note `log(1 - γ/2) - log(1 + γ/2) + γ = -2 ∑_{n ≥ 1} (γ/2)^{2n+1}/(2n+1) ∈ [-γ^3/2, 0]`!
    -- Simpler: for `0 < t < 1/100`, `log(1 - t) ∈ [-t - t^2, -t]` and `log(1 + t) ∈ [t - t^2/2, t]`!
    -- So `log(1 - t) - log(1 + t) + 2t ∈ [-t^2, t^2/2]`, wait: `y * t^2 = y * γ^2 / 4 = O(B^{-1/3}) ≤ 1/10`!
    -- Even easier: we don't even need `t^3`! `y * γ^2 = O(B^{-1/3})` is ALREADY `≪ 1`!
    have hR3_eq : αm ^ (y - k) / αp ^ (y + k) * Real.exp (γ * (y : ℝ)) =
        Real.exp (((y : ℝ) * (Real.log αm - Real.log αp + γ)) - (k : ℝ) * (Real.log αm + Real.log αp)) := by
      have hpos3 : 0 < αm ^ (y - k) / αp ^ (y + k) := div_pos (pow_pos hαm_pos _) (pow_pos hαp_pos _)
      rw [← Real.exp_log hpos3, ← Real.exp_add]
      congr 1
      rw [Real.log_div (pow_pos hαm_pos _).ne' (pow_pos hαp_pos _).ne', Real.log_pow, Real.log_pow,
        Nat.cast_sub (by omega), Nat.cast_add]
      ring
    have hlogm_le : Real.log αm ≤ -(γ / 2) := by
      have := Real.log_le_sub_one_of_pos hαm_pos; dsimp [αm] at this ⊢; linarith
    have hlogm_ge : -(γ / 2) - γ ^ 2 ≤ Real.log αm := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hαm_pos)
      rw [Real.log_inv] at h1
      have h2 : αm⁻¹ - 1 ≤ γ / 2 + γ ^ 2 := by
        have : αm⁻¹ - 1 = (γ / 2) / αm := by
          dsimp [αm]; have h2m : 2 - γ ≠ 0 := by linarith only [hγ_lt]
          field_simp; ring
        rw [this, div_le_iff₀ hαm_pos]; dsimp [αm]
        have hγ3 : γ ^ 3 ≤ (1 / 100 : ℝ) * γ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hγ_lt.le (sq_nonneg γ)
          linarith only [this, show γ * γ ^ 2 = γ ^ 3 by ring]
        have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
        linarith only [hγ3, hsq, show (γ / 2 + γ ^ 2) * (1 - γ / 2) = γ / 2 + (3 / 4) * γ ^ 2 - γ ^ 3 / 2 by ring]
      linarith only [h1, h2]
    have hlogp_le : Real.log αp ≤ γ / 2 := by
      have := Real.log_le_sub_one_of_pos hαp_pos; dsimp [αp] at this ⊢; linarith only [this]
    have hlogp_ge : γ / 2 - γ ^ 2 ≤ Real.log αp := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hαp_pos)
      rw [Real.log_inv] at h1
      have h4 : (γ / 2) / αp ≤ Real.log αp := by
        have : -(αp⁻¹ - 1) = (γ / 2) / αp := by
          dsimp [αp]; have h2p : 2 + γ ≠ 0 := by linarith only [hγ_pos]
          field_simp; ring
        linarith only [h1, this]
      have h5 : γ / 2 - γ ^ 2 ≤ (γ / 2) / αp := by
        rw [le_div_iff₀ hαp_pos]; dsimp [αp]
        have hsq : 0 ≤ γ ^ 2 := sq_nonneg γ
        have hcb : 0 ≤ γ ^ 3 := pow_nonneg hγ_pos.le 3
        linarith only [hsq, hcb, show (γ / 2 - γ ^ 2) * (1 + γ / 2) = γ / 2 - (3 / 4) * γ ^ 2 - γ ^ 3 / 2 by ring]
      linarith only [h4, h5]
    have hR3_abs : |(y : ℝ) * (Real.log αm - Real.log αp + γ) - (k : ℝ) * (Real.log αm + Real.log αp)| ≤ 1 / 5 := by
      have hyγ2 : (y : ℝ) * γ ^ 2 ≤ 1 / 100 := by
        have hγ2 : γ ^ 2 ≤ (1 / 15625 : ℝ) * B ^ (-(4 / 3 : ℝ)) := by
          have h1 := pow_le_pow_left₀ hγ_pos.le hγ_ub 2
          rw [mul_pow, ← Real.rpow_natCast (B ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hB_pos.le] at h1
          norm_num at h1; exact h1
        have hBneg13 : B ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        calc (y : ℝ) * γ ^ 2
            ≤ (4 * B) * ((1 / 15625 : ℝ) * B ^ (-(4 / 3 : ℝ))) := by gcongr
          _ = (4 / 15625 : ℝ) * (B * B ^ (-(4 / 3 : ℝ))) := by ring
          _ = (4 / 15625 : ℝ) * B ^ (-(1 / 3 : ℝ)) := by
              congr 1; rw [show B * B ^ (-(4 / 3 : ℝ)) = B ^ (1 : ℝ) * B ^ (-(4 / 3 : ℝ)) by rw [Real.rpow_one],
                ← Real.rpow_add hB_pos]; congr 1; norm_num
          _ ≤ 1 / 100 := by linarith
      have hkγ2 : (k : ℝ) * γ ^ 2 ≤ 1 / 100 := by
        have hky' : (k : ℝ) ≤ (y : ℝ) := by exact_mod_cast hky.le
        exact (mul_le_mul_of_nonneg_right hky' (sq_nonneg γ)).trans hyγ2
      have h1 : -(γ ^ 2) ≤ Real.log αm - Real.log αp + γ ∧ Real.log αm - Real.log αp + γ ≤ γ ^ 2 := by
        constructor <;> linarith only [hlogm_le, hlogm_ge, hlogp_le, hlogp_ge]
      have h2 : -(2 * γ ^ 2) ≤ Real.log αm + Real.log αp ∧ Real.log αm + Real.log αp ≤ 0 := by
        constructor <;> linarith only [hlogm_le, hlogm_ge, hlogp_le, hlogp_ge]
      have hya := mul_le_mul_of_nonneg_left h1.1 (Nat.cast_nonneg (α := ℝ) y)
      have hyb := mul_le_mul_of_nonneg_left h1.2 (Nat.cast_nonneg (α := ℝ) y)
      have hka := mul_le_mul_of_nonneg_left h2.1 hk_pos.le
      have hkb := mul_le_mul_of_nonneg_left h2.2 hk_pos.le
      rw [abs_le]
      constructor <;> linarith only [hya, hyb, hka, hkb, hyγ2, hkγ2,
        show (y : ℝ) * -(γ ^ 2) = -((y : ℝ) * γ ^ 2) by ring,
        show (k : ℝ) * -(2 * γ ^ 2) = -(2 * ((k : ℝ) * γ ^ 2)) by ring]
    have hR3 : Real.exp (-(1 / 5 : ℝ)) ≤ αm ^ (y - k) / αp ^ (y + k) * Real.exp (γ * (y : ℝ)) ∧
        αm ^ (y - k) / αp ^ (y + k) * Real.exp (γ * (y : ℝ)) ≤ Real.exp (1 / 5 : ℝ) := by
      rw [hR3_eq]
      exact ⟨Real.exp_le_exp.mpr (abs_le.mp hR3_abs).1, Real.exp_le_exp.mpr (abs_le.mp hR3_abs).2⟩
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      -- `exp(3/5) ≤ 2 ↔ exp(3) ≤ 32`: `exp(1) < 2.72`, `2.72^3 = 20.123648 < 32`!
      have he := Real.exp_one_lt_d9
      have he3 : Real.exp 3 < 32 := by
        have h1 : Real.exp 1 < 2.72 := by linarith
        have h2 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
      have h5 : Real.exp (3 / 5 : ℝ) ^ 5 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
      by_contra hlt; push_neg at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
      linarith
    have hexp_ub : Real.exp (2 / 5 : ℝ) ≤ 2 := by
      have he := Real.exp_one_lt_d9
      have he2 : Real.exp 2 < 32 := by
        have h1 : Real.exp 1 < 2.72 := by linarith
        have h2 : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
      have h5 : Real.exp (2 / 5 : ℝ) ^ 5 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have h25 : (2 : ℝ) ^ 5 = 32 := by norm_num
      by_contra hlt; push_neg at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 5 ≠ 0)
      linarith
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ hchi_pos.le
      calc (1 / 2 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := hexp_lb
        _ = Real.exp (-(1 / 5 : ℝ)) * Real.exp (-(1 / 5 : ℝ)) * Real.exp (-(1 / 5 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul (mul_le_mul hR1.1 hR2.1 (Real.exp_pos _).le (by positivity)) hR3.1
            (Real.exp_pos _).le (by positivity)
    · refine mul_le_mul_of_nonneg_right ?_ hchi_pos.le
      calc _ ≤ 1 * Real.exp (1 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) :=
            mul_le_mul (mul_le_mul hR1.2 hR2.2 (by positivity) zero_le_one) hR3.2 (by positivity) (by positivity)
        _ = Real.exp (2 / 5 : ℝ) := by rw [one_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ 2 := hexp_ub

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
