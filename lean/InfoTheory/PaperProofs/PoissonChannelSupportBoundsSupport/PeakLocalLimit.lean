/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.PeakLayerEnv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCommutator
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Theorem 4: Stirling Poisson-to-Gaussian Local Limit & Riemann-Sum Convergence

Provides the quantitative local limit toolkit needed by `HalfLineExistence.lean`:
1. `stirling_poisson_local_limit`: uniform convergence
   `√B * poissonPmf (B - x √B) y → gaussPdf ((B - y) / √B - x)` on compact `(x, t_y)` sets.
2. `poissonPmf_lower_half_exp_decay`: exponential decay `poissonPmf u y ≤ exp(-B / 64)` when
   `0 ≤ u ≤ B / 2` and `y ≥ (3 / 4) B`.
3. `poissonPmf_peak_gauss_dom`: uniform Gaussian upper bound
   `√B * poissonPmf (B - x √B) y ≤ 4 * exp(-(x - t_y)^2 / 8)` for `u ∈ [B / 2, B]`.
4. `poisson_fourth_moment_tail`: uniform `O_x(T^{-2})` tail bound on
   `∑_{|t_y| > T} poissonPmf (B - x √B) y * (1 + t_y^2)`.
5. `poisson_riemann_sum_tendsto`: convergence of the truncated Poisson sum
   `∑_{|t_y| ≤ T} poissonPmf (B - x √B) y * h(t_y) → ∫_{-T}^T gaussPdf (t - x) * h(t) dt`
   for any continuous `h : ℝ → ℝ`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Elementary Log Taylor Bound & Stirling Local Limit -/

/-- For `|δ| ≤ 1 / 2`, `|log (1 + δ) - (δ - δ^2 / 2)| ≤ |δ|^3`. -/
lemma abs_log_one_add_sub_quad_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |Real.log (1 + δ) - (δ - δ ^ 2 / 2)| ≤ |δ| ^ 3 := by
  have h1 : (1 / 2 : ℝ) ≤ 1 + δ := by linarith [(abs_le.mp hδ).1]
  have hpos : 0 < 1 + δ := by linarith
  -- Compare derivatives of `f(t) = log(1 + t) - (t - t^2/2)`:
  -- `f'(t) = 1/(1+t) - 1 + t = t^2 / (1 + t)`, so `0 ≤ f'(t) ≤ 2 t^2` on `[-1/2, 1/2]`.
  -- Hence `|f(δ)| = |f(δ) - f(0)| ≤ (2/3) |δ|^3 ≤ |δ|^3`!
  -- Prove directly by MVT on `g_+(t) = f(t) - t^3` (decreasing on `[0, 1/2]`? Wait: `f'(t) = t^2/(1+t) ≤ 2 t^2`,
  -- and `(t^3)' = 3 t^2 ≥ 2 t^2`, so `t^3 - f(t)` is increasing on `[0, 1/2]` and `f(t) - (-t^3)` is increasing on `[-1/2, 0]`!).
  have hderiv_f : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (fun u => Real.log (1 + u) - (u - u ^ 2 / 2)) (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    have h1' : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using h1'.log ht_pos.ne'
    have hpoly : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      exact (hasDerivAt_id t).sub hsq
    convert hlog.sub hpoly using 1
    field_simp [ht_pos.ne']; ring
  by_cases hnn : 0 ≤ δ
  · have hδ_le : δ ≤ 1 / 2 := (abs_le.mp hδ).2
    rw [abs_of_nonneg hnn]
    have hmono1 : MonotoneOn (fun u => Real.log (1 + u) - (u - u ^ 2 / 2)) (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        exact (hderiv_f u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        exact (hderiv_f u ⟨by linarith [hu'.1], hu'.2.le⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        rw [(hderiv_f u ⟨by linarith [hu'.1], hu'.2.le⟩).deriv]
        exact div_nonneg (sq_nonneg u) (by linarith [hu'.1])
    have hmono2 : MonotoneOn (fun u => u ^ 3 - (Real.log (1 + u) - (u - u ^ 2 / 2))) (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        exact ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨by linarith [hu.1], hu.2⟩)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        exact ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨by linarith [hu'.1], hu'.2.le⟩)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        have hd := ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨by linarith [hu'.1], hu'.2.le⟩)).deriv
        have hfun : (fun x : ℝ => x ^ 3 - (Real.log (1 + x) - (x - x ^ 2 / 2))) =
            (fun x : ℝ => x ^ 3) - (fun x : ℝ => Real.log (1 + x) - (x - x ^ 2 / 2)) := rfl
        rw [hfun, hd]
        have hu_pos : 0 < 1 + u := by linarith [hu'.1]
        have hle : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
          rw [div_le_iff₀ hu_pos]; nlinarith [hu'.1, sq_nonneg u]
        nlinarith [sq_nonneg u]
    have hlow : 0 ≤ Real.log (1 + δ) - (δ - δ ^ 2 / 2) := by
      have := hmono1 ⟨le_rfl, by norm_num⟩ ⟨hnn, hδ_le⟩ hnn
      simpa using this
    have hhi : Real.log (1 + δ) - (δ - δ ^ 2 / 2) ≤ δ ^ 3 := by
      have := hmono2 ⟨le_rfl, by norm_num⟩ ⟨hnn, hδ_le⟩ hnn
      norm_num at this; linarith
    rw [abs_of_nonneg hlow]; exact hhi
  · push_neg at hnn
    have hδ_ge : -(1 / 2 : ℝ) ≤ δ := (abs_le.mp hδ).1
    rw [abs_of_neg hnn]
    have hmono1 : MonotoneOn (fun u => Real.log (1 + u) - (u - u ^ 2 / 2)) (Icc (-(1 / 2 : ℝ)) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        exact (hderiv_f u ⟨hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        exact (hderiv_f u ⟨hu'.1.le, by linarith [hu'.2]⟩).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        rw [(hderiv_f u ⟨hu'.1.le, by linarith [hu'.2]⟩).deriv]
        exact div_nonneg (sq_nonneg u) (by linarith [hu'.1])
    have hmono2 : MonotoneOn (fun u => u ^ 3 - (Real.log (1 + u) - (u - u ^ 2 / 2))) (Icc (-(1 / 2 : ℝ)) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro u hu
        exact ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨hu.1, by linarith [hu.2]⟩)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        exact ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨hu'.1.le, by linarith [hu'.2]⟩)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu' := mem_Ioo.mp hu
        have hd := ((hasDerivAt_pow 3 u).sub (hderiv_f u ⟨hu'.1.le, by linarith [hu'.2]⟩)).deriv
        have hfun : (fun x : ℝ => x ^ 3 - (Real.log (1 + x) - (x - x ^ 2 / 2))) =
            (fun x : ℝ => x ^ 3) - (fun x : ℝ => Real.log (1 + x) - (x - x ^ 2 / 2)) := rfl
        rw [hfun, hd]
        have hu_pos : 0 < 1 + u := by linarith [hu'.1]
        have hle : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
          rw [div_le_iff₀ hu_pos]; nlinarith [hu'.1, sq_nonneg u]
        nlinarith [sq_nonneg u]
    have hhi : Real.log (1 + δ) - (δ - δ ^ 2 / 2) ≤ 0 := by
      have := hmono1 ⟨hδ_ge, hnn.le⟩ ⟨by norm_num, le_rfl⟩ hnn.le
      simpa using this
    have hlow : δ ^ 3 ≤ Real.log (1 + δ) - (δ - δ ^ 2 / 2) := by
      have := hmono2 ⟨hδ_ge, hnn.le⟩ ⟨by norm_num, le_rfl⟩ hnn.le
      norm_num at this; linarith
    rw [abs_of_nonpos hhi]
    have hneg3 : (-δ) ^ 3 = -(δ ^ 3) := by ring
    linarith

set_option maxHeartbeats 1600000 in
/-- **Stirling Poisson-to-Gaussian Local Limit Theorem (Uniform on Compacts):**
    For any `T ≥ 0`, `X ≥ 0`, and `ε > 0`, there exists `B₀ ≥ 16` such that for all `B ≥ B₀`,
    all `x ∈ [-X, X]`, and all `y : ℕ` with `|(B - y) / √B| ≤ T`, we have `0 < B - x * √B` and
    `|√B * poissonPmf (B - x * √B) y - gaussPdf ((B - y) / √B - x)| ≤ ε`. -/
theorem stirling_poisson_local_limit {T X ε : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (hε : 0 < ε) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B → ∀ {x : ℝ}, |x| ≤ X → ∀ y : ℕ,
      |(B - (y : ℝ)) / Real.sqrt B| ≤ T →
      0 < B - x * Real.sqrt B ∧
      |Real.sqrt B * poissonPmf (B - x * Real.sqrt B) y -
        gaussPdf ((B - (y : ℝ)) / Real.sqrt B - x)| ≤ ε := by
  -- Use `Stirling.tendsto_stirlingSeq_sqrt_pi`: `stirlingSeq y = y! / (√(2 y) * (y / e)^y) → √π`.
  -- So `√(2 π y) * (y / e)^y / y! = √π / stirlingSeq y → 1` as `y → ∞`!
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hratio : Tendsto (fun y : ℕ => Real.sqrt Real.pi / Stirling.stirlingSeq y) atTop (nhds 1) := by
    have h1 := tendsto_const_nhds (x := Real.sqrt Real.pi) |>.div hst (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at h1
  set δ₀ : ℝ := min (1 / 4) (ε / 16)
  have hδ0_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  rw [Metric.tendsto_atTop] at hratio
  obtain ⟨Y₀, hY₀⟩ := hratio δ₀ hδ0_pos
  set M : ℝ := T + X + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith
  -- Choose `B₀` large enough so that on `|t_y| ≤ T, |x| ≤ X`:
  -- (1) `y ≥ max (Y₀ + 1) (B / 2)`, `u = B - x √B ≥ B / 2 > 0`,
  -- (2) `|√(B / y) - 1| ≤ δ₀`,
  -- (3) `|δ| = |(t_y - x) √B / y| ≤ 2 M / √B ≤ 1 / 2`,
  -- (4) `|(B / (2 y) - 1/2) * (t_y - x)^2| + y * |δ|^3 ≤ δ₀`!
  set R_req : ℝ := max 4 (max (Real.sqrt (2 * ((Y₀ : ℝ) + 1))) (max (4 * M) (32 * M ^ 3 / δ₀)))
  have hRreq_pos : 0 < R_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set B₀ : ℝ := R_req ^ 2
  have hB0_ge : 16 ≤ B₀ := by
    have h4 : (4 : ℝ) ≤ R_req := le_max_left _ _
    dsimp [B₀]; nlinarith
  refine ⟨B₀, hB0_ge, fun {B} hB {x} hx y hty => ?_⟩
  have hB_pos : 0 < B := by linarith
  have hrtB_ge : R_req ≤ Real.sqrt B := by
    have h := Real.sqrt_le_sqrt hB
    rwa [Real.sqrt_sq hRreq_pos.le] at h
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge_4M : 4 * M ≤ Real.sqrt B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hrtB_ge)
  have hrtB_ge_Y : Real.sqrt (2 * ((Y₀ : ℝ) + 1)) ≤ Real.sqrt B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hrtB_ge)
  have hrtB_ge_err : 32 * M ^ 3 / δ₀ ≤ Real.sqrt B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hrtB_ge)
  set t_y : ℝ := (B - (y : ℝ)) / Real.sqrt B
  set u : ℝ := B - x * Real.sqrt B
  have hu_ge : B / 2 ≤ u := by
    have hx_le : x ≤ M := (le_abs_self x).trans (hx.trans (by dsimp [M]; linarith))
    have h1 : x * Real.sqrt B ≤ B / 2 := by
      have : x * Real.sqrt B ≤ M * Real.sqrt B := mul_le_mul_of_nonneg_right hx_le hrtB_pos.le
      have : 4 * M * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul_of_nonneg_right hrtB_ge_4M hrtB_pos.le
      rw [Real.mul_self_sqrt hB_pos.le] at this
      linarith
    dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  refine ⟨hu_pos, ?_⟩
  have hy_ge_half : B / 2 ≤ (y : ℝ) := by
    have hty_le : t_y ≤ M := (le_abs_self t_y).trans (hty.trans (by dsimp [M]; linarith))
    have h1 : t_y * Real.sqrt B ≤ B / 2 := by
      have : t_y * Real.sqrt B ≤ M * Real.sqrt B := mul_le_mul_of_nonneg_right hty_le hrtB_pos.le
      have : 4 * M * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
        mul_le_mul_of_nonneg_right hrtB_ge_4M hrtB_pos.le
      rw [Real.mul_self_sqrt hB_pos.le] at this
      linarith
    have hBy : B - (y : ℝ) = t_y * Real.sqrt B := by
      dsimp [t_y]; field_simp [hrtB_pos.ne']
    linarith
  have hy_pos : 0 < (y : ℝ) := by linarith
  have hy_ge_Y0 : Y₀ ≤ y := by
    have h1 : 2 * ((Y₀ : ℝ) + 1) ≤ B := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrtB_ge_Y 2
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt hB_pos.le] at this
    have h2 : (Y₀ : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast h2
  have hy_ne : y ≠ 0 := by
    intro h0; subst h0; simp at hy_pos
  -- Exact algebraic rewriting of `√B * poissonPmf u y`:
  -- `poissonPmf u y = exp(-u) * u^y / y!`
  -- `Stirling.stirlingSeq y = (y! : ℝ) / (√(2 * y) * (y / exp 1)^y)`
  have hst_pos : 0 < Stirling.stirlingSeq y := by
    have := Stirling.sqrt_pi_le_stirlingSeq hy_ne
    linarith [Real.sqrt_pos.mpr Real.pi_pos]
  have hfact_eq : (Nat.factorial y : ℝ) =
      Stirling.stirlingSeq y * (Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y) := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y ≠ 0 := by positivity
    field_simp [hne]
  set δ : ℝ := (u - (y : ℝ)) / (y : ℝ)
  have h1add : 1 + δ = u / (y : ℝ) := by dsimp [δ]; field_simp [hy_pos.ne']; ring
  have hδ_eq : δ = (t_y - x) * Real.sqrt B / (y : ℝ) := by
    dsimp [δ, u, t_y]; field_simp [hy_pos.ne', hrtB_pos.ne']; ring
  have htx_abs : |t_y - x| ≤ M := by
    have h1 : |t_y - x| ≤ |t_y| + |x| := abs_sub _ _
    dsimp [M]; linarith [hty, hx]
  have hδ_abs : |δ| ≤ 2 * M / Real.sqrt B := by
    rw [hδ_eq, abs_div, abs_mul, abs_of_pos hrtB_pos, abs_of_pos hy_pos]
    calc |t_y - x| * Real.sqrt B / (y : ℝ)
        ≤ M * Real.sqrt B / (B / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right htx_abs hrtB_pos.le) (by linarith) hy_ge_half
      _ = 2 * M / Real.sqrt B := by
          calc M * Real.sqrt B / (B / 2)
              = M * Real.sqrt B / (Real.sqrt B * Real.sqrt B / 2) := by rw [Real.mul_self_sqrt hB_pos.le]
            _ = 2 * M / Real.sqrt B := by field_simp [hrtB_pos.ne']
  have hδ_half : |δ| ≤ 1 / 2 := by
    have h1 : 2 * M / Real.sqrt B ≤ 1 / 2 := by
      rw [div_le_iff₀ hrtB_pos]; linarith
    exact hδ_abs.trans h1
  -- Rewrite `√B * poissonPmf u y = (√π / stirlingSeq y) * √(B / y) * (1/√(2π)) * exp(y * log(1+δ) - y * δ)`:
  have hpmf_eq : Real.sqrt B * poissonPmf u y =
      (Real.sqrt Real.pi / Stirling.stirlingSeq y) * Real.sqrt (B / (y : ℝ)) *
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((y : ℝ) * Real.log (1 + δ) - (y : ℝ) * δ) := by
    unfold poissonPmf
    rw [hfact_eq]
    have hpow : u ^ y / ((y : ℝ) / Real.exp 1) ^ y = Real.exp ((y : ℝ) * Real.log (1 + δ) + (y : ℝ)) := by
      rw [Real.exp_add, mul_comm (y : ℝ), Real.exp_mul, Real.exp_log (by linarith [(abs_le.mp hδ_half).1]),
        Real.rpow_natCast, h1add, div_pow, div_pow]
      have hexp_y : Real.exp (y : ℝ) = (Real.exp 1) ^ y := by rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_y]
      have hne_y : ((y : ℝ) ^ y) ≠ 0 := pow_ne_zero y hy_pos.ne'
      have hne_e : (Real.exp 1) ^ y ≠ 0 := pow_ne_zero y (Real.exp_pos 1).ne'
      field_simp [hne_y, hne_e]
    have hexp_comb : Real.exp (-u) * Real.exp ((y : ℝ) * Real.log (1 + δ) + (y : ℝ)) =
        Real.exp ((y : ℝ) * Real.log (1 + δ) - (y : ℝ) * δ) := by
      rw [← Real.exp_add]; congr 1
      have h1 : (y : ℝ) * δ = u - (y : ℝ) := by dsimp [δ]; field_simp [hy_pos.ne']
      linarith
    have hrt_comb : Real.sqrt B / Real.sqrt (2 * (y : ℝ)) =
        Real.sqrt Real.pi * Real.sqrt (B / (y : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_div hB_pos.le]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hy_ne' : Real.sqrt (y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      field_simp [hpi_ne, h2_ne, hy_ne']
    calc Real.sqrt B * (Real.exp (-u) * u ^ y / (Stirling.stirlingSeq y * (Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y)))
        = (Real.sqrt B / Real.sqrt (2 * (y : ℝ))) / Stirling.stirlingSeq y *
            (Real.exp (-u) * (u ^ y / ((y : ℝ) / Real.exp 1) ^ y)) := by ring
      _ = (Real.sqrt Real.pi * Real.sqrt (B / (y : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹) / Stirling.stirlingSeq y *
            Real.exp ((y : ℝ) * Real.log (1 + δ) - (y : ℝ) * δ) := by rw [hrt_comb, hpow, hexp_comb]
      _ = (Real.sqrt Real.pi / Stirling.stirlingSeq y) * Real.sqrt (B / (y : ℝ)) *
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((y : ℝ) * Real.log (1 + δ) - (y : ℝ) * δ) := by ring
  -- Bound the 3 factors' deviations from `1`, `1`, and `exp(-(t_y - x)^2 / 2)`:
  set A₁ : ℝ := Real.sqrt Real.pi / Stirling.stirlingSeq y
  set A₂ : ℝ := Real.sqrt (B / (y : ℝ))
  set E₁ : ℝ := (y : ℝ) * Real.log (1 + δ) - (y : ℝ) * δ
  set E₀ : ℝ := -((t_y - x) ^ 2) / 2
  have hA1_err : |A₁ - 1| < δ₀ := by
    have := hY₀ y hy_ge_Y0
    rwa [Real.dist_eq] at this
  have hA2_err : |A₂ - 1| ≤ δ₀ := by
    -- `|B / y - 1| = |B - y| / y = |t_y| √B / y ≤ 2 M / √B ≤ δ₀`, and `|√z - 1| ≤ |z - 1|` for `z > 0`!
    have hBy_err : |B / (y : ℝ) - 1| ≤ δ₀ := by
      have h1 : B / (y : ℝ) - 1 = t_y * Real.sqrt B / (y : ℝ) := by
        dsimp [t_y]; field_simp [hy_pos.ne', hrtB_pos.ne']
      rw [h1, abs_div, abs_mul, abs_of_pos hrtB_pos, abs_of_pos hy_pos]
      have hty_M : |t_y| ≤ M := hty.trans (by dsimp [M]; linarith)
      have hstep : |t_y| * Real.sqrt B / (y : ℝ) ≤ 2 * M / Real.sqrt B := by
        calc |t_y| * Real.sqrt B / (y : ℝ)
            ≤ M * Real.sqrt B / (B / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hty_M hrtB_pos.le) (by linarith) hy_ge_half
          _ = 2 * M / Real.sqrt B := by
              calc M * Real.sqrt B / (B / 2)
                  = M * Real.sqrt B / (Real.sqrt B * Real.sqrt B / 2) := by rw [Real.mul_self_sqrt hB_pos.le]
                _ = 2 * M / Real.sqrt B := by field_simp [hrtB_pos.ne']
      have hM3 : M ≤ M ^ 3 := by
        have hM1 : 1 ≤ M := by dsimp [M]; linarith
        have hM2 : M ≤ M ^ 2 := by nlinarith
        nlinarith [sq_nonneg M]
      have h2 : 2 * M / Real.sqrt B ≤ δ₀ := by
        rw [div_le_iff₀ hrtB_pos]
        rw [div_le_iff₀ hδ0_pos] at hrtB_ge_err
        nlinarith
      exact hstep.trans h2
    have hrt_lip : |A₂ - 1| ≤ |B / (y : ℝ) - 1| := by
      have hpos : 0 < A₂ := Real.sqrt_pos.mpr (div_pos hB_pos hy_pos)
      have hprod : (A₂ - 1) * (A₂ + 1) = B / (y : ℝ) - 1 := by
        dsimp [A₂]; nlinarith [Real.sq_sqrt (div_pos hB_pos hy_pos).le]
      have habs : |A₂ - 1| * (A₂ + 1) = |B / (y : ℝ) - 1| := by
        rw [← abs_of_pos (show 0 < A₂ + 1 by linarith), ← abs_mul, hprod]
      nlinarith [abs_nonneg (A₂ - 1)]
    exact hrt_lip.trans hBy_err
  have hE_err : |E₁ - E₀| ≤ δ₀ := by
    -- `E₁ - E₀ = y * (log(1 + δ) - (δ - δ^2 / 2)) + ((t_y - x)^2 / 2) * (1 - B / y)`!
    have hsplit : E₁ - E₀ = (y : ℝ) * (Real.log (1 + δ) - (δ - δ ^ 2 / 2)) +
        ((t_y - x) ^ 2 / 2) * (1 - B / (y : ℝ)) := by
      dsimp [E₁, E₀]
      have h1 : (y : ℝ) * δ ^ 2 / 2 = ((t_y - x) ^ 2 / 2) * (B / (y : ℝ)) := by
        rw [hδ_eq, div_pow, mul_pow, Real.sq_sqrt hB_pos.le]; field_simp [hy_pos.ne']
      linarith
    have hterm1 : |(y : ℝ) * (Real.log (1 + δ) - (δ - δ ^ 2 / 2))| ≤ 8 * M ^ 3 / Real.sqrt B := by
      rw [abs_mul, abs_of_pos hy_pos]
      have h1 := abs_log_one_add_sub_quad_le hδ_half
      have h2 : (y : ℝ) * |δ| ^ 3 ≤ 4 * M ^ 3 / Real.sqrt B := by
        rw [hδ_eq, abs_div, abs_mul, abs_of_pos hrtB_pos, abs_of_pos hy_pos, div_pow, mul_pow]
        have h3 : (y : ℝ) * (|t_y - x| ^ 3 * Real.sqrt B ^ 3 / (y : ℝ) ^ 3) =
            |t_y - x| ^ 3 * Real.sqrt B ^ 3 / (y : ℝ) ^ 2 := by field_simp [hy_pos.ne']
        rw [h3]
        have hnum : |t_y - x| ^ 3 * Real.sqrt B ^ 3 ≤ M ^ 3 * Real.sqrt B ^ 3 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) htx_abs 3) (by positivity)
        have hden : (B / 2) ^ 2 ≤ (y : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hy_ge_half 2
        calc |t_y - x| ^ 3 * Real.sqrt B ^ 3 / (y : ℝ) ^ 2
            ≤ M ^ 3 * Real.sqrt B ^ 3 / (B / 2) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 4 * M ^ 3 / Real.sqrt B := by
              have hB2 : B ^ 2 = Real.sqrt B ^ 4 := by
                have := Real.sq_sqrt hB_pos.le; nlinarith
              calc M ^ 3 * Real.sqrt B ^ 3 / (B / 2) ^ 2
                  = 4 * M ^ 3 * Real.sqrt B ^ 3 / B ^ 2 := by ring
                _ = 4 * M ^ 3 * Real.sqrt B ^ 3 / Real.sqrt B ^ 4 := by rw [hB2]
                _ = 4 * M ^ 3 / Real.sqrt B := by field_simp [hrtB_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left h1 hy_pos.le
      have h4 : (0 : ℝ) ≤ 4 * M ^ 3 / Real.sqrt B := by positivity
      calc (y : ℝ) * |Real.log (1 + δ) - (δ - δ ^ 2 / 2)|
          ≤ (y : ℝ) * |δ| ^ 3 := h3
        _ ≤ 4 * M ^ 3 / Real.sqrt B := h2
        _ ≤ 8 * M ^ 3 / Real.sqrt B := by
            have h8 : 8 * M ^ 3 / Real.sqrt B = 4 * M ^ 3 / Real.sqrt B + 4 * M ^ 3 / Real.sqrt B := by ring
            linarith only [h4, h8]
    have hterm2 : |((t_y - x) ^ 2 / 2) * (1 - B / (y : ℝ))| ≤ M ^ 3 / Real.sqrt B := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      have h1 : B / (y : ℝ) - 1 = t_y * Real.sqrt B / (y : ℝ) := by
        dsimp [t_y]; field_simp [hy_pos.ne', hrtB_pos.ne']
      rw [h1, abs_div, abs_mul, abs_of_pos hrtB_pos, abs_of_pos hy_pos]
      have hty_M : |t_y| ≤ M := hty.trans (by dsimp [M]; linarith)
      have hBy : |t_y| * Real.sqrt B / (y : ℝ) ≤ 2 * M / Real.sqrt B := by
        calc |t_y| * Real.sqrt B / (y : ℝ)
            ≤ M * Real.sqrt B / (B / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hty_M hrtB_pos.le) (by linarith) hy_ge_half
          _ = 2 * M / Real.sqrt B := by
              calc M * Real.sqrt B / (B / 2)
                  = M * Real.sqrt B / (Real.sqrt B * Real.sqrt B / 2) := by rw [Real.mul_self_sqrt hB_pos.le]
                _ = 2 * M / Real.sqrt B := by field_simp [hrtB_pos.ne']
      have htx2 : (t_y - x) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx_abs 2
      calc (t_y - x) ^ 2 / 2 * (|t_y| * Real.sqrt B / (y : ℝ))
          ≤ (M ^ 2 / 2) * (2 * M / Real.sqrt B) :=
            mul_le_mul (by linarith) hBy (by positivity) (by positivity)
        _ = M ^ 3 / Real.sqrt B := by ring
    have hsum : |E₁ - E₀| ≤ 9 * M ^ 3 / Real.sqrt B := by
      rw [hsplit]
      have htr := abs_add_le ((y : ℝ) * (Real.log (1 + δ) - (δ - δ ^ 2 / 2)))
        (((t_y - x) ^ 2 / 2) * (1 - B / (y : ℝ)))
      have h9 : 8 * M ^ 3 / Real.sqrt B + M ^ 3 / Real.sqrt B = 9 * M ^ 3 / Real.sqrt B := by ring
      linarith only [htr, hterm1, hterm2, h9]
    have hle : 9 * M ^ 3 / Real.sqrt B ≤ δ₀ := by
      rw [div_le_iff₀ hrtB_pos]
      have h32 : 32 * M ^ 3 ≤ Real.sqrt B * δ₀ := (div_le_iff₀ hδ0_pos).mp hrtB_ge_err
      have hM3_nn : 0 ≤ M ^ 3 := by positivity
      linarith only [h32, hM3_nn]
    exact hsum.trans hle
  -- Combine: `|A₁ * A₂ * (1/√(2π)) * exp E₁ - (1/√(2π)) * exp E₀| ≤ ε`!
  rw [hpmf_eq]
  unfold gaussPdf
  have hA1_le : |A₁| ≤ 2 := by
    have := (abs_le.mp hA1_err.le); rw [abs_le]; constructor <;> linarith [min_le_left (1 / 4 : ℝ) (ε / 16)]
  have hA2_le : |A₂| ≤ 2 := by
    have := (abs_le.mp hA2_err); rw [abs_le]; constructor <;> linarith [min_le_left (1 / 4 : ℝ) (ε / 16)]
  have hE0_le : Real.exp E₀ ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [E₀]; nlinarith [sq_nonneg (t_y - x)])
  have hexp_diff : |Real.exp E₁ - Real.exp E₀| ≤ 2 * δ₀ := by
    -- `|exp E₁ - exp E₀| = exp E₀ * |exp(E₁ - E₀) - 1| ≤ 1 * (2 |E₁ - E₀|) ≤ 2 δ₀` since `|E₁ - E₀| ≤ 1/4`!
    have hrew : Real.exp E₁ - Real.exp E₀ = Real.exp E₀ * (Real.exp (E₁ - E₀) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff_le : |Real.exp (E₁ - E₀) - 1| ≤ 2 * δ₀ := by
      have hδ14 : δ₀ ≤ 1 / 4 := min_le_left _ _
      have habs := abs_le.mp hE_err
      rw [abs_le]
      constructor
      · have h1 := Real.add_one_le_exp (E₁ - E₀)
        linarith only [h1, habs.1, hδ0_pos]
      · have h1 := Real.add_one_le_exp (-(E₁ - E₀))
        rw [Real.exp_neg] at h1
        have h2 : 1 - δ₀ ≤ (Real.exp (E₁ - E₀))⁻¹ := by linarith only [h1, habs.2]
        have h1d : 0 < 1 - δ₀ := by linarith only [hδ14]
        have h3 : Real.exp (E₁ - E₀) ≤ (1 - δ₀)⁻¹ := (le_inv_comm₀ h1d (Real.exp_pos _)).mp h2
        have h4 : (1 - δ₀)⁻¹ - 1 ≤ 2 * δ₀ := by
          have heq : (1 - δ₀)⁻¹ - 1 = δ₀ / (1 - δ₀) := by field_simp [h1d.ne']; ring
          rw [heq, div_le_iff₀ h1d]
          nlinarith only [hδ14, hδ0_pos]
        linarith only [h3, h4]
    have hE0_nn : 0 ≤ Real.exp E₀ := (Real.exp_pos _).le
    calc Real.exp E₀ * |Real.exp (E₁ - E₀) - 1|
        ≤ 1 * (2 * δ₀) := mul_le_mul hE0_le hdiff_le (abs_nonneg _) zero_le_one
      _ = 2 * δ₀ := one_mul _
  have hE1_le : Real.exp E₁ ≤ 2 := by
    have h1 := (abs_le.mp hexp_diff).2
    have h2 : δ₀ ≤ 1 / 4 := min_le_left _ _
    linarith only [h1, h2, hE0_le]
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith only [Real.two_le_pi]))
  -- Triangle inequality on `A₁ * A₂ * c * exp E₁ - c * exp E₀`:
  have htri : |A₁ * A₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp E₁ - (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp E₀| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (|A₁ - 1| * |A₂| * Real.exp E₁ + |A₂ - 1| * Real.exp E₁ + |Real.exp E₁ - Real.exp E₀|) := by
    have hrew : A₁ * A₂ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp E₁ - (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp E₀ =
        (Real.sqrt (2 * Real.pi))⁻¹ * ((A₁ - 1) * A₂ * Real.exp E₁ + (A₂ - 1) * Real.exp E₁ + (Real.exp E₁ - Real.exp E₀)) := by
      ring
    rw [hrew, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |(A₁ - 1) * A₂ * Real.exp E₁ + (A₂ - 1) * Real.exp E₁ + (Real.exp E₁ - Real.exp E₀)|
        ≤ |(A₁ - 1) * A₂ * Real.exp E₁ + (A₂ - 1) * Real.exp E₁| + |Real.exp E₁ - Real.exp E₀| := abs_add_le _ _
      _ ≤ |(A₁ - 1) * A₂ * Real.exp E₁| + |(A₂ - 1) * Real.exp E₁| + |Real.exp E₁ - Real.exp E₀| := by
          linarith only [abs_add_le ((A₁ - 1) * A₂ * Real.exp E₁) ((A₂ - 1) * Real.exp E₁)]
      _ = |A₁ - 1| * |A₂| * Real.exp E₁ + |A₂ - 1| * Real.exp E₁ + |Real.exp E₁ - Real.exp E₀| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hinner : |A₁ - 1| * |A₂| * Real.exp E₁ + |A₂ - 1| * Real.exp E₁ + |Real.exp E₁ - Real.exp E₀| ≤ 8 * δ₀ := by
    have h1 : |A₁ - 1| * |A₂| * Real.exp E₁ ≤ δ₀ * 2 * 2 := by
      have ha : |A₁ - 1| * |A₂| ≤ δ₀ * 2 := mul_le_mul hA1_err.le hA2_le (abs_nonneg _) hδ0_pos.le
      exact mul_le_mul ha hE1_le (Real.exp_pos _).le (by positivity)
    have h2 : |A₂ - 1| * Real.exp E₁ ≤ δ₀ * 2 :=
      mul_le_mul hA2_err hE1_le (Real.exp_pos _).le hδ0_pos.le
    linarith only [h1, h2, hexp_diff]
  have hε16 : δ₀ ≤ ε / 16 := min_le_right _ _
  have hfin : (Real.sqrt (2 * Real.pi))⁻¹ * (8 * δ₀) ≤ ε := by
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * (8 * δ₀) ≤ 1 * (8 * δ₀) :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    linarith only [h1, hε16, hε]
  exact htri.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans hfin)

/-! ## 2. Exponential Decay for Lower Half (`u ≤ B / 2`) & Gaussian Dominance in Peak Layer -/

/-- For `0 ≤ u ≤ B / 2` and `y ≥ (3 / 4) B` (`B ≥ 1`), `poissonPmf u y ≤ exp(-B / 64)`. -/
lemma poissonPmf_lower_half_exp_decay {B u : ℝ} {y : ℕ}
    (hB : 1 ≤ B) (hu0 : 0 ≤ u) (hu_le : u ≤ B / 2) (hy_ge : (3 / 4 : ℝ) * B ≤ (y : ℝ)) :
    poissonPmf u y ≤ Real.exp (-B / 64) := by
  -- Use Chernoff with `λ = 1 / 4`: `poissonPmf u y * exp(λ y) ≤ ∑' k, poissonPmf u k * exp(λ k) = exp(u (e^λ - 1))`.
  -- For `λ = 1/4`: `e^{1/4} - 1 ≤ 1/4 + (1/4)^2 = 5/16` (since `e^x ≤ 1/(1-x)` for `x < 1`, `1/(3/4) - 1 = 1/3`,
  -- so `u (e^{1/4} - 1) - (1/4) y ≤ (B/2)(1/3) - (1/4)(3B/4) = B(1/6 - 3/16) = -B/48 ≤ -B/64`!!).
  have hsum : HasSum (fun k : ℕ => poissonPmf u k * Real.exp ((1 / 4 : ℝ) * (k : ℝ)))
      (Real.exp (u * (Real.exp (1 / 4) - 1))) := by
    have h1 := poissonPmf_hasSum_one (u := u * Real.exp (1 / 4)) (by positivity)
    have h2 := h1.mul_left (Real.exp (u * (Real.exp (1 / 4) - 1)))
    rw [mul_one] at h2
    refine h2.congr_fun fun k => ?_
    unfold poissonPmf
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (u * (Real.exp (1 / 4) - 1)) * Real.exp (-(u * Real.exp (1 / 4))) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcomm : Real.exp ((k : ℝ) * (1 / 4)) = Real.exp ((1 / 4 : ℝ) * (k : ℝ)) := by congr 1; ring
    rw [hcomm, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, hexp]; ring
  have hle : poissonPmf u y * Real.exp ((1 / 4 : ℝ) * (y : ℝ)) ≤
      Real.exp (u * (Real.exp (1 / 4) - 1)) :=
    (hsum.summable.le_tsum y (fun k _ => mul_nonneg (poissonPmf_nonneg hu0 k) (Real.exp_pos _).le)).trans_eq hsum.tsum_eq
  have hdiv : poissonPmf u y ≤ Real.exp (u * (Real.exp (1 / 4) - 1) - (1 / 4 : ℝ) * (y : ℝ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; exact hle
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    rw [Real.exp_neg] at h1
    have h2 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by linarith
    have h3 : Real.exp (1 / 4) ≤ (3 / 4 : ℝ)⁻¹ := (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h2
    linarith
  have h2 : u * (Real.exp (1 / 4) - 1) ≤ (B / 2) * (1 / 3) :=
    mul_le_mul hu_le (by linarith) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]) (by linarith)
  linarith

/-- Uniform Gaussian upper bound in the peak layer: for `B ≥ 16`, `B / 2 ≤ u ≤ B`, and
    `(3/4) B ≤ y ≤ 2 B`, `√B * poissonPmf u y ≤ 4 * exp(-((u - y) / √B)^2 / 8)`. -/
lemma poissonPmf_peak_gauss_dom {B u : ℝ} {y : ℕ}
    (hB : 16 ≤ B) (hu_lo : B / 2 ≤ u) (hu_hi : u ≤ B)
    (hy_lo : (3 / 4 : ℝ) * B ≤ (y : ℝ)) (hy_hi : (y : ℝ) ≤ 2 * B) :
    Real.sqrt B * poissonPmf u y ≤ 4 * Real.exp (-(((u - (y : ℝ)) / Real.sqrt B) ^ 2) / 8) := by
  have hB_pos : 0 < B := by linarith
  have hu_pos : 0 < u := by linarith
  have hy_pos : 0 < (y : ℝ) := by linarith
  have hdiag := poissonPmf_diag_le y
  have hr_pos : 0 < u / (y : ℝ) := div_pos hu_pos hy_pos
  have hr_le2 : u / (y : ℝ) ≤ 2 := by rw [div_le_iff₀ hy_pos]; linarith
  have hlog_ineq : Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1) ≤ -((u / (y : ℝ) - 1) ^ 2) / 4 := by
    let g : ℝ → ℝ := fun r => Real.log r - (r - 1) + (r - 1) ^ 2 / 4
    have hdg : ∀ r : ℝ, 0 < r → HasDerivAt g ((r - 1) * (r - 2) / (2 * r)) r := by
      intro r hr
      have h1 := Real.hasDerivAt_log hr.ne'
      have h2 : HasDerivAt (fun s : ℝ => s - 1) 1 r := by simpa using (hasDerivAt_id r).sub_const 1
      have h3 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / 4) ((r - 1) / 2) r := by
        have ha := (((hasDerivAt_id r).sub_const 1).pow 2).div_const 4
        refine ha.congr_deriv ?_; norm_num; ring
      convert (h1.sub h2).add h3 using 1
      field_simp [hr.ne']; ring
    have hg1 : g 1 = 0 := by dsimp [g]; simp
    by_cases h1 : u / (y : ℝ) ≤ 1
    · have hmono : MonotoneOn g (Icc (u / (y : ℝ)) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro r hr; exact (hdg r (lt_of_lt_of_le hr_pos hr.1)).continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Icc] at hr; have hr' := mem_Ioo.mp hr
          exact (hdg r (lt_trans hr_pos hr'.1)).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hr' := mem_Ioo.mp hr
          rw [(hdg r (lt_trans hr_pos hr'.1)).deriv]
          exact div_nonneg (by nlinarith [hr'.2]) (by linarith [hr_pos, hr'.1])
      have := hmono ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
      dsimp [g] at this hg1; linarith
    · push_neg at h1
      have hanti : AntitoneOn g (Icc 1 (u / (y : ℝ))) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
        · intro r hr; exact (hdg r (lt_of_lt_of_le zero_lt_one hr.1)).continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Icc] at hr; have hr' := mem_Ioo.mp hr
          exact (hdg r (lt_trans zero_lt_one hr'.1)).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          have hr' := mem_Ioo.mp hr
          rw [(hdg r (lt_trans zero_lt_one hr'.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hr'.1, hr'.2, hr_le2]) (by linarith [hr'.1])
      have := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
      dsimp [g] at this hg1; linarith
  have hpmf_ratio : poissonPmf u y = poissonPmf (y : ℝ) y *
      Real.exp ((y : ℝ) * (Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1))) := by
    unfold poissonPmf
    have hpow : u ^ y = (y : ℝ) ^ y * Real.exp ((y : ℝ) * Real.log (u / (y : ℝ))) := by
      rw [mul_comm (y : ℝ), Real.exp_mul, Real.exp_log hr_pos, Real.rpow_natCast, div_pow]
      have hne : ((y : ℝ) ^ y) ≠ 0 := pow_ne_zero y hy_pos.ne'
      field_simp [hne]
    rw [hpow]
    have hexp : Real.exp (-u) * Real.exp ((y : ℝ) * Real.log (u / (y : ℝ))) =
        Real.exp (-(y : ℝ)) * Real.exp ((y : ℝ) * (Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      field_simp [hy_pos.ne']; ring
    calc Real.exp (-u) * ((y : ℝ) ^ y * Real.exp ((y : ℝ) * Real.log (u / (y : ℝ)))) / ↑y.factorial
        = (y : ℝ) ^ y / ↑y.factorial * (Real.exp (-u) * Real.exp ((y : ℝ) * Real.log (u / (y : ℝ)))) := by ring
      _ = (y : ℝ) ^ y / ↑y.factorial * (Real.exp (-(y : ℝ)) * Real.exp ((y : ℝ) * (Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1)))) := by
          rw [hexp]
      _ = Real.exp (-(y : ℝ)) * (y : ℝ) ^ y / ↑y.factorial * Real.exp ((y : ℝ) * (Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1))) := by
          ring
  have hdiag_B : Real.sqrt B * poissonPmf (y : ℝ) y ≤ 4 := by
    have hrt_y : Real.sqrt B / 2 ≤ Real.sqrt (y : ℝ) := by
      have h1 : B / 4 ≤ (y : ℝ) := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div hB_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have h1 : poissonPmf (y : ℝ) y ≤ 2 / Real.sqrt (y : ℝ) :=
      hdiag.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hy_pos) (by linarith))
    have h2 : Real.sqrt B * poissonPmf (y : ℝ) y ≤ Real.sqrt B * (2 / Real.sqrt (y : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg B)
    have h3 : Real.sqrt B * (2 / Real.sqrt (y : ℝ)) ≤ 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.mpr hy_pos)]; linarith
    exact h2.trans h3
  have hexp_le : (y : ℝ) * (Real.log (u / (y : ℝ)) - (u / (y : ℝ) - 1)) ≤
      -(((u - (y : ℝ)) / Real.sqrt B) ^ 2) / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ineq hy_pos.le
    have h2 : (y : ℝ) * (-((u / (y : ℝ) - 1) ^ 2) / 4) = -((u - (y : ℝ)) ^ 2 / (4 * (y : ℝ))) := by
      field_simp [hy_pos.ne']
    have h3 : ((u - (y : ℝ)) / Real.sqrt B) ^ 2 / 8 = (u - (y : ℝ)) ^ 2 / (8 * B) := by
      rw [div_pow, Real.sq_sqrt hB_pos.le]; ring
    rw [h2] at h1
    have h4 : (u - (y : ℝ)) ^ 2 / (8 * B) ≤ (u - (y : ℝ)) ^ 2 / (4 * (y : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith
  rw [hpmf_ratio, ← mul_assoc]
  exact mul_le_mul hdiag_B (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by norm_num)

/-! ## 3. Fourth-Moment Tail Bound for Poisson -/

set_option maxHeartbeats 600000 in
/-- Exact falling factorial moments of `Poisson(u)` up to order 4: `E[(Y - u)^4] = 3 u^2 + u`. -/
lemma poisson_fourth_central_moment {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun y : ℕ => poissonPmf u y * ((y : ℝ) - u) ^ 4) ∧
    ∑' y : ℕ, poissonPmf u y * ((y : ℝ) - u) ^ 4 = 3 * u ^ 2 + u := by
  have hm0 : HasSum (fun y : ℕ => poissonPmf u y) 1 := poissonPmf_hasSum_one hu
  have hm1 : HasSum (fun y : ℕ => poissonPmf u y * (y : ℝ)) u := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    have hbase : HasSum (fun k : ℕ => poissonPmf u k * u) u := by simpa using hm0.mul_right u
    refine hbase.congr_fun fun k => ?_
    unfold poissonPmf
    rw [Nat.factorial_succ, pow_succ]; push_cast
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  have hm2 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1))) (u ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    have hz : ∑ y ∈ Finset.range 2, poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
    rw [hz, sub_zero]
    have hbase : HasSum (fun k : ℕ => poissonPmf u k * u ^ 2) (u ^ 2) := by simpa using hm0.mul_right (u ^ 2)
    refine hbase.congr_fun fun k => ?_
    unfold poissonPmf
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp [hk1, hk2]; ring
  have hm3 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1) * ((y : ℝ) - 2))) (u ^ 3) := by
    rw [← hasSum_nat_add_iff' 3]
    have hz : ∑ y ∈ Finset.range 3, poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1) * ((y : ℝ) - 2)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hz, sub_zero]
    have hbase : HasSum (fun k : ℕ => poissonPmf u k * u ^ 3) (u ^ 3) := by simpa using hm0.mul_right (u ^ 3)
    refine hbase.congr_fun fun k => ?_
    unfold poissonPmf
    have hfac : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
        show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac, pow_add]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hk1, hk2, hk3]; ring
  have hm4 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1) * ((y : ℝ) - 2) * ((y : ℝ) - 3))) (u ^ 4) := by
    rw [← hasSum_nat_add_iff' 4]
    have hz : ∑ y ∈ Finset.range 4, poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1) * ((y : ℝ) - 2) * ((y : ℝ) - 3)) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hz, sub_zero]
    have hbase : HasSum (fun k : ℕ => poissonPmf u k * u ^ 4) (u ^ 4) := by simpa using hm0.mul_right (u ^ 4)
    refine hbase.congr_fun fun k => ?_
    unfold poissonPmf
    have hfac : ((k + 4).factorial : ℝ) = ((k : ℝ) + 4) * ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ,
        show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
        show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hfac, pow_add]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
    have hk4 : ((k : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hk1, hk2, hk3, hk4]; ring
  have hcomb : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) - u) ^ 4) (3 * u ^ 2 + u) := by
    have h1 := hm4.add ((hm3.mul_left (6 - 4 * u)).add
      ((hm2.mul_left (7 - 12 * u + 6 * u ^ 2)).add
        ((hm1.mul_left (1 - 4 * u + 6 * u ^ 2 - 4 * u ^ 3)).add (hm0.mul_left (u ^ 4)))))
    have hval : u ^ 4 + ((6 - 4 * u) * u ^ 3 + ((7 - 12 * u + 6 * u ^ 2) * u ^ 2 +
        ((1 - 4 * u + 6 * u ^ 2 - 4 * u ^ 3) * u + u ^ 4 * 1))) = 3 * u ^ 2 + u := by ring
    rw [hval] at h1
    refine h1.congr_fun fun y => ?_; ring
  exact ⟨hcomb.summable, hcomb.tsum_eq⟩

/-- Uniform `O_x(T^{-2})` tail bound on `∑_{|t_y| > T} p_{B - x √B}(y) * (1 + t_y^2)` for `T ≥ 1`. -/
lemma poisson_fourth_moment_tail {x T B : ℝ} (hT : 1 ≤ T)
    (hB : max 16 (4 * x ^ 2 + 4) ≤ B) :
    let u := B - x * Real.sqrt B
    Summable (fun y : ℕ => poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) ∧
    ∑' y : ℕ, (if T < |(B - (y : ℝ)) / Real.sqrt B| then
      poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) ≤
      (2 * (8 * (x ^ 4 + 1) + 256)) / T ^ 2 := by
  intro u
  have hB16 : 16 ≤ B := (le_max_left _ _).trans hB
  have hBx : 4 * x ^ 2 + 4 ≤ B := (le_max_right _ _).trans hB
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hu_lo : B / 2 ≤ u := by
    have h1 : |x| * Real.sqrt B ≤ B / 2 := by
      have hsq : (|x| * Real.sqrt B) ^ 2 ≤ (B / 2) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hB_pos.le]; nlinarith
      nlinarith [abs_nonneg x, hrtB_pos]
    dsimp [u]; linarith [le_abs_self x, mul_le_mul_of_nonneg_right (le_abs_self x) hrtB_pos.le]
  have hu_hi : u ≤ 2 * B := by
    have h1 : -x * Real.sqrt B ≤ B := by
      have hsq : (|x| * Real.sqrt B) ^ 2 ≤ B ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hB_pos.le]; nlinarith
      have habs : |x| * Real.sqrt B ≤ B := by nlinarith [abs_nonneg x, hrtB_pos]
      nlinarith [neg_le_abs x, hrtB_pos]
    dsimp [u]; linarith
  have hu_nn : 0 ≤ u := by linarith
  obtain ⟨hsum4, hval4⟩ := poisson_fourth_central_moment hu_nn
  -- `(t_y)^4 = ((B - y)/√B)^4 = (x + (u - y)/√B)^4 ≤ 8 x^4 + 8 ((y - u)/√B)^4`!
  have hsum_t4 : Summable (fun y : ℕ => poissonPmf u y * ((B - (y : ℝ)) / Real.sqrt B) ^ 4) := by
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (poissonPmf_nonneg hu_nn y) (by positivity))
      (fun y => ?_) (((poissonPmf_hasSum_one hu_nn).summable.mul_right (8 * x ^ 4)).add
        ((hsum4.mul_right (8 / B ^ 2))))
    have hrew : (B - (y : ℝ)) / Real.sqrt B = x - ((y : ℝ) - u) / Real.sqrt B := by
      dsimp [u]; field_simp [hrtB_pos.ne']; ring
    have h4 : (x - ((y : ℝ) - u) / Real.sqrt B) ^ 4 ≤ 8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := by
      have h2 : (x - ((y : ℝ) - u) / Real.sqrt B) ^ 2 ≤ 2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2 := by
        nlinarith [sq_nonneg (x + ((y : ℝ) - u) / Real.sqrt B)]
      have hsq : (2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 ≤
          8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := by
        nlinarith [sq_nonneg (x ^ 2 - (((y : ℝ) - u) / Real.sqrt B) ^ 2)]
      calc (x - ((y : ℝ) - u) / Real.sqrt B) ^ 4
          = ((x - ((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 := by ring
        _ ≤ (2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ ≤ 8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := hsq
    rw [hrew]
    have hdiv4 : (((y : ℝ) - u) / Real.sqrt B) ^ 4 = ((y : ℝ) - u) ^ 4 / B ^ 2 := by
      rw [div_pow, show Real.sqrt B ^ 4 = (Real.sqrt B ^ 2) ^ 2 by ring, Real.sq_sqrt hB_pos.le]
    rw [hdiv4] at h4
    have hmul := mul_le_mul_of_nonneg_left h4 (poissonPmf_nonneg hu_nn y)
    exact hmul.trans_eq (by ring)
  have hsum_t2 : Summable (fun y : ℕ => poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun y => mul_nonneg (poissonPmf_nonneg hu_nn y) (by positivity))
      (fun y => ?_) (((poissonPmf_hasSum_one hu_nn).summable.mul_right 2).add hsum_t4)
    have h1 : 1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2 ≤ 2 + ((B - (y : ℝ)) / Real.sqrt B) ^ 4 := by
      nlinarith [sq_nonneg (((B - (y : ℝ)) / Real.sqrt B) ^ 2 - 1)]
    have := mul_le_mul_of_nonneg_left h1 (poissonPmf_nonneg hu_nn y)
    linarith
  refine ⟨hsum_t2, ?_⟩
  have hEt4_le : ∑' y : ℕ, poissonPmf u y * ((B - (y : ℝ)) / Real.sqrt B) ^ 4 ≤ 8 * (x ^ 4 + 1) + 256 := by
    have h1 := hsum_t4.tsum_le_tsum (fun y => ?_)
      (((poissonPmf_hasSum_one hu_nn).summable.mul_right (8 * x ^ 4)).add (hsum4.mul_right (8 / B ^ 2)))
    · rw [Summable.tsum_add ((poissonPmf_hasSum_one hu_nn).summable.mul_right _) (hsum4.mul_right _),
        tsum_mul_right, tsum_mul_right, (poissonPmf_hasSum_one hu_nn).tsum_eq, hval4, one_mul] at h1
      have h2 : (3 * u ^ 2 + u) * (8 / B ^ 2) ≤ 256 := by
        have h3 : 3 * u ^ 2 + u ≤ 32 * B ^ 2 := by nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 8 / B ^ 2 by positivity)
        have h5 : 32 * B ^ 2 * (8 / B ^ 2) = 256 := by field_simp [hB_pos.ne']; ring
        linarith
      linarith
    · have hrew : (B - (y : ℝ)) / Real.sqrt B = x - ((y : ℝ) - u) / Real.sqrt B := by
        dsimp [u]; field_simp [hrtB_pos.ne']; ring
      have h4 : (x - ((y : ℝ) - u) / Real.sqrt B) ^ 4 ≤ 8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := by
        have h2 : (x - ((y : ℝ) - u) / Real.sqrt B) ^ 2 ≤ 2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2 := by
          nlinarith [sq_nonneg (x + ((y : ℝ) - u) / Real.sqrt B)]
        have hsq : (2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 ≤
            8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := by
          nlinarith [sq_nonneg (x ^ 2 - (((y : ℝ) - u) / Real.sqrt B) ^ 2)]
        calc (x - ((y : ℝ) - u) / Real.sqrt B) ^ 4
            = ((x - ((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 := by ring
          _ ≤ (2 * x ^ 2 + 2 * (((y : ℝ) - u) / Real.sqrt B) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
          _ ≤ 8 * x ^ 4 + 8 * (((y : ℝ) - u) / Real.sqrt B) ^ 4 := hsq
      rw [hrew]
      have hdiv4 : (((y : ℝ) - u) / Real.sqrt B) ^ 4 = ((y : ℝ) - u) ^ 4 / B ^ 2 := by
        rw [div_pow, show Real.sqrt B ^ 4 = (Real.sqrt B ^ 2) ^ 2 by ring, Real.sq_sqrt hB_pos.le]
      rw [hdiv4] at h4
      have hmul := mul_le_mul_of_nonneg_left h4 (poissonPmf_nonneg hu_nn y)
      exact hmul.trans_eq (by ring)
  have hsum_if : Summable (fun y : ℕ => if T < |(B - (y : ℝ)) / Real.sqrt B| then
      poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs; exact mul_nonneg (poissonPmf_nonneg hu_nn y) (by positivity); rfl)
      (fun y => by split_ifs; exact le_rfl; exact mul_nonneg (poissonPmf_nonneg hu_nn y) (by positivity)) hsum_t2
  have hmarkov : ∑' y : ℕ, (if T < |(B - (y : ℝ)) / Real.sqrt B| then
      poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) ≤
      (2 / T ^ 2) * ∑' y : ℕ, poissonPmf u y * ((B - (y : ℝ)) / Real.sqrt B) ^ 4 := by
    rw [← tsum_mul_left]
    refine hsum_if.tsum_le_tsum (fun y => ?_) (hsum_t4.mul_left _)
    split_ifs with hgt
    · have hsq : T ^ 2 ≤ ((B - (y : ℝ)) / Real.sqrt B) ^ 2 := by
        rw [← sq_abs ((B - (y : ℝ)) / Real.sqrt B)]; exact pow_le_pow_left₀ (by linarith) hgt.le 2
      have h1 : 1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2 ≤
          (2 / T ^ 2) * ((B - (y : ℝ)) / Real.sqrt B) ^ 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hT1 : (1 : ℝ) ≤ T ^ 2 := by nlinarith
        nlinarith [sq_nonneg ((B - (y : ℝ)) / Real.sqrt B)]
      have h2 := mul_le_mul_of_nonneg_left h1 (poissonPmf_nonneg hu_nn y)
      linarith
    · exact mul_nonneg (by positivity) (mul_nonneg (poissonPmf_nonneg hu_nn y) (by positivity))
  have hsum_if_le : ∑' y : ℕ, (if T < |(B - (y : ℝ)) / Real.sqrt B| then
        poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) ≤
      (2 / T ^ 2) * (8 * (x ^ 4 + 1) + 256) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hEt4_le (by positivity))
  exact hsum_if_le.trans_eq (by ring)

/-! ## 4. Truncated Poisson Riemann-Sum Convergence to Gaussian Integral -/

/-- **Truncated Poisson Riemann-Sum Convergence:**
    For any `T > 0`, `x : ℝ`, continuous `h : ℝ → ℝ`, and `ε > 0`, there exists `B₀ ≥ 16`
    such that for all `B ≥ B₀`:
    `|∑' y, (if |(B - y)/√B| ≤ T then poissonPmf (B - x √B) y * h ((B - y)/√B) else 0) - ∫ t in Icc (-T) T, gaussPdf (t - x) * h t| ≤ ε`. -/
theorem poisson_riemann_sum_tendsto {T : ℝ} (hT : 0 < T) (x : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧ ∀ {B : ℝ}, B₀ ≤ B →
      |(∑' y : ℕ, (if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
        poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) else 0)) -
       ∫ t in Icc (-T) T, gaussPdf (t - x) * h t| ≤ ε := by
  let g : ℝ → ℝ := fun t => gaussPdf (t - x) * h t
  have hg_cont : Continuous g := (continuous_gaussPdf.comp (continuous_id.sub continuous_const)).mul hh
  -- Uniform bound `|h t| ≤ M_h` and `|g t| ≤ M_g` on `[-T - 1, T + 1]`:
  obtain ⟨M_h, hMh⟩ := isCompact_Icc (a := -(T + 1)) (b := T + 1) |>.exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨M_g, hMg⟩ := isCompact_Icc (a := -(T + 1)) (b := T + 1) |>.exists_bound_of_continuousOn hg_cont.continuousOn
  set Mh : ℝ := max M_h 1
  set Mg : ℝ := max M_g 1
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Uniform continuity of `g` on `[-T - 1, T + 1]`:
  have huc := isCompact_Icc (a := -(T + 1)) (b := T + 1) |>.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set η : ℝ := ε / (6 * (2 * T + 2))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  -- Stirling local limit with tolerance `η / Mh`:
  obtain ⟨B₁, hB1_ge, hst⟩ := stirling_poisson_local_limit (T := T) (X := |x|) (ε := η / Mh)
    hT.le (abs_nonneg x) (by positivity)
  set B₀ : ℝ := max B₁ (max 16 (max ((2 * T) ^ 2) (max ((2 / δ) ^ 2) ((12 * Mg / ε) ^ 2))))
  refine ⟨B₀, (le_max_left _ _).trans (le_max_right _ _), fun {B} hB => ?_⟩
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB16 : 16 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have h2T_le : 2 * T ≤ Real.sqrt B := by
    have h1 : (2 * T) ^ 2 ≤ B :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hB)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hstep_lt_δ : 1 / Real.sqrt B < δ := by
    have h1 : (2 / δ) ^ 2 ≤ B :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_iff₀ hrtB_pos]
    have h3 : 2 ≤ δ * Real.sqrt B := (div_le_iff₀ hδ_pos).mp h2 |>.trans_eq (by ring)
    linarith
  have hstep_le_one : 1 / Real.sqrt B ≤ 1 := by
    rw [div_le_one hrtB_pos]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hMg_bd : 4 * Mg / Real.sqrt B ≤ ε / 3 := by
    have h1 : (12 * Mg / ε) ^ 2 ≤ B :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_iff₀ hrtB_pos]
    have h3 := (div_le_iff₀ hε).mp h2
    linarith
  -- Finite index set `S_B` of all `y : ℕ` with `|(B - y) / √B| ≤ T`:
  set N_hi : ℕ := Nat.ceil (B + T * Real.sqrt B) + 2
  set S_B : Finset ℕ := (Finset.range N_hi).filter (fun y => |(B - (y : ℝ)) / Real.sqrt B| ≤ T)
  have hmem_SB : ∀ y : ℕ, |(B - (y : ℝ)) / Real.sqrt B| ≤ T ↔ y ∈ S_B := by
    intro y; simp only [S_B, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun hy => ⟨?_, hy⟩, fun h => h.2⟩
    have h1 : (y : ℝ) ≤ B + T * Real.sqrt B := by
      have := (abs_le.mp hy).1
      rw [le_div_iff₀ hrtB_pos] at this; linarith
    have h2 : (y : ℝ) < (N_hi : ℝ) := by
      dsimp [N_hi]; push_cast; linarith [Nat.le_ceil (B + T * Real.sqrt B)]
    exact_mod_cast h2
  have htsum_eq : (∑' y : ℕ, (if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
      poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) else 0)) =
      ∑ y ∈ S_B, poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) := by
    rw [tsum_eq_sum (s := S_B) fun y hy => by rw [if_neg (mt (hmem_SB y).mp hy)]]
    refine Finset.sum_congr rfl fun y hy => by rw [if_pos ((hmem_SB y).mpr hy)]
  rw [htsum_eq]
  -- Step 1: Replace `poissonPmf (B - x √B) y * h(t_y)` by `(1 / √B) * g(t_y)` via Stirling!
  have hS_card : (S_B.card : ℝ) ≤ (2 * T + 2) * Real.sqrt B := by
    set y_lo : ℕ := Nat.floor (B - T * Real.sqrt B)
    set y_hi : ℕ := Nat.ceil (B + T * Real.sqrt B)
    have hsub : S_B ⊆ Finset.Icc y_lo y_hi := by
      intro y hy
      have hty := (hmem_SB y).mpr hy
      rw [Finset.mem_Icc]
      have habs := abs_le.mp hty
      have hlo : B - T * Real.sqrt B ≤ (y : ℝ) := by
        have := (div_le_iff₀ hrtB_pos).mp habs.2; linarith
      have hhi : (y : ℝ) ≤ B + T * Real.sqrt B := by
        have := (le_div_iff₀ hrtB_pos).mp habs.1; linarith
      constructor
      · exact Nat.floor_le_of_le (by linarith)
      · exact_mod_cast (hhi.trans (Nat.le_ceil _))
    have hcard_le : S_B.card ≤ y_hi + 1 - y_lo := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    by_cases hle : y_lo ≤ y_hi + 1
    · have hcast : (S_B.card : ℝ) ≤ (y_hi : ℝ) + 1 - (y_lo : ℝ) := by
        have h1 : (S_B.card : ℝ) ≤ ((y_hi + 1 - y_lo : ℕ) : ℝ) := by exact_mod_cast hcard_le
        rw [Nat.cast_sub hle] at h1; push_cast at h1; exact h1
      have h1 : (y_hi : ℝ) < B + T * Real.sqrt B + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : B - T * Real.sqrt B - 1 < (y_lo : ℝ) := by
        by_cases hnn : 0 ≤ B - T * Real.sqrt B
        · linarith [Nat.lt_floor_add_one (B - T * Real.sqrt B)]
        · have : (0 : ℝ) ≤ (y_lo : ℝ) := Nat.cast_nonneg _
          linarith
      have h3 : (S_B.card : ℝ) ≤ 2 * T * Real.sqrt B + 3 := by linarith
      have h4 : (3 : ℝ) ≤ 2 * Real.sqrt B := by
        have : (4 : ℝ) ≤ Real.sqrt B := by
          have := Real.sqrt_le_sqrt hB16
          rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
        linarith
      linarith
    · have h0 : S_B.card = 0 := by omega
      rw [h0, Nat.cast_zero]; positivity
  have hstep1 : |∑ y ∈ S_B, poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
      ∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B)| ≤ ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ y ∈ S_B, (poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
            (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B))|
        ≤ ∑ y ∈ S_B, |poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
            (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ S_B, (η / Real.sqrt B) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hty := (hmem_SB y).mpr hy
          have hst_y := (hst hB1 le_rfl y hty).2
          have hh_bd : |h ((B - (y : ℝ)) / Real.sqrt B)| ≤ Mh := by
            have hmem : (B - (y : ℝ)) / Real.sqrt B ∈ Icc (-(T + 1)) (T + 1) := by
              have := abs_le.mp hty; constructor <;> linarith
            have h1 := hMh _ hmem
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (le_max_left _ _)
          have hrew : poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
              (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) =
              (1 / Real.sqrt B) * ((Real.sqrt B * poissonPmf (B - x * Real.sqrt B) y -
                gaussPdf ((B - (y : ℝ)) / Real.sqrt B - x)) * h ((B - (y : ℝ)) / Real.sqrt B)) := by
            dsimp [g]; field_simp [hrtB_pos.ne']
          rw [hrew, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt B)]
          calc (1 / Real.sqrt B) * (|Real.sqrt B * poissonPmf (B - x * Real.sqrt B) y -
                  gaussPdf ((B - (y : ℝ)) / Real.sqrt B - x)| * |h ((B - (y : ℝ)) / Real.sqrt B)|)
              ≤ (1 / Real.sqrt B) * ((η / Mh) * Mh) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hst_y hh_bd (abs_nonneg _) (by positivity)) (by positivity)
            _ = η / Real.sqrt B := by field_simp [hMh_pos.ne', hrtB_pos.ne']
      _ = (S_B.card : ℝ) * (η / Real.sqrt B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * T + 2) * Real.sqrt B) * (η / Real.sqrt B) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = ε / 6 := by dsimp [η]; field_simp [hrtB_pos.ne']
      _ ≤ ε / 3 := by linarith
  -- Step 2: Compare the Riemann sum `∑_{y ∈ S_B} (1/√B) g(t_y)` with `∫_{-T}^T g(t) dt`!
  -- Each `y ∈ S_B` owns the half-open cell `J y := Ico (t_y - 1/(2√B)) (t_y + 1/(2√B))` of length `1/√B`.
  -- These cells are pairwise disjoint, their union `U := ⋃ y ∈ S_B, J y` satisfies:
  -- `Icc (-T + 1/√B) (T - 1/√B) ⊆ U ⊆ Icc (-T - 1/√B) (T + 1/√B)`!
  let J : ℕ → Set ℝ := fun y =>
    Ioc ((B - (y : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B))
        ((B - (y : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B))
  have hJ_disj : Set.PairwiseDisjoint (S_B : Set ℕ) J := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    dsimp [J] at ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hy : (y₁ : ℝ) + 1 ≤ (y₂ : ℝ) := by exact_mod_cast hlt
      have h1 : (B - (y₂ : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B) ≤
          (B - (y₁ : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B) := by
        rw [← sub_nonneg]
        have heq : (B - (y₁ : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B) -
            ((B - (y₂ : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B)) =
            ((y₂ : ℝ) - (y₁ : ℝ) - 1) / Real.sqrt B := by field_simp [hrtB_pos.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hrtB_pos.le
      linarith [ht₁.1, ht₂.2]
    · have hy : (y₂ : ℝ) + 1 ≤ (y₁ : ℝ) := by exact_mod_cast hgt
      have h1 : (B - (y₁ : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B) ≤
          (B - (y₂ : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B) := by
        rw [← sub_nonneg]
        have heq : (B - (y₂ : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B) -
            ((B - (y₁ : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B)) =
            ((y₁ : ℝ) - (y₂ : ℝ) - 1) / Real.sqrt B := by field_simp [hrtB_pos.ne']; ring
        rw [heq]; exact div_nonneg (by linarith) hrtB_pos.le
      linarith [ht₂.1, ht₁.2]
  have hJ_sub : ∀ y ∈ S_B, J y ⊆ Icc (-(T + 1)) (T + 1) := by
    intro y hy t ht
    have hty := abs_le.mp ((hmem_SB y).mpr hy)
    have hhalf : 1 / (2 * Real.sqrt B) ≤ 1 := by
      have := hstep_le_one; rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
    dsimp [J] at ht
    constructor <;> linarith [ht.1, ht.2, hty.1, hty.2]
  have hcell_err : ∀ y ∈ S_B, |(1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) -
      ∫ t in J y, g t| ≤ η / Real.sqrt B := by
    intro y hy
    have hlen : volume.real (J y) = 1 / Real.sqrt B := by
      dsimp [J]
      rw [Real.volume_real_Ioc_of_le (by
        have : 0 < 1 / (2 * Real.sqrt B) := by positivity
        linarith)]
      field_simp [hrtB_pos.ne']; ring
    have hconst : (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) =
        ∫ _t in J y, g ((B - (y : ℝ)) / Real.sqrt B) := by
      rw [setIntegral_const, smul_eq_mul, hlen]
    rw [hconst, ← integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hg_cont.continuousOn.integrableOn_Icc.mono_set (hJ_sub y hy))]
    have h1 : |∫ t in J y, (g ((B - (y : ℝ)) / Real.sqrt B) - g t)| ≤
        ∫ t in J y, |g ((B - (y : ℝ)) / Real.sqrt B) - g t| := abs_integral_le_integral_abs
    have h2 : ∫ t in J y, |g ((B - (y : ℝ)) / Real.sqrt B) - g t| ≤ ∫ _t in J y, η := by
      refine setIntegral_mono_on
        ((continuous_const.sub hg_cont).abs.continuousOn.integrableOn_Icc.mono_set (hJ_sub y hy))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht => ?_
      have hty_mem : (B - (y : ℝ)) / Real.sqrt B ∈ Icc (-(T + 1)) (T + 1) := by
        have := abs_le.mp ((hmem_SB y).mpr hy); constructor <;> linarith
      have ht_mem : t ∈ Icc (-(T + 1)) (T + 1) := hJ_sub y hy ht
      have hdist : dist ((B - (y : ℝ)) / Real.sqrt B) t < δ := by
        rw [Real.dist_eq, abs_lt]
        dsimp [J] at ht
        have hhalf : 1 / (2 * Real.sqrt B) < δ := by
          have : 1 / (2 * Real.sqrt B) ≤ 1 / Real.sqrt B := by
            rw [div_le_div_iff₀ (by positivity) hrtB_pos]; linarith
          linarith
        constructor <;> linarith [ht.1, ht.2]
      have hclose := hδ _ hty_mem _ ht_mem hdist
      exact (Real.dist_eq _ _ ▸ hclose).le
    rw [setIntegral_const, smul_eq_mul, hlen] at h2
    calc |∫ t in J y, (g ((B - (y : ℝ)) / Real.sqrt B) - g t)|
        ≤ ∫ t in J y, |g ((B - (y : ℝ)) / Real.sqrt B) - g t| := h1
      _ ≤ (1 / Real.sqrt B) * η := h2
      _ = η / Real.sqrt B := by ring
  set U : Set ℝ := ⋃ y ∈ S_B, J y
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion S_B fun _ _ => measurableSet_Ioc
  have hU_sub : U ⊆ Icc (-(T + 1)) (T + 1) := iUnion₂_subset hJ_sub
  have hint_U : ∫ t in U, g t = ∑ y ∈ S_B, ∫ t in J y, g t :=
    integral_biUnion_finset S_B (fun _ _ => measurableSet_Ioc) hJ_disj
      (fun y hy => hg_cont.continuousOn.integrableOn_Icc.mono_set (hJ_sub y hy))
  have hstep2 : |∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) - ∫ t in U, g t| ≤ ε / 3 := by
    rw [hint_U, ← Finset.sum_sub_distrib]
    calc |∑ y ∈ S_B, ((1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) - ∫ t in J y, g t)|
        ≤ ∑ y ∈ S_B, |(1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) - ∫ t in J y, g t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ S_B, (η / Real.sqrt B) := Finset.sum_le_sum hcell_err
      _ = (S_B.card : ℝ) * (η / Real.sqrt B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * T + 2) * Real.sqrt B) * (η / Real.sqrt B) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = ε / 6 := by dsimp [η]; field_simp [hrtB_pos.ne']
      _ ≤ ε / 3 := by linarith
  have hstep3 : |(∫ t in U, g t) - ∫ t in Icc (-T) T, g t| ≤ ε / 3 := by
    have hg_I : IntegrableOn g (Icc (-(T + 1)) (T + 1)) volume := hg_cont.continuousOn.integrableOn_Icc
    have hrew : (∫ t in U, g t) - (∫ t in Icc (-T) T, g t) =
        ∫ t in Icc (-(T + 1)) (T + 1), (U.indicator g t - (Icc (-T) T).indicator g t) := by
      have h1 : ∫ t in U, g t = ∫ t in Icc (-(T + 1)) (T + 1), U.indicator g t := by
        rw [setIntegral_indicator hU_meas, inter_eq_right.mpr hU_sub]
      have h2 : ∫ t in Icc (-T) T, g t = ∫ t in Icc (-(T + 1)) (T + 1), (Icc (-T) T).indicator g t := by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc (by linarith) (by linarith))]
      rw [h1, h2, ← integral_sub (hg_I.indicator hU_meas) (hg_I.indicator measurableSet_Icc)]
    rw [hrew]
    set S_bdy : Set ℝ := Icc (-T - 1 / Real.sqrt B) (-T + 1 / Real.sqrt B) ∪
      Icc (T - 1 / Real.sqrt B) (T + 1 / Real.sqrt B)
    have hSbdy_meas : MeasurableSet S_bdy := measurableSet_Icc.union measurableSet_Icc
    have hSbdy_fin : volume S_bdy < ⊤ :=
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)
    -- Show that outside `S_bdy`, `t ∈ U ↔ t ∈ Icc (-T) T`!
    have hdiff_sub : ∀ t ∈ Icc (-(T + 1)) (T + 1),
        |U.indicator g t - (Icc (-T) T).indicator g t| ≤ S_bdy.indicator (fun _ => Mg) t := by
      intro t ht
      by_cases hb : t ∈ S_bdy
      · rw [Set.indicator_of_mem hb]
        have hgt : |g t| ≤ Mg := by
          have := hMg t ht; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        by_cases h1 : t ∈ U <;> by_cases h2 : t ∈ Icc (-T) T <;>
          simp [h1, h2, hgt, hMg_pos.le]
      · rw [Set.indicator_of_notMem hb]
        -- Outside `S_bdy`, either `t < -T - 1/√B` or `t > T + 1/√B` (both outside `U` and `Icc (-T) T`)
        -- OR `-T + 1/√B < t < T - 1/√B` (both inside `U` and `Icc (-T) T`)!
        have hiff : t ∈ U ↔ t ∈ Icc (-T) T := by
          constructor
          · intro htU
            simp only [U, mem_iUnion] at htU
            obtain ⟨y, hy, htJ⟩ := htU
            have hty := abs_le.mp ((hmem_SB y).mpr hy)
            dsimp [J] at htJ
            have hlow : -T - 1 / Real.sqrt B ≤ t := by
              have : 1 / (2 * Real.sqrt B) ≤ 1 / Real.sqrt B := by
                rw [div_le_div_iff₀ (by positivity) hrtB_pos]; linarith
              linarith [htJ.1, hty.1]
            have hhi : t ≤ T + 1 / Real.sqrt B := by
              have : 1 / (2 * Real.sqrt B) ≤ 1 / Real.sqrt B := by
                rw [div_le_div_iff₀ (by positivity) hrtB_pos]; linarith
              linarith [htJ.2, hty.2]
            have hnot1 : ¬ (-T - 1 / Real.sqrt B ≤ t ∧ t ≤ -T + 1 / Real.sqrt B) := fun h => hb (Or.inl h)
            have hnot2 : ¬ (T - 1 / Real.sqrt B ≤ t ∧ t ≤ T + 1 / Real.sqrt B) := fun h => hb (Or.inr h)
            constructor <;> by_contra hcon <;> push_neg at hcon
            · exact hnot1 ⟨hlow, by linarith [show (0 : ℝ) < 1 / Real.sqrt B by positivity]⟩
            · exact hnot2 ⟨by linarith [show (0 : ℝ) < 1 / Real.sqrt B by positivity], hhi⟩
          · intro htI
            have hnot1 : ¬ (-T - 1 / Real.sqrt B ≤ t ∧ t ≤ -T + 1 / Real.sqrt B) := fun h => hb (Or.inl h)
            have hnot2 : ¬ (T - 1 / Real.sqrt B ≤ t ∧ t ≤ T + 1 / Real.sqrt B) := fun h => hb (Or.inr h)
            have ht_gt : -T + 1 / Real.sqrt B < t := by
              by_contra hle; push_neg at hle
              exact hnot1 ⟨by linarith [htI.1, show (0 : ℝ) < 1 / Real.sqrt B by positivity], hle⟩
            have ht_lt : t < T - 1 / Real.sqrt B := by
              by_contra hge; push_neg at hge
              exact hnot2 ⟨hge, by linarith [htI.2, show (0 : ℝ) < 1 / Real.sqrt B by positivity]⟩
            -- Pick `y = Nat.floor (B - t √B + 1/2)`: then `|B - t √B - y| ≤ 1/2`, i.e., `t ∈ J y` and `|t_y| ≤ T`!
            have harg_nn : 0 ≤ B - t * Real.sqrt B + 1 / 2 := by
              have h1 : t * Real.sqrt B ≤ T * Real.sqrt B := mul_le_mul_of_nonneg_right htI.2 hrtB_pos.le
              have h2 : 2 * T * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
                mul_le_mul_of_nonneg_right h2T_le hrtB_pos.le
              rw [Real.mul_self_sqrt hB_pos.le] at h2
              linarith
            set y₀ : ℕ := Nat.floor (B - t * Real.sqrt B + 1 / 2)
            have hy0_lo : (y₀ : ℝ) ≤ B - t * Real.sqrt B + 1 / 2 := Nat.floor_le harg_nn
            have hy0_hi : B - t * Real.sqrt B + 1 / 2 < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hty0_mem : y₀ ∈ S_B := by
              rw [← hmem_SB, abs_le]
              have hdiff : |(B - (y₀ : ℝ)) / Real.sqrt B - t| ≤ 1 / (2 * Real.sqrt B) := by
                have heq : (B - (y₀ : ℝ)) / Real.sqrt B - t = (B - t * Real.sqrt B - (y₀ : ℝ)) / Real.sqrt B := by
                  field_simp [hrtB_pos.ne']; ring
                rw [heq, abs_div, abs_of_pos hrtB_pos, div_le_div_iff₀ hrtB_pos (by positivity)]
                have habs : |B - t * Real.sqrt B - (y₀ : ℝ)| ≤ 1 / 2 := by
                  rw [abs_le]; constructor <;> linarith
                nlinarith
              have hhalf : 1 / (2 * Real.sqrt B) ≤ 1 / Real.sqrt B := by
                rw [div_le_div_iff₀ (by positivity) hrtB_pos]; linarith
              have := abs_le.mp hdiff
              constructor <;> linarith
            simp only [U, mem_iUnion]
            refine ⟨y₀, hty0_mem, ?_⟩
            dsimp [J]
            have hlo_t : (B - (y₀ : ℝ)) / Real.sqrt B - 1 / (2 * Real.sqrt B) < t := by
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hrtB_pos]
              have h1 : 1 / (2 * Real.sqrt B) * Real.sqrt B = 1 / 2 := by field_simp [hrtB_pos.ne']
              rw [add_mul, h1]; linarith
            have hhi_t : t ≤ (B - (y₀ : ℝ)) / Real.sqrt B + 1 / (2 * Real.sqrt B) := by
              rw [← sub_le_iff_le_add, le_div_iff₀ hrtB_pos]
              have h1 : 1 / (2 * Real.sqrt B) * Real.sqrt B = 1 / 2 := by field_simp [hrtB_pos.ne']
              rw [sub_mul, h1]; linarith
            exact ⟨hlo_t, hhi_t⟩
        by_cases h1 : t ∈ U
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1), sub_self, abs_zero]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1), sub_self, abs_zero]
    have h1 : |∫ t in Icc (-(T + 1)) (T + 1), (U.indicator g t - (Icc (-T) T).indicator g t)| ≤
        ∫ t in Icc (-(T + 1)) (T + 1), |U.indicator g t - (Icc (-T) T).indicator g t| :=
      abs_integral_le_integral_abs
    have h2 : ∫ t in Icc (-(T + 1)) (T + 1), |U.indicator g t - (Icc (-T) T).indicator g t| ≤
        ∫ t in Icc (-(T + 1)) (T + 1), S_bdy.indicator (fun _ => Mg) t :=
      setIntegral_mono_on (((hg_I.indicator hU_meas).sub (hg_I.indicator measurableSet_Icc)).abs)
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hSbdy_meas) measurableSet_Icc hdiff_sub
    have h3 : ∫ t in Icc (-(T + 1)) (T + 1), S_bdy.indicator (fun _ => Mg) t ≤
        (4 / Real.sqrt B) * Mg := by
      rw [setIntegral_indicator hSbdy_meas, setIntegral_const, smul_eq_mul]
      have hvol_le : volume.real (Icc (-(T + 1)) (T + 1) ∩ S_bdy) ≤ 4 / Real.sqrt B := by
        have hsub : volume (Icc (-(T + 1)) (T + 1) ∩ S_bdy) ≤ volume S_bdy := measure_mono inter_subset_right
        have hvol_S : volume S_bdy ≤ ENNReal.ofReal (4 / Real.sqrt B) := by
          dsimp [S_bdy]
          calc volume (Icc (-T - 1 / Real.sqrt B) (-T + 1 / Real.sqrt B) ∪ Icc (T - 1 / Real.sqrt B) (T + 1 / Real.sqrt B))
              ≤ volume (Icc (-T - 1 / Real.sqrt B) (-T + 1 / Real.sqrt B)) +
                volume (Icc (T - 1 / Real.sqrt B) (T + 1 / Real.sqrt B)) := measure_union_le _ _
            _ = ENNReal.ofReal (2 / Real.sqrt B) + ENNReal.ofReal (2 / Real.sqrt B) := by
                rw [Real.volume_Icc, Real.volume_Icc]
                congr 2 <;> ring
            _ = ENNReal.ofReal (4 / Real.sqrt B) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hsub.trans hvol_S)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      exact mul_le_mul_of_nonneg_right hvol_le hMg_pos.le
    calc |∫ t in Icc (-(T + 1)) (T + 1), (U.indicator g t - (Icc (-T) T).indicator g t)|
        ≤ (4 / Real.sqrt B) * Mg := h1.trans (h2.trans h3)
      _ = 4 * Mg / Real.sqrt B := by ring
      _ ≤ ε / 3 := hMg_bd
  have hcomb : |∑ y ∈ S_B, poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
      ∫ t in Icc (-T) T, g t| ≤
      |∑ y ∈ S_B, poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B) -
        ∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B)| +
      |∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B) - ∫ t in U, g t| +
      |(∫ t in U, g t) - ∫ t in Icc (-T) T, g t| := by
    have h1 := abs_sub_le
      (∑ y ∈ S_B, poissonPmf (B - x * Real.sqrt B) y * h ((B - (y : ℝ)) / Real.sqrt B))
      (∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B))
      (∫ t in Icc (-T) T, g t)
    have h2 := abs_sub_le
      (∑ y ∈ S_B, (1 / Real.sqrt B) * g ((B - (y : ℝ)) / Real.sqrt B))
      (∫ t in U, g t)
      (∫ t in Icc (-T) T, g t)
    linarith
  linarith

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
