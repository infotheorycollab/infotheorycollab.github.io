/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Liouville
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCompactness
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundFull

/-!
# Theorems 4 & 6 (Complete): Half-Line Gaussian KKT Existence, Full Convergence, Peak-Layer Count, and Unconditional `(173/250) A + O(√A)` Bound

Closes Handover Items **9** (`thm:edge-limit`) and **12** (`thm:0692-upper`) completely
unconditionally:
1. `integral_gaussPdf_mul_neg_half_sq`: exact Gaussian entropy identity
   `∫ t, φ(t - x) * (-t^2/2 - (1/2) log(2π)) dt = -x^2/2 - h_0`.
2. `peakAnalyticGap_tendsto_pointwise`: along any Prokhorov subsequence from
   `extract_tilted_subseq`, `(peakAnalyticGap (opt (φ n)) x).re → F_μ(x)` for every `x : ℝ`,
   and uniformly on every compact `[0, R]` via Cauchy's derivative bound from
   `peakAnalyticGap_analytic_and_growth`.
3. `extract_halfline_limit_subseq`: constructs a `HalfLineKKTSol` limit `μ_sol` with
   `F_{μ_sol}(0) = 0` and `F_{μ_sol}(-1) > 1/2`.
4. `peakAnalyticGap_neg_one_ge_quarter`: unconditional absolute `S₀ ≥ 16` such that
   `A / √(A + λ₀) ≥ S₀ ⟹ 1/4 ≤ ‖peakAnalyticGap opt (-1)‖`.
5. `theorem4_edge_limit_complete`: full Theorem 4 (existence & unconditional uniqueness of
   `HalfLineKKTSol`, full tilted-weak / output-density / KKT-gap convergence as `S → ∞`,
   `F(-1) > 1/2`, and unconditional `O(1 + R^2)` peak-layer atom count).
6. `theorem6_linear_upper_complete`: completely unconditional Theorem 6
   (`N(λ₀, A) ≤ (173/250) A + C_{λ₀} √A`), discharging `hupper` in `theorem6_linear_upper_full`.
-/

open scoped BigOperators Topology Real Classical ENNReal NNReal BoundedContinuousFunction
open Filter Real Set MeasureTheory Complex Metric
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Exact Gaussian Second-Moment & Entropy Identity -/

/-- `∫ u : ℝ, u * gaussPdf u = 0` via FTC on `-gaussPdf u`. -/
lemma integral_mul_gaussPdf_eq_zero : ∫ u : ℝ, u * gaussPdf u = 0 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ => -gaussPdf s) (u * gaussPdf u) u := by
    intro u; unfold gaussPdf
    have ha : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-u) u := by
      have hb := ((hasDerivAt_pow 2 u).neg).div_const 2
      refine hb.congr_deriv ?_; norm_num; ring
    have hc := (ha.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
    refine hc.congr_deriv ?_; ring
  have hint : Integrable (fun u : ℝ => u * gaussPdf u) volume := by
    have h := integrable_gaussPdf_mul_quad (f := fun t : ℝ => t) 0 1 zero_le_one measurable_id (fun u => by
      have : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      linarith)
    exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero, mul_comm])
  have hlim_top : Tendsto (fun u : ℝ => -gaussPdf u) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => gaussPdf u) atTop (nhds 0) := by
      refine squeeze_zero (fun u => (gaussPdf_pos u).le) gaussPdf_le_exp ?_
      have hsq : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * u ^ 2) atTop atBot := by
        have h2 : Tendsto (fun u : ℝ => -(u ^ 2) / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const (by norm_num : (0 : ℝ) < 2)
        exact h2.congr fun u => by ring
      exact Real.tendsto_exp_atBot.comp hsq
    simpa using h1.neg
  have hlim_bot : Tendsto (fun u : ℝ => -gaussPdf u) atBot (nhds 0) := by
    have heven : ∀ u : ℝ, -gaussPdf (-u) = -gaussPdf u := fun u => by unfold gaussPdf; ring_nf
    exact (hlim_top.comp tendsto_neg_atBot_atTop).congr fun u => heven u
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
  linarith

/-- `∫ u : ℝ, u^2 * gaussPdf u = 1` via integration by parts on `g(u) = -u * gaussPdf u`. -/
lemma integral_sq_mul_gaussPdf_eq_one : ∫ u : ℝ, u ^ 2 * gaussPdf u = 1 := by
  let g : ℝ → ℝ := fun u => -u * gaussPdf u
  have hderiv : ∀ u : ℝ, HasDerivAt g ((u ^ 2 - 1) * gaussPdf u) u := by
    intro u; dsimp [g]; unfold gaussPdf
    have h1 : HasDerivAt (fun s : ℝ => -s) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) (-u * Real.exp (-(u ^ 2) / 2)) u := by
      have ha : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-u) u := by
        have hb := ((hasDerivAt_pow 2 u).neg).div_const 2
        refine hb.congr_deriv ?_; norm_num; ring
      have hc := ha.exp
      refine hc.congr_deriv ?_; ring
    have h3 := h1.mul (h2.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    refine h3.congr_deriv ?_; ring
  have hint_sq : Integrable (fun u : ℝ => u ^ 2 * gaussPdf u) volume := by
    have h := integrable_gaussPdf_mul_quad (f := fun t : ℝ => t ^ 2) 0 1 zero_le_one
      (measurable_id.pow_const 2) (fun u => by rw [abs_of_nonneg (sq_nonneg u)]; linarith)
    exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero, mul_comm])
  have hint_one : Integrable gaussPdf volume := by
    have h := integrable_gaussPdf_shift 0
    exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero])
  have hint_deriv : Integrable (fun u : ℝ => (u ^ 2 - 1) * gaussPdf u) volume :=
    (hint_sq.sub hint_one).congr (Eventually.of_forall fun u => by change u ^ 2 * gaussPdf u - gaussPdf u = _; ring)
  have hlim_top : Tendsto g atTop (nhds 0) := by
    have hbd : ∀ u : ℝ, 0 ≤ u → |g u| ≤ Real.exp (-u / 2) * Real.exp 2 := by
      intro u hu
      dsimp [g]
      rw [abs_mul, abs_neg, abs_of_nonneg hu, abs_of_pos (gaussPdf_pos u)]
      have h1 : u ≤ Real.exp (u / 2) * 2 := by
        have := Real.add_one_le_exp (u / 2); linarith
      have h2 : gaussPdf u ≤ Real.exp (-(u ^ 2) / 2) := by
        have := gaussPdf_le_exp u
        rwa [show -(1 / 2 : ℝ) * u ^ 2 = -(u ^ 2) / 2 by ring] at this
      have h3 : u * gaussPdf u ≤ (Real.exp (u / 2) * 2) * Real.exp (-(u ^ 2) / 2) :=
        mul_le_mul h1 h2 (gaussPdf_pos u).le (by positivity)
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc u * gaussPdf u ≤ Real.exp (u / 2) * Real.exp 1 * Real.exp (-(u ^ 2) / 2) := by
            have h5 : Real.exp (u / 2) * 2 ≤ Real.exp (u / 2) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
            exact h3.trans (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
        _ = Real.exp (u / 2 + 1 - u ^ 2 / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-u / 2 + 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 1)])
        _ = Real.exp (-u / 2) * Real.exp 2 := Real.exp_add _ _
    refine squeeze_zero_norm' (a := fun u => Real.exp (-u / 2) * Real.exp 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs]; exact hbd u hu
    · have hdiv : Tendsto (fun u : ℝ => -u / 2) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      have h1 : Tendsto (fun u : ℝ => Real.exp (-u / 2) * Real.exp 2) atTop (nhds (0 * Real.exp 2)) :=
        (Real.tendsto_exp_atBot.comp hdiv).mul_const _
      simpa using h1
  have hlim_bot : Tendsto g atBot (nhds 0) := by
    have hodd : ∀ u : ℝ, g (-u) = -g u := fun u => by dsimp [g]; unfold gaussPdf; ring_nf
    have h1 : Tendsto (fun u : ℝ => -g (-u)) atBot (nhds (-0)) :=
      (hlim_top.comp tendsto_neg_atBot_atTop).neg
    simpa [hodd] using h1
  have hzero : ∫ u : ℝ, (u ^ 2 - 1) * gaussPdf u = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv hint_deriv hlim_bot hlim_top
  rw [sub_self] at hzero
  have hsub : ∫ u : ℝ, (u ^ 2 - 1) * gaussPdf u =
      (∫ u : ℝ, u ^ 2 * gaussPdf u) - ∫ u : ℝ, gaussPdf u := by
    rw [← integral_sub hint_sq hint_one]
    congr 1; ext u; ring
  rw [hsub, integral_gaussPdf_eq_one] at hzero
  linarith

/-- Exact Gaussian entropy identity:
    `∫ t, gaussPdf (t - x) * (-t^2 / 2 - (1/2) log(2π)) = -(x^2 / 2) - gaussEntropyH0`. -/
lemma integral_gaussPdf_mul_neg_half_sq (x : ℝ) :
    ∫ t : ℝ, gaussPdf (t - x) * (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) =
      -(x ^ 2) / 2 - gaussEntropyH0 := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => gaussPdf (t - x) * (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) x
  rw [← hshift]
  have h1 : Integrable (fun u : ℝ => u ^ 2 * gaussPdf u) volume := by
    have h := integrable_gaussPdf_mul_quad (f := fun t : ℝ => t ^ 2) 0 1 zero_le_one
      (measurable_id.pow_const 2) (fun u => by rw [abs_of_nonneg (sq_nonneg u)]; linarith)
    exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero, mul_comm])
  have h2 : Integrable (fun u : ℝ => u * gaussPdf u) volume := by
    have h := integrable_gaussPdf_mul_quad (f := fun t : ℝ => t) 0 1 zero_le_one measurable_id (fun u => by
      have : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      linarith)
    exact h.congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero, mul_comm])
  have h3 : Integrable gaussPdf volume :=
    (integrable_gaussPdf_shift 0).congr (Eventually.of_forall fun u => by dsimp only; rw [sub_zero])
  have hrew : (fun u : ℝ => gaussPdf (u + x - x) * (-((u + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
      fun u => (-(1 / 2 : ℝ)) * (u ^ 2 * gaussPdf u) + ((-x) * (u * gaussPdf u) +
        (-(x ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) * gaussPdf u) := by
    ext u; rw [add_sub_cancel_right]; ring
  have h23 : Integrable (fun u : ℝ => (-x) * (u * gaussPdf u) +
      (-(x ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) * gaussPdf u) volume :=
    (h2.const_mul _).add (h3.const_mul _)
  rw [hrew, integral_add (h1.const_mul _) h23,
    integral_add (h2.const_mul _) (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_mul_gaussPdf_eq_one, integral_mul_gaussPdf_eq_zero, integral_gaussPdf_eq_one]
  unfold gaussEntropyH0
  rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Quadratic log envelope for `q_μ(t) = ∫ z, gaussPdf (t - z) ∂μ` for any nonzero cell-bounded `μ` on `[0, ∞)`. -/
lemma gaussConv_log_quad_bound {μ : Measure ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : μ (Iio 0) = 0) (hnonzero : μ univ ≠ 0)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal M) :
    ∃ C_q : ℝ, 0 < C_q ∧ ∀ t : ℝ, |Real.log (∫ z, gaussPdf (t - z) ∂μ)| ≤ C_q * (1 + t ^ 2) := by
  obtain ⟨K, hK_pos, hK⟩ := integral_exp_neg_sq_le_of_cell_bound hM.le
    (show (0 : ℝ) < 1 / 2 by norm_num) hsupp hcell
  -- Upper bound `q_μ t ≤ K`:
  have hup : ∀ t : ℝ, ∫ z, gaussPdf (t - z) ∂μ ≤ K := fun t => by
    have hint_φ : Integrable (fun z : ℝ => gaussPdf (t - z)) μ :=
      (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t - z))
    exact (integral_mono hint_φ (hK t).1 fun z => gaussPdf_le_exp (t - z)).trans (hK t).2
  -- Lower bound from a positive cell `j₀`:
  have hex : ∃ j₀ : ℕ, 0 < μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) := by
    by_contra hall; push_neg at hall
    have hzero : μ (Ici (0 : ℝ)) = 0 := by
      have hunion : Ici (0 : ℝ) = ⋃ j : ℕ, Ico (j : ℝ) ((j : ℝ) + 1) := by
        ext x; simp only [mem_Ici, mem_iUnion, mem_Ico]
        exact ⟨fun hx => ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩,
          fun ⟨j, hj, _⟩ => (Nat.cast_nonneg j).trans hj⟩
      rw [hunion]; exact measure_iUnion_null fun j => le_antisymm (hall j) bot_le
    exact hnonzero (by rw [← Iio_union_Ici (a := (0 : ℝ))]; exact measure_union_null hsupp hzero)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_fin : μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) ≠ ⊤ := ((hcell j₀).trans_lt ENNReal.ofReal_lt_top).ne
  set m₀ : ℝ := (μ (Ico (j₀ : ℝ) ((j₀ : ℝ) + 1))).toReal
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hj₀.ne' hj₀_fin
  set c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((j₀ : ℝ) + 1) ^ 2)) * m₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hlow : ∀ t : ℝ, c₀ * Real.exp (-(t ^ 2)) ≤ ∫ z, gaussPdf (t - z) ∂μ := fun t => by
    have hint_φ : Integrable (fun z : ℝ => gaussPdf (t - z)) μ :=
      (hK t).1.mono' (continuous_gaussPdf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (gaussPdf_pos _).le]; exact gaussPdf_le_exp (t - z))
    set v : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((j₀ : ℝ) + 1) ^ 2) - t ^ 2)
    have h1 : v * m₀ ≤ ∫ z in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), gaussPdf (t - z) ∂μ := by
      have hconst : ∫ _z in Ico (j₀ : ℝ) ((j₀ : ℝ) + 1), v ∂μ = v * m₀ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (C := v) (hs := hj₀_fin))
        hint_φ.integrableOn measurableSet_Ico fun z hz => ?_
      dsimp [v]; unfold gaussPdf
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hz2 : z ^ 2 ≤ ((j₀ : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ z := (Nat.cast_nonneg j₀).trans hz.1
        nlinarith [hz.2]
      nlinarith [sq_nonneg (t + z)]
    have hset := setIntegral_le_integral (s := Ico (j₀ : ℝ) ((j₀ : ℝ) + 1)) hint_φ
      (Eventually.of_forall fun z => (gaussPdf_pos _).le)
    have heq : c₀ * Real.exp (-(t ^ 2)) = v * m₀ := by
      dsimp [c₀, v]; rw [show -(((j₀ : ℝ) + 1) ^ 2) - t ^ 2 = -(((j₀ : ℝ) + 1) ^ 2) + -(t ^ 2) by ring, Real.exp_add]; ring
    linarith
  set C_q : ℝ := |Real.log K| + |Real.log c₀| + 2
  refine ⟨C_q, by dsimp [C_q]; positivity, fun t => ?_⟩
  have hq_pos : 0 < ∫ z, gaussPdf (t - z) ∂μ := lt_of_lt_of_le (by positivity) (hlow t)
  have h1 : Real.log (∫ z, gaussPdf (t - z) ∂μ) ≤ Real.log K := Real.log_le_log hq_pos (hup t)
  have h2 : Real.log c₀ - t ^ 2 ≤ Real.log (∫ z, gaussPdf (t - z) ∂μ) := by
    have := Real.log_le_log (by positivity) (hlow t)
    rwa [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [abs_le]
  dsimp [C_q]
  constructor
  · nlinarith [sq_nonneg t, neg_abs_le (Real.log c₀), abs_nonneg (Real.log K), abs_nonneg (Real.log c₀)]
  · nlinarith [sq_nonneg t, le_abs_self (Real.log K), abs_nonneg (Real.log K), abs_nonneg (Real.log c₀)]

/-! ## 2. Pointwise & Compact-Uniform Convergence of `peakAnalyticGap` -/

set_option maxHeartbeats 1200000 in
/-- Pointwise convergence of `peakAnalyticGap` on `ℝ`: along any Prokhorov subsequence
    from `extract_tilted_subseq`, `(peakAnalyticGap (opt (φ n)) (x : ℂ)).re → F_μ(x)`. -/
theorem peakAnalyticGap_tendsto_pointwise
    {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hB_tend : Tendsto (fun n => A n + lam₀ n) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {μ : Measure ℝ} (hsupp : μ (Iio 0) = 0) (hnonzero : μ univ ≠ 0)
    (hcell : ∀ j : ℕ, μ (Ico (j : ℝ) ((j : ℝ) + 1)) ≤ ENNReal.ofReal (9 * Real.exp 1))
    (htend_bcf : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)))
        atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ)))
    (x : ℝ) :
    let q_μ : ℝ → ℝ := fun t => ∫ z, gaussPdf (t - z) ∂μ
    Tendsto (fun n => (peakAnalyticGap (opt (φ n)) (x : ℂ)).re) atTop
      (nhds (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (q_μ t))) := by
  intro q_μ
  obtain ⟨hq_cont, hq_pos⟩ := gaussConv_continuous_and_pos (by positivity : (0 : ℝ) < 9 * Real.exp 1)
    hsupp hnonzero hcell
  obtain ⟨C_q, hCq_pos, hCq_bd⟩ := gaussConv_log_quad_bound (by positivity : (0 : ℝ) < 9 * Real.exp 1)
    hsupp hnonzero hcell
  have hlog_φ_eq : ∀ t : ℝ, Real.log (gaussPdf t) = -(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    intro t; unfold gaussPdf
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hint_logq : Integrable (fun t : ℝ => gaussPdf (t - x) * Real.log (q_μ t)) volume :=
    integrable_gaussPdf_mul_quad x C_q hCq_pos.le hq_cont.measurable.log hCq_bd
  have hint_logφ : Integrable (fun t : ℝ => gaussPdf (t - x) * Real.log (gaussPdf t)) volume :=
    integrable_gaussPdf_mul_quad x (1 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|) (by positivity)
      continuous_gaussPdf.measurable.log (fun t => by
        rw [hlog_φ_eq t]
        have htri := abs_sub (-(t ^ 2) / 2) ((1 / 2 : ℝ) * Real.log (2 * Real.pi))
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        nlinarith [sq_nonneg t, abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi))])
  have htarget_eq : -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (q_μ t) =
      x ^ 2 / 2 + ∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t)) := by
    have hsub : ∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t)) =
        (∫ t : ℝ, gaussPdf (t - x) * Real.log (gaussPdf t)) -
        ∫ t : ℝ, gaussPdf (t - x) * Real.log (q_μ t) := by
      rw [← integral_sub hint_logφ hint_logq]; congr 1; ext t; ring
    rw [hsub]
    have hφ_int : ∫ t : ℝ, gaussPdf (t - x) * Real.log (gaussPdf t) = -(x ^ 2) / 2 - gaussEntropyH0 := by
      simp_rw [hlog_φ_eq]; exact integral_gaussPdf_mul_neg_half_sq x
    rw [hφ_int]; ring
  rw [htarget_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C₃, B₀_env, hC₃_pos, hB0_16, henv⟩ := peak_quad_log_envelope
  -- Step 1: Choose `T ≥ 1` large enough so BOTH the Poisson tail and the Gaussian integral tail are `≤ ε / 8`!
  -- Gaussian tail: `∫_{t ∉ [-T, T]} gaussPdf (t - x) * |log φ(t) - log q_μ(t)| dt → 0` as `T → ∞`!
  have hint_abs : Integrable (fun t : ℝ => gaussPdf (t - x) * |Real.log (gaussPdf t) - Real.log (q_μ t)|) volume :=
    (hint_logφ.sub hint_logq).abs.congr
      (Eventually.of_forall fun t => by
        dsimp only [Pi.sub_apply]
        rw [← mul_sub, abs_mul, abs_of_pos (gaussPdf_pos _)])
  have hgauss_tail_tend : Tendsto (fun T : ℝ =>
      ∫ t in Icc (-T) T, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t)))
      atTop (nhds (∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t)))) := by
    have hdct : Tendsto (fun T : ℝ => ∫ t : ℝ, (Icc (-T) T).indicator
        (fun s => gaussPdf (s - x) * (Real.log (gaussPdf s) - Real.log (q_μ s))) t)
        atTop (nhds (∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => gaussPdf (t - x) * |Real.log (gaussPdf t) - Real.log (q_μ t)|)
        (Eventually.of_forall fun T => ((hint_logφ.sub hint_logq).congr
          (Eventually.of_forall fun s => by
            change gaussPdf (s - x) * Real.log (gaussPdf s) - gaussPdf (s - x) * Real.log (q_μ s) = _
            ring)).aestronglyMeasurable.indicator measurableSet_Icc)
        (Eventually.of_forall fun T => Eventually.of_forall fun t => by
          by_cases ht : t ∈ Icc (-T) T
          · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos _)]
          · rw [Set.indicator_of_notMem ht, norm_zero]
            exact mul_nonneg (gaussPdf_pos _).le (abs_nonneg _))
        hint_abs
        (Eventually.of_forall fun t => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop |t|] with T hT
          rw [Set.indicator_of_mem (abs_le.mp hT)])
    refine hdct.congr fun T => integral_indicator measurableSet_Icc
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hgauss_tail_tend) (ε / 8) (by positivity)
  set C_tail : ℝ := C₃ * (2 * (8 * (x ^ 4 + 1) + 256))
  have hCtail_pos : 0 < C_tail := by dsimp [C_tail]; positivity
  set T : ℝ := max (max 1 T₁) (Real.sqrt (8 * C_tail / ε) + 1)
  have hT_ge1 : 1 ≤ T := (le_max_left 1 T₁).trans (le_max_left _ _)
  have hT_pos : 0 < T := by linarith
  have hT_geT1 : T₁ ≤ T := (le_max_right 1 T₁).trans (le_max_left _ _)
  have hgauss_tail : |(∫ t in Icc (-T) T, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t))) -
      ∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t))| ≤ ε / 8 :=
    (Real.dist_eq _ _ ▸ hT₁ T hT_geT1).le
  have hpoiss_tail_bound : C_tail / T ^ 2 ≤ ε / 8 := by
    have h1 : Real.sqrt (8 * C_tail / ε) ≤ T := by linarith [le_max_right (max 1 T₁) (Real.sqrt (8 * C_tail / ε) + 1)]
    have hsq : 8 * C_tail / ε ≤ T ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp hsq
    linarith
  -- Step 2: Uniform lower bounds on `gaussPdf t` and `q_μ t` on `[-T, T]`, and uniform `log` closeness!
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc (a := -T) (b := T) |>.exists_isMinOn
    ⟨0, by linarith, by linarith⟩ hq_cont.continuousOn
  set m_q : ℝ := min (q_μ t_min) (gaussPdf T)
  have hmq_pos : 0 < m_q := lt_min (hq_pos t_min) (gaussPdf_pos T)
  have hq_ge_mq : ∀ t ∈ Icc (-T) T, m_q ≤ q_μ t := fun t ht => (min_le_left _ _).trans (ht_min ht)
  have hφ_ge_mq : ∀ t ∈ Icc (-T) T, m_q ≤ gaussPdf t := fun t ht => by
    refine (min_le_right _ _).trans ?_
    unfold gaussPdf
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : t ^ 2 ≤ T ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
    linarith
  -- Tolerance `δ_log := min (m_q / 2) (m_q * ε / 32)` ensures `|log a - log b| ≤ ε / 16` when `|a - b| ≤ δ_log` and `b ≥ m_q`!
  set δ_log : ℝ := min (m_q / 2) (m_q * ε / 32)
  have hδlog_pos : 0 < δ_log := by positivity
  -- Uniform `peakScaledQ → q_μ` on `|t_y| ≤ T` with tolerance `δ_log`:
  have hq_unif := peakScaledQ_tendsto_uniform hlam hA hB_tend opt hφ_mono hsupp hcell htend_bcf hT_pos hδlog_pos
  -- Uniform `√B p_B(y) → gaussPdf t_y` on `|t_y| ≤ T` with tolerance `δ_log` (Stirling at `x = 0`):
  obtain ⟨B_st0, hBst0_16, hst0⟩ := stirling_poisson_local_limit (T := T) (X := 0) (ε := δ_log)
    hT_pos.le le_rfl hδlog_pos
  -- Poisson Riemann sum convergence for `h(t) = log(gaussPdf t) - log(q_μ t)` on `[-T, T]`:
  have hh_cont : Continuous (fun t : ℝ => Real.log (gaussPdf t) - Real.log (q_μ t)) :=
    (continuous_gaussPdf.log fun t => (gaussPdf_pos t).ne').sub (hq_cont.log fun t => (hq_pos t).ne')
  obtain ⟨B_riem, hBriem_16, hriem⟩ := poisson_riemann_sum_tendsto hT_pos x hh_cont (show (0 : ℝ) < ε / 8 by positivity)
  -- Threshold `B_req` for all quantitative conditions simultaneously:
  set B_req : ℝ := max (max B₀_env (max B_st0 B_riem))
    (max (max 16 (4 * x ^ 2 + 4)) (max ((4 * |x| + 2) ^ 2) ((64 * (|x| ^ 3 + |x| ^ 2 + 1) / ε + 1) ^ 2)))
  have hBφ_tend : Tendsto (fun n => A (φ n) + lam₀ (φ n)) atTop atTop :=
    hB_tend.comp hφ_mono.tendsto_atTop
  have hev : ∀ᶠ n in atTop,
      (∀ y : ℕ, |((A (φ n) + lam₀ (φ n)) - (y : ℝ)) / Real.sqrt (A (φ n) + lam₀ (φ n))| ≤ T →
        |peakScaledQ (opt (φ n)) y - q_μ (((A (φ n) + lam₀ (φ n)) - (y : ℝ)) / Real.sqrt (A (φ n) + lam₀ (φ n)))| ≤ δ_log) ∧
      B_req ≤ A (φ n) + lam₀ (φ n) :=
    hq_unif.and (hBφ_tend.eventually (eventually_ge_atTop B_req))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hq_n, hB_ge⟩ := hN n hn
  set B : ℝ := A (φ n) + lam₀ (φ n)
  have hB_env : B₀_env ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB_ge
  have hB_st0 : B_st0 ≤ B := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB_ge
  have hB_riem : B_riem ≤ B := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB_ge
  have hB_m4 : max 16 (4 * x ^ 2 + 4) ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_ge
  have hB_x2 : (4 * |x| + 2) ^ 2 ≤ B := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_ge
  have hB_eps : (64 * (|x| ^ 3 + |x| ^ 2 + 1) / ε + 1) ^ 2 ≤ B :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hB_ge
  have hB_pos : 0 < B := by linarith [le_max_left (16 : ℝ) (4 * x ^ 2 + 4)]
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge1 : 4 * |x| + 2 ≤ Real.sqrt B := by
    have := Real.sqrt_le_sqrt hB_x2; rwa [Real.sqrt_sq (by positivity)] at this
  have hrtB_ge2 : 64 * (|x| ^ 3 + |x| ^ 2 + 1) / ε + 1 ≤ Real.sqrt B := by
    have := Real.sqrt_le_sqrt hB_eps; rwa [Real.sqrt_sq (by positivity)] at this
  set u : ℝ := B - x * Real.sqrt B
  have hδ_le_half : |-x / Real.sqrt B| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hrtB_pos, div_le_iff₀ hrtB_pos]; linarith
  have hu_pos : 0 < u := by
    have h1 : |x| / Real.sqrt B ≤ 1 / 2 := by
      rw [div_le_iff₀ hrtB_pos]; linarith
    have h2 : x * Real.sqrt B ≤ B / 2 := by
      have : |x| * Real.sqrt B ≤ (Real.sqrt B / 2) * Real.sqrt B :=
        mul_le_mul_of_nonneg_right (by linarith) hrtB_pos.le
      rw [div_mul_eq_mul_div, Real.mul_self_sqrt hB_pos.le] at this
      linarith [le_abs_self x, mul_le_mul_of_nonneg_right (le_abs_self x) hrtB_pos.le]
    dsimp [u]; linarith
  -- Rewrite `(peakAnalyticGap (opt (φ n)) (x : ℂ)).re` cleanly:
  let a_n : ℕ → ℝ := fun y => Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ (opt (φ n)) y)
  have ha_bd : ∀ y : ℕ, |a_n y| ≤ C₃ * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) := fun y => by
    dsimp only [a_n]; rw [abs_sub_comm]
    exact (abs_sub _ _).trans (by simpa [B] using henv (hlam (φ n)) (hA (φ n)) hB_env (opt (φ n)) y)
  obtain ⟨hsum_t2, hpoiss_tail_raw⟩ := poisson_fourth_moment_tail (x := x) (T := T) (B := B) hT_ge1 hB_m4
  have hsum_an : Summable (fun y : ℕ => poissonPmf u y * a_n y) := by
    refine Summable.of_norm_bounded (g := fun y => C₃ * (poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)))
      (hsum_t2.mul_left C₃) (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
    have := mul_le_mul_of_nonneg_left (ha_bd y) (poissonPmf_nonneg hu_pos.le y)
    linarith
  have hre_eq : (peakAnalyticGap (opt (φ n)) (x : ℂ)).re =
      (u * Real.log (u / B) - u + B) + ∑' y : ℕ, poissonPmf u y * a_n y := by
    unfold peakAnalyticGap
    dsimp only
    have huC : ((B : ℂ) - (x : ℂ) * (Real.sqrt B : ℂ)) = (u : ℂ) := by dsimp [u]; push_cast; ring
    change (((B : ℂ) - (x : ℂ) * (Real.sqrt B : ℂ)) *
        Complex.log (((B : ℂ) - (x : ℂ) * (Real.sqrt B : ℂ)) / (B : ℂ)) -
        ((B : ℂ) - (x : ℂ) * (Real.sqrt B : ℂ)) + (B : ℂ) +
        ∑' y : ℕ, complexPoissonPmf ((B : ℂ) - (x : ℂ) * (Real.sqrt B : ℂ)) y *
          ((Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ (opt (φ n)) y) : ℝ) : ℂ)).re = _
    rw [huC]
    have hlogC : Complex.log ((u : ℂ) / (B : ℂ)) = ((Real.log (u / B) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_log (div_pos hu_pos hB_pos).le]
    rw [hlogC]
    have htsumC : ∑' y : ℕ, complexPoissonPmf (u : ℂ) y * ((a_n y : ℝ) : ℂ) =
        ((∑' y : ℕ, poissonPmf u y * a_n y : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext y
      have hpC : complexPoissonPmf (u : ℂ) y = (poissonPmf u y : ℂ) := by
        unfold complexPoissonPmf poissonPmf; push_cast; ring
      rw [hpC, Complex.ofReal_mul]
    change (((u : ℂ) * ((Real.log (u / B) : ℝ) : ℂ) - (u : ℂ) + (B : ℂ)) +
        ∑' y : ℕ, complexPoissonPmf (u : ℂ) y * ((a_n y : ℝ) : ℂ)).re = _
    rw [htsumC]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  -- Piece A: `|(u * log(u / B) - u + B) - x^2 / 2| ≤ ε / 8`:
  have hpieceA : |(u * Real.log (u / B) - u + B) - x ^ 2 / 2| ≤ ε / 8 := by
    have hdiv : u / B = 1 + (-x / Real.sqrt B) := by
      dsimp [u]
      have h1 : x * Real.sqrt B / B = x / Real.sqrt B := by
        rw [div_eq_div_iff hB_pos.ne' hrtB_pos.ne', mul_assoc, Real.mul_self_sqrt hB_pos.le]
      rw [sub_div, div_self hB_pos.ne', h1]; ring
    rw [hdiv]
    have hlog_q := abs_log_one_add_sub_quad_le hδ_le_half
    set δ : ℝ := -x / Real.sqrt B
    have hu_eq : u = B * (1 + δ) := by
      dsimp [u, δ]; field_simp [hrtB_pos.ne']; nlinarith [Real.mul_self_sqrt hB_pos.le]
    have hrew : (u * Real.log (1 + δ) - u + B) - x ^ 2 / 2 =
        u * (Real.log (1 + δ) - (δ - δ ^ 2 / 2)) + (x ^ 3) / (2 * Real.sqrt B) := by
      have hBδ2 : B * δ ^ 2 = x ^ 2 := by
        dsimp [δ]; rw [div_pow, neg_sq, Real.sq_sqrt hB_pos.le]; field_simp [hB_pos.ne']
      have huδ : u * δ = -x * Real.sqrt B + x ^ 2 := by
        dsimp [u, δ]; field_simp [hrtB_pos.ne']; nlinarith [Real.mul_self_sqrt hB_pos.le]
      have huδ2 : u * (δ ^ 2 / 2) = x ^ 2 / 2 - x ^ 3 / (2 * Real.sqrt B) := by
        have h1 : u * δ ^ 2 = x ^ 2 - x ^ 3 / Real.sqrt B := by
          have ha : u * δ ^ 2 = (B - x * Real.sqrt B) * (x ^ 2 / B) := by
            dsimp [u, δ]; rw [div_pow, neg_sq, Real.sq_sqrt hB_pos.le]
          rw [ha, sub_mul, mul_div_cancel₀ _ hB_pos.ne']
          congr 1
          rw [mul_div_assoc', div_eq_div_iff hB_pos.ne' hrtB_pos.ne',
            show x * Real.sqrt B * x ^ 2 * Real.sqrt B = x ^ 3 * (Real.sqrt B * Real.sqrt B) by ring,
            Real.mul_self_sqrt hB_pos.le]
        calc u * (δ ^ 2 / 2) = (u * δ ^ 2) / 2 := by ring
          _ = (x ^ 2 - x ^ 3 / Real.sqrt B) / 2 := by rw [h1]
          _ = x ^ 2 / 2 - x ^ 3 / (2 * Real.sqrt B) := by ring
      have hBu : B - u = x * Real.sqrt B := by dsimp [u]; ring
      linarith
    rw [hrew]
    have hu_le : u ≤ 2 * B := by
      have h1 : -x * Real.sqrt B ≤ B := by
        have : |x| * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B :=
          mul_le_mul_of_nonneg_right (by linarith) hrtB_pos.le
        rw [Real.mul_self_sqrt hB_pos.le] at this
        linarith [neg_le_abs x, mul_le_mul_of_nonneg_right (neg_le_abs x) hrtB_pos.le]
      dsimp [u]; linarith
    have h1 : |u * (Real.log (1 + δ) - (δ - δ ^ 2 / 2))| ≤ 2 * |x| ^ 3 / Real.sqrt B := by
      rw [abs_mul, abs_of_pos hu_pos]
      have hδ3 : |δ| ^ 3 = |x| ^ 3 / (B * Real.sqrt B) := by
        dsimp [δ]; rw [abs_div, abs_neg, abs_of_pos hrtB_pos, div_pow,
          show Real.sqrt B ^ 3 = Real.sqrt B ^ 2 * Real.sqrt B by ring, Real.sq_sqrt hB_pos.le]
      calc u * |Real.log (1 + δ) - (δ - δ ^ 2 / 2)|
          ≤ (2 * B) * |δ| ^ 3 := mul_le_mul hu_le hlog_q (abs_nonneg _) (by positivity)
        _ = 2 * |x| ^ 3 / Real.sqrt B := by rw [hδ3]; field_simp [hB_pos.ne', hrtB_pos.ne']
    have h2 : |x ^ 3 / (2 * Real.sqrt B)| ≤ |x| ^ 3 / Real.sqrt B := by
      rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 2 * Real.sqrt B)]
      have : 0 ≤ |x| ^ 3 / Real.sqrt B := by positivity
      have heq : |x| ^ 3 / (2 * Real.sqrt B) = (|x| ^ 3 / Real.sqrt B) / 2 := by ring
      linarith
    have h3 : 3 * |x| ^ 3 / Real.sqrt B ≤ ε / 8 := by
      rw [div_le_iff₀ hrtB_pos]
      have h4 : 64 * (|x| ^ 3 + |x| ^ 2 + 1) ≤ Real.sqrt B * ε :=
        (div_le_iff₀ hε).mp (show 64 * (|x| ^ 3 + |x| ^ 2 + 1) / ε ≤ Real.sqrt B by linarith)
      have hx3 : 0 ≤ |x| ^ 3 := by positivity
      have hx2 : 0 ≤ |x| ^ 2 := by positivity
      calc 3 * |x| ^ 3 ≤ 8 * (|x| ^ 3 + |x| ^ 2 + 1) := by linarith
        _ ≤ (Real.sqrt B * ε) / 8 := by linarith
        _ = ε / 8 * Real.sqrt B := by ring
    have hsum : 2 * |x| ^ 3 / Real.sqrt B + |x| ^ 3 / Real.sqrt B = 3 * |x| ^ 3 / Real.sqrt B := by ring
    exact (abs_add_le _ _).trans (by linarith)
  -- Piece B: Split `∑' y, poissonPmf u y * a_n y` at `|t_y| ≤ T` and `|t_y| > T`!
  have hsum_core : Summable (fun y : ℕ => if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then poissonPmf u y * a_n y else 0) :=
    Summable.of_norm_bounded (g := fun y => C₃ * (poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)))
      (hsum_t2.mul_left C₃) (fun y => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
          have := mul_le_mul_of_nonneg_left (ha_bd y) (poissonPmf_nonneg hu_pos.le y); linarith
        · rw [norm_zero]; exact mul_nonneg hC₃_pos.le (mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by positivity)))
  have hsum_tail_an : Summable (fun y : ℕ => if T < |(B - (y : ℝ)) / Real.sqrt B| then poissonPmf u y * a_n y else 0) :=
    Summable.of_norm_bounded (g := fun y => C₃ * (poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)))
      (hsum_t2.mul_left C₃) (fun y => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
          have := mul_le_mul_of_nonneg_left (ha_bd y) (poissonPmf_nonneg hu_pos.le y); linarith
        · rw [norm_zero]; exact mul_nonneg hC₃_pos.le (mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by positivity)))
  have hsplit_an : ∑' y : ℕ, poissonPmf u y * a_n y =
      (∑' y : ℕ, if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then poissonPmf u y * a_n y else 0) +
      (∑' y : ℕ, if T < |(B - (y : ℝ)) / Real.sqrt B| then poissonPmf u y * a_n y else 0) := by
    rw [← Summable.tsum_add hsum_core hsum_tail_an]
    congr 1; ext y; by_cases h : |(B - (y : ℝ)) / Real.sqrt B| ≤ T
    · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
    · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  have htail_an_le : |∑' y : ℕ, if T < |(B - (y : ℝ)) / Real.sqrt B| then poissonPmf u y * a_n y else 0| ≤ ε / 8 := by
    have hsum_bound : Summable (fun y : ℕ => if T < |(B - (y : ℝ)) / Real.sqrt B| then
        C₃ * (poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs; exact mul_nonneg hC₃_pos.le (mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by positivity)); rfl)
        (fun y => by split_ifs; exact le_rfl; exact mul_nonneg hC₃_pos.le (mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by positivity)))
        (hsum_t2.mul_left C₃)
    have h1 := norm_tsum_le_tsum_norm hsum_tail_an.norm
    rw [Real.norm_eq_abs] at h1
    have h2 : ∑' y : ℕ, ‖if T < |(B - (y : ℝ)) / Real.sqrt B| then poissonPmf u y * a_n y else 0‖ ≤
        C₃ * ∑' y : ℕ, (if T < |(B - (y : ℝ)) / Real.sqrt B| then
          poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) := by
      rw [← tsum_mul_left]
      refine hsum_tail_an.norm.tsum_le_tsum (fun y => ?_) (by
        refine hsum_bound.congr fun y => by split_ifs <;> ring)
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
        have := mul_le_mul_of_nonneg_left (ha_bd y) (poissonPmf_nonneg hu_pos.le y); linarith
      · simp
    have h3 : C₃ * ∑' y : ℕ, (if T < |(B - (y : ℝ)) / Real.sqrt B| then
          poissonPmf u y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) else 0) ≤ C_tail / T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpoiss_tail_raw hC₃_pos.le
      exact this.trans_eq (by dsimp [C_tail]; ring)
    exact (h1.trans h2).trans (h3.trans hpoiss_tail_bound)
  -- Piece C: Core `|t_y| ≤ T`: `|a_n y - (log(gaussPdf t_y) - log(q_μ t_y))| ≤ ε / 8`!
  have hlog_close : ∀ a b : ℝ, m_q ≤ b → |a - b| ≤ δ_log → |Real.log a - Real.log b| ≤ ε / 16 := by
    intro a b hb hab
    have hδ1 : δ_log ≤ m_q / 2 := min_le_left _ _
    have hδ2 : δ_log ≤ m_q * ε / 32 := min_le_right _ _
    have ha_ge : m_q / 2 ≤ a := by linarith [(abs_le.mp hab).1]
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    -- `|log a - log b| = |log(1 + (a - b) / b)| ≤ 2 |a - b| / b` for `|(a - b) / b| ≤ 1/2`!
    have hratio : |(a - b) / b| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos]; linarith
    have hlog_sub : Real.log a - Real.log b = Real.log (1 + (a - b) / b) := by
      rw [← Real.log_div ha_pos.ne' hb_pos.ne']; congr 1; field_simp [hb_pos.ne']; ring
    rw [hlog_sub]
    have h1 : |Real.log (1 + (a - b) / b)| ≤ 2 * |(a - b) / b| := by
      set d : ℝ := (a - b) / b
      have hq : |Real.log (1 + d) - (d - d ^ 2 / 2)| ≤ |d| ^ 3 := abs_log_one_add_sub_quad_le hratio
      have h3 : |d - d ^ 2 / 2| ≤ (3 / 2 : ℝ) * |d| := by
        have htri := abs_sub d (d ^ 2 / 2)
        have hsq : |d ^ 2 / 2| = |d| ^ 2 / 2 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hsq] at htri
        nlinarith [abs_nonneg d, hratio]
      have h4 : |d| ^ 3 ≤ (1 / 4 : ℝ) * |d| := by
        nlinarith [sq_nonneg |d|, abs_nonneg d, hratio]
      have h5 : |Real.log (1 + d)| ≤ |Real.log (1 + d) - (d - d ^ 2 / 2)| + |d - d ^ 2 / 2| := by
        calc |Real.log (1 + d)| = |(Real.log (1 + d) - (d - d ^ 2 / 2)) + (d - d ^ 2 / 2)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [abs_nonneg d]
    have h2 : 2 * |(a - b) / b| ≤ 2 * (δ_log / m_q) := by
      rw [abs_div, abs_of_pos hb_pos]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hab hmq_pos hb) (by norm_num)
    have h3 : 2 * (δ_log / m_q) ≤ ε / 16 := by
      rw [mul_div_assoc', div_le_iff₀ hmq_pos]; linarith
    linarith
  have hcore_diff : |(∑' y : ℕ, if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then poissonPmf u y * a_n y else 0) -
      (∑' y : ℕ, if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
        poissonPmf u y * (Real.log (gaussPdf ((B - (y : ℝ)) / Real.sqrt B)) -
          Real.log (q_μ ((B - (y : ℝ)) / Real.sqrt B))) else 0)| ≤ ε / 8 := by
    have hsum_lim : Summable (fun y : ℕ => if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
        poissonPmf u y * (Real.log (gaussPdf ((B - (y : ℝ)) / Real.sqrt B)) -
          Real.log (q_μ ((B - (y : ℝ)) / Real.sqrt B))) else 0) := by
      -- Only finitely many `y : ℕ` satisfy `|(B - y)/√B| ≤ T`!
      refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (B + T * Real.sqrt B) + 1)) fun y hy => ?_
      rw [Finset.mem_range, not_lt] at hy
      refine if_neg (not_le.mpr ?_)
      have h1 : B + T * Real.sqrt B < (y : ℝ) := by
        have h2 : (Nat.ceil (B + T * Real.sqrt B) : ℝ) < (y : ℝ) := by exact_mod_cast (show Nat.ceil (B + T * Real.sqrt B) < y by omega)
        exact (Nat.le_ceil _).trans_lt h2
      have h2 : T < ((y : ℝ) - B) / Real.sqrt B := by rw [lt_div_iff₀ hrtB_pos]; linarith
      exact h2.trans_le (by
        calc ((y : ℝ) - B) / Real.sqrt B = -((B - (y : ℝ)) / Real.sqrt B) := by ring
          _ ≤ |(B - (y : ℝ)) / Real.sqrt B| := neg_le_abs _)
    rw [← Summable.tsum_sub hsum_core hsum_lim]
    have h1 := norm_tsum_le_tsum_norm (hsum_core.sub hsum_lim).norm
    rw [Real.norm_eq_abs] at h1
    have h2 : ∑' y : ℕ, ‖(if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then poissonPmf u y * a_n y else 0) -
        (if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
          poissonPmf u y * (Real.log (gaussPdf ((B - (y : ℝ)) / Real.sqrt B)) -
            Real.log (q_μ ((B - (y : ℝ)) / Real.sqrt B))) else 0)‖ ≤
        ∑' y : ℕ, poissonPmf u y * (ε / 8) := by
      refine (hsum_core.sub hsum_lim).norm.tsum_le_tsum (fun y => ?_)
        ((poissonPmf_hasSum_one hu_pos.le).summable.mul_right (ε / 8))
      by_cases hy : |(B - (y : ℝ)) / Real.sqrt B| ≤ T
      · rw [if_pos hy, if_pos hy, ← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
        refine mul_le_mul_of_nonneg_left ?_ (poissonPmf_nonneg hu_pos.le y)
        set t_y : ℝ := (B - (y : ℝ)) / Real.sqrt B
        have hty_mem : t_y ∈ Icc (-T) T := abs_le.mp hy
        have hst_y := (hst0 hB_st0 (x := 0) (by simp) y hy).2
        simp only [zero_mul, sub_zero] at hst_y
        have hq_y := hq_n y hy
        have hlog1 := hlog_close (Real.sqrt B * poissonPmf B y) (gaussPdf t_y) (hφ_ge_mq t_y hty_mem) hst_y
        have hlog2 := hlog_close (peakScaledQ (opt (φ n)) y) (q_μ t_y) (hq_ge_mq t_y hty_mem) hq_y
        dsimp only [a_n]
        have hrew : (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ (opt (φ n)) y)) -
            (Real.log (gaussPdf t_y) - Real.log (q_μ t_y)) =
            (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (gaussPdf t_y)) -
            (Real.log (peakScaledQ (opt (φ n)) y) - Real.log (q_μ t_y)) := by ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith)
      · rw [if_neg hy, if_neg hy, sub_self, norm_zero]
        exact mul_nonneg (poissonPmf_nonneg hu_pos.le y) (by positivity)
    rw [tsum_mul_right, (poissonPmf_hasSum_one hu_pos.le).tsum_eq, one_mul] at h2
    exact h1.trans h2
  -- Piece D: Poisson Riemann sum `→ ∫_{-T}^T φ(t - x) * (log φ(t) - log q_μ(t)) dt` within `ε / 8`:
  have hpieceD := hriem hB_riem
  -- Combine all 5 pieces (`ε/8 + ε/8 + ε/8 + ε/8 + ε/8 = 5ε/8 < ε`)!
  rw [Real.dist_eq, hre_eq, hsplit_an]
  set S_core := ∑' y : ℕ, if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then poissonPmf u y * a_n y else 0
  set S_tail := ∑' y : ℕ, if T < |(B - (y : ℝ)) / Real.sqrt B| then poissonPmf u y * a_n y else 0
  set S_lim := ∑' y : ℕ, if |(B - (y : ℝ)) / Real.sqrt B| ≤ T then
    poissonPmf u y * (Real.log (gaussPdf ((B - (y : ℝ)) / Real.sqrt B)) -
      Real.log (q_μ ((B - (y : ℝ)) / Real.sqrt B))) else 0
  set I_T := ∫ t in Icc (-T) T, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t))
  set I_all := ∫ t : ℝ, gaussPdf (t - x) * (Real.log (gaussPdf t) - Real.log (q_μ t))
  have hdecomp : (u * Real.log (u / B) - u + B + (S_core + S_tail)) - (x ^ 2 / 2 + I_all) =
      ((u * Real.log (u / B) - u + B) - x ^ 2 / 2) + S_tail + (S_core - S_lim) + (S_lim - I_T) + (I_T - I_all) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le (((u * Real.log (u / B) - u + B) - x ^ 2 / 2) + S_tail + (S_core - S_lim) + (S_lim - I_T)) (I_T - I_all)
  have htri2 := abs_add_le (((u * Real.log (u / B) - u + B) - x ^ 2 / 2) + S_tail + (S_core - S_lim)) (S_lim - I_T)
  have htri3 := abs_add_le (((u * Real.log (u / B) - u + B) - x ^ 2 / 2) + S_tail) (S_core - S_lim)
  have htri4 := abs_add_le ((u * Real.log (u / B) - u + B) - x ^ 2 / 2) S_tail
  linarith

/-! ## 3. Constructing `HalfLineKKTSol` with `F(0) = 0` and `F(-1) > 1/2` -/

/-- Uniform Lipschitz bound on `x ↦ (peakAnalyticGap opt (x : ℂ)).re` on `[0, R]` for large `B`,
    via Cauchy's derivative estimate from `peakAnalyticGap_analytic_and_growth (γ := 1/2)`. -/
lemma peakAnalyticGap_real_lipschitz (R : ℝ) (hR : 0 ≤ R) :
    ∃ (L_R B₀ : ℝ), 0 < L_R ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : B₀ ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A),
        ∀ x₁ ∈ Icc (0 : ℝ) R, ∀ x₂ ∈ Icc (0 : ℝ) R,
          |(peakAnalyticGap opt (x₁ : ℂ)).re - (peakAnalyticGap opt (x₂ : ℂ)).re| ≤ L_R * |x₁ - x₂| := by
  obtain ⟨C_half, B₁, hCh_pos, hB1_16, hana_all⟩ :=
    peakAnalyticGap_analytic_and_growth (γ := 1 / 2) (by norm_num) (by norm_num)
  set B₀ : ℝ := max B₁ (16 * (R + 4) ^ 2)
  set L_R : ℝ := C_half * (1 + (R + 2) ^ 2) * Real.exp (2 * (R + 2) ^ 2)
  refine ⟨L_R, B₀, by dsimp [L_R]; positivity, le_trans hB1_16 (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA hB opt x₁ hx₁ x₂ hx₂
  set B : ℝ := A + lam₀
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hBR : 16 * (R + 4) ^ 2 ≤ B := (le_max_right _ _).trans hB
  have hB_pos : 0 < B := by linarith
  have hrtB_ge : 4 * (R + 4) ≤ Real.sqrt B := by
    have := Real.sqrt_le_sqrt hBR
    rwa [show 16 * (R + 4) ^ 2 = (4 * (R + 4)) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  obtain ⟨hana, hgrowth⟩ := hana_all hlam hA hB1 opt
  -- For any `x ∈ [0, R]`, `closedBall (x : ℂ) 1 ⊆ closedBall (-1 : ℂ) ((1/2) * √B)`,
  -- and on `closedBall (x : ℂ) 1`, `‖peakAnalyticGap opt z‖ ≤ L_R`!
  have hderiv_le : ∀ x ∈ Icc (0 : ℝ) R, ‖deriv (peakAnalyticGap opt) (x : ℂ)‖ ≤ L_R := by
    intro x hx
    have hsub : closedBall (x : ℂ) 1 ⊆ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz ⊢
      have htri : ‖z - (-1 : ℂ)‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (-1 : ℂ)‖ := by
        calc ‖z - (-1 : ℂ)‖ = ‖(z - (x : ℂ)) + ((x : ℂ) - (-1 : ℂ))‖ := by ring_nf
          _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (-1 : ℂ)‖ := norm_add_le _ _
      have hx1 : ‖(x : ℂ) - (-1 : ℂ)‖ = x + 1 := by
        rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hdiff : DiffContOnCl ℂ (peakAnalyticGap opt) (ball (x : ℂ) 1) :=
      ⟨(hana.mono (ball_subset_closedBall.trans hsub)).differentiableOn, by
        rw [closure_ball (x : ℂ) one_ne_zero]; exact (hana.mono hsub).continuousOn⟩
    have hbd_sph : ∀ z ∈ sphere (x : ℂ) 1, ‖peakAnalyticGap opt z‖ ≤ L_R := by
      intro z hz
      have hmem : z ∈ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) := hsub (sphere_subset_closedBall hz)
      have hg := hgrowth z hmem
      have hz_norm : ‖z‖ ≤ R + 2 := by
        have h1 : ‖z - (x : ℂ)‖ = 1 := mem_sphere_iff_norm.mp hz
        have h2 : ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := by
          simpa using norm_add_le (z - (x : ℂ)) (x : ℂ)
        rw [h1, Complex.norm_real, Real.norm_of_nonneg hx.1] at h2
        linarith [hx.2]
      set u : ℂ := (B : ℂ) - z * (Real.sqrt B : ℂ)
      have hu_re : B / 2 ≤ u.re := by
        have hzr : z.re ≤ R + 2 := (Complex.re_le_norm z).trans hz_norm
        have hu_re_eq : u.re = B - z.re * Real.sqrt B := by simp [u]
        rw [hu_re_eq]
        have h1 : z.re * Real.sqrt B ≤ (Real.sqrt B / 2) * Real.sqrt B :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg B)
        rw [div_mul_eq_mul_div, Real.mul_self_sqrt hB_pos.le] at h1
        linarith
      have hu_im : |u.im| ≤ (R + 2) * Real.sqrt B := by
        have hzi : |z.im| ≤ R + 2 := (Complex.abs_im_le_norm z).trans hz_norm
        have hu_im_eq : u.im = -(z.im * Real.sqrt B) := by simp [u]
        rw [hu_im_eq, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg B)]
        exact mul_le_mul_of_nonneg_right hzi (Real.sqrt_nonneg B)
      have hu_diff : ‖u‖ - u.re ≤ 2 * (R + 2) ^ 2 := by
        have hnorm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hmul : (‖u‖ - u.re) * (‖u‖ + u.re) = u.im ^ 2 := by nlinarith
        have hsum_ge : B ≤ ‖u‖ + u.re := by linarith [Complex.re_le_norm u]
        have him_sq : u.im ^ 2 ≤ (R + 2) ^ 2 * B := by
          have := pow_le_pow_left₀ (abs_nonneg u.im) hu_im 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hB_pos.le] at this
        have hdiff_nn : 0 ≤ ‖u‖ - u.re := sub_nonneg.mpr (Complex.re_le_norm u)
        nlinarith
      calc ‖peakAnalyticGap opt z‖
          ≤ C_half * (1 + ‖z‖ ^ 2) * Real.exp (‖u‖ - u.re) := hg
        _ ≤ C_half * (1 + (R + 2) ^ 2) * Real.exp (2 * (R + 2) ^ 2) := by
            gcongr
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdiff hbd_sph
    simpa only [div_one] using hcauchy
  -- Apply real MVT on `[0, R]` to `f(t) = (peakAnalyticGap opt (t : ℂ)).re`:
  let f : ℝ → ℝ := fun t => (peakAnalyticGap opt (t : ℂ)).re
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) R, HasDerivWithinAt f ((deriv (peakAnalyticGap opt) (t : ℂ)).re) (Icc 0 R) t := by
    intro t ht
    have hmem : (t : ℂ) ∈ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) := by
      rw [mem_closedBall_iff_norm, sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have hd : HasDerivAt (peakAnalyticGap opt) (deriv (peakAnalyticGap opt) (t : ℂ)) (t : ℂ) :=
      (hana (t : ℂ) hmem).differentiableAt.hasDerivAt
    have hd_real : HasDerivAt (fun s : ℝ => peakAnalyticGap opt (s : ℂ))
        (deriv (peakAnalyticGap opt) (t : ℂ)) t := by
      simpa using hd.comp_ofReal
    have hd_re : HasDerivAt f ((deriv (peakAnalyticGap opt) (t : ℂ)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_real
    exact hd_re.hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hderiv_le t ht))
    (convex_Icc 0 R) hx₂ hx₁
  simpa [f, Real.norm_eq_abs] using hmvt

set_option maxHeartbeats 1200000 in
/-- **Theorem 4 (Subsequence Extraction of a `HalfLineKKTSol` with `F(0) = 0` and `F(-1) > 1/2`):**
    Given any sequence `(lam₀ n, A n, opt n)` with `S_n = A_n / √(A_n + lam₀_n) → ∞`,
    there exist a strictly increasing subsequence `φ` and `μ_sol : HalfLineKKTSol` such that:
    1. `truncPeakMeasure (opt (φ n))` converges in the `e^{-x}`-tilted weak topology to `μ_sol.μ`;
    2. For every `x : ℝ`, `(peakAnalyticGap (opt (φ n)) (x : ℂ)).re → F_{μ_sol}(x)`;
    3. `F_{μ_sol}(0) = 0` and `F_{μ_sol}(-1) > 1 / 2`. -/
theorem extract_halfline_limit_subseq
    {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS_tend : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)) :
    ∃ (φ : ℕ → ℕ) (μ_sol : HalfLineKKTSol),
      StrictMono φ ∧
      (∀ f : ℝ →ᵇ ℝ,
        Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (φ n)))
          atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ_sol.μ))) ∧
      (∀ x : ℝ,
        Tendsto (fun n => (peakAnalyticGap (opt (φ n)) (x : ℂ)).re) atTop
          (nhds (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (μ_sol.q t)))) ∧
      (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - 0) * Real.log (μ_sol.q t) = 0) ∧
      ((1 / 2 : ℝ) < -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - (-1)) * Real.log (μ_sol.q t)) := by
  -- Note `A / √(A + lam₀) ≤ √(A + lam₀)`, so `A + lam₀ → ∞`!
  have hB_tend : Tendsto (fun n => A n + lam₀ n) atTop atTop := by
    rw [tendsto_atTop_atTop] at hS_tend ⊢
    intro M
    obtain ⟨N, hN⟩ := hS_tend (max (Real.sqrt (max M 0)) 1)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have hB_pos : 0 < A n + lam₀ n := by linarith [hA n, hlam n]
    have hS_le : A n / Real.sqrt (A n + lam₀ n) ≤ Real.sqrt (A n + lam₀ n) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos), Real.mul_self_sqrt hB_pos.le]
      linarith [hlam n]
    have hrt_ge : Real.sqrt (max M 0) ≤ Real.sqrt (A n + lam₀ n) :=
      (le_max_left _ _).trans (h1.trans hS_le)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_ge 2
    rw [Real.sq_sqrt (le_max_right M 0), Real.sq_sqrt hB_pos.le] at hsq
    exact (le_max_left M 0).trans hsq
  obtain ⟨φ, μ, hφ_mono, hsupp, hnonzero, hcell, htilted_fin, htilted_exp, htend_bcf⟩ :=
    extract_tilted_subseq hlam hA hB_tend opt
  let q_μ : ℝ → ℝ := fun t => ∫ z, gaussPdf (t - z) ∂μ
  obtain ⟨hq_cont, hq_pos⟩ := gaussConv_continuous_and_pos (by positivity : (0 : ℝ) < 9 * Real.exp 1)
    hsupp hnonzero hcell
  let F_μ : ℝ → ℝ := fun x => -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (q_μ t)
  have hF_tend : ∀ x : ℝ, Tendsto (fun n => (peakAnalyticGap (opt (φ n)) (x : ℂ)).re) atTop (nhds (F_μ x)) :=
    fun x => peakAnalyticGap_tendsto_pointwise hlam hA hB_tend opt hφ_mono hsupp hnonzero hcell htend_bcf x
  have hSφ_tend : Tendsto (fun n => A (φ n) / Real.sqrt (A (φ n) + lam₀ (φ n))) atTop atTop :=
    hS_tend.comp hφ_mono.tendsto_atTop
  have hBφ_tend : Tendsto (fun n => A (φ n) + lam₀ (φ n)) atTop atTop :=
    hB_tend.comp hφ_mono.tendsto_atTop
  -- 1. `F_μ x ≤ 0` for all `x ≥ 0`:
  have hkkt_le : ∀ x : ℝ, 0 ≤ x → F_μ x ≤ 0 := by
    intro x hx
    refine le_of_tendsto (hF_tend x) ?_
    filter_upwards [hSφ_tend.eventually (eventually_gt_atTop x)] with n hn
    set B := A (φ n) + lam₀ (φ n)
    have hB_pos : 0 < B := by linarith [hA (φ n), hlam (φ n)]
    have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have hx_lt_A : x * Real.sqrt B < A (φ n) := (lt_div_iff₀ hrtB_pos).mp hn
    have hre := peakAnalyticGap_real_eq (hlam (φ n)) (hA (φ n)) (opt (φ n)) hx (by linarith [hlam (φ n)])
    rw [hre, Complex.ofReal_re]
    have hk := (opt (φ n)).kkt_le (A (φ n) - x * Real.sqrt B) (by linarith) (by nlinarith)
    have heq : B - x * Real.sqrt B = (A (φ n) - x * Real.sqrt B) + lam₀ (φ n) := by dsimp [B]; ring
    rw [heq]; unfold ShamaiOptimizer.optQ; linarith
  -- 2. `F_μ 0 = 0` (since `opt.endpoints.2` gives `A ∈ supp`, so `peakAnalyticGap opt 0 = 0` for all `n`!):
  have hF0 : F_μ 0 = 0 := by
    have hzero : ∀ n, (peakAnalyticGap (opt (φ n)) (0 : ℂ)).re = 0 := by
      intro n
      have hre := peakAnalyticGap_real_eq (hlam (φ n)) (hA (φ n)) (opt (φ n)) le_rfl
        (by rw [zero_mul]; linarith [hA (φ n), hlam (φ n)])
      rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero] at hre
      rw [hre, Complex.ofReal_re, zero_mul, sub_zero]
      obtain ⟨i, hi⟩ := (opt (φ n)).endpoints.2
      have hk := (opt (φ n)).kkt_eq i
      rw [hi] at hk
      unfold ShamaiOptimizer.optQ; linarith
    exact tendsto_nhds_unique (hF_tend 0) (by
      have h1 : (fun n => (peakAnalyticGap (opt (φ n)) ((0 : ℝ) : ℂ)).re) = fun _ => (0 : ℝ) := by
        ext n; rw [Complex.ofReal_zero]; exact hzero n
      rw [h1]; exact tendsto_const_nhds)
  -- 3. `F_μ` is continuous on `ℝ` (by dominated convergence from `gaussConv_log_quad_bound`):
  have hF_cont : Continuous F_μ := by
    obtain ⟨C_q, _, hCq_bd⟩ := gaussConv_log_quad_bound (by positivity : (0 : ℝ) < 9 * Real.exp 1)
      hsupp hnonzero hcell
    refine continuous_const.sub ?_
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated
      (bound := fun t : ℝ => C_q * Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (t - x₀) ^ 2) * (1 + t ^ 2))
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        ((continuous_gaussPdf.comp (continuous_id.sub continuous_const)).mul
          (hq_cont.log fun t => (hq_pos t).ne')).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos _)]
      have hdist : |x - x₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hx
      have hsq1 : (x - x₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - x₀)]
      have htri : (t - x₀) ^ 2 ≤ 2 * (t - x) ^ 2 + 2 * (x - x₀) ^ 2 := by
        nlinarith [sq_nonneg ((t - x) - (x - x₀))]
      have hφ : gaussPdf (t - x) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * (t - x₀) ^ 2) := by
        refine (gaussPdf_le_exp (t - x)).trans ?_
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h1 := mul_le_mul hφ (hCq_bd t) (abs_nonneg _) (by positivity)
      linarith
    · -- `t ↦ exp(-(1/4) (t - x₀)^2) * (1 + t^2)` is integrable:
      have hint_base : Integrable (fun t : ℝ => Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2)) volume := by
        have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)
        exact h.comp_sub_right x₀
      refine (hint_base.const_mul (C_q * Real.exp (1 / 2) * (1 + 2 * x₀ ^ 2 + 16))).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have ht2 : 1 + t ^ 2 ≤ (1 + 2 * x₀ ^ 2) + 2 * (t - x₀) ^ 2 := by
        nlinarith [sq_nonneg ((t - x₀) - x₀)]
      have hexp8 : (t - x₀) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) ≤ 8 := by
        have h1 : (1 / 8 : ℝ) * (t - x₀) ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * (t - x₀) ^ 2) := by
          linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * (t - x₀) ^ 2)]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(1 / 8 : ℝ) * (t - x₀) ^ 2)).le
        rw [← Real.exp_add, show -(1 / 8 : ℝ) * (t - x₀) ^ 2 + (1 / 8 : ℝ) * (t - x₀) ^ 2 = 0 by ring,
          Real.exp_zero] at h2
        linarith
      have hsplit : Real.exp (-(1 / 4 : ℝ) * (t - x₀) ^ 2) =
          Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) * Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hle1 : Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t - x₀)])
      have hprod : Real.exp (-(1 / 4 : ℝ) * (t - x₀) ^ 2) * (1 + t ^ 2) ≤
          (1 + 2 * x₀ ^ 2 + 16) * Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) := by
        rw [hsplit]
        have h1 : Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) * (1 + t ^ 2) ≤
            (1 + 2 * x₀ ^ 2 + 16) := by
          have ha : Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) * (1 + t ^ 2) ≤
              Real.exp (-(1 / 8 : ℝ) * (t - x₀) ^ 2) * ((1 + 2 * x₀ ^ 2) + 2 * (t - x₀) ^ 2) :=
            mul_le_mul_of_nonneg_left ht2 (Real.exp_pos _).le
          nlinarith [hle1, hexp8, sq_nonneg x₀]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(1 / 8 : ℝ) * (t - x₀) ^ 2)).le
        linarith
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C_q * Real.exp (1 / 2))
      linarith
    · exact Eventually.of_forall fun t =>
        ((continuous_gaussPdf.comp (continuous_const.sub continuous_id)).mul continuous_const).continuousAt
  -- 4. `∀ᵐ x ∂μ, F_μ x = 0`:
  -- Show `∫ x, tentFn 0 R 1 x * (-F_μ x) ∂μ = 0` for every `R : ℕ`, using uniform convergence on `[0, R + 1]`!
  have hkkt_ae : ∀ᵐ x ∂μ, F_μ x = 0 := by
    have hzero_on_Icc : ∀ R : ℕ, ∀ᵐ x ∂(μ.restrict (Icc (0 : ℝ) (R : ℝ))), F_μ x = 0 := by
      intro R
      -- Compactly supported BCF `g(x) = tentFn 0 R 1 x * (-F_μ x) * exp x`:
      obtain ⟨M_F, hMF⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := (R : ℝ) + 1) |>.exists_bound_of_continuousOn
        hF_cont.continuousOn
      set MF : ℝ := max M_F 1
      have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let gBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun x => tentFn 0 (R : ℝ) 1 x * (-F_μ x) * Real.exp x,
          ((continuous_tentFn _ _ _).mul hF_cont.neg).mul Real.continuous_exp⟩
        (2 * MF * Real.exp ((R : ℝ) + 1))
        (fun x y => by
          have hbd : ∀ z : ℝ, |tentFn 0 (R : ℝ) 1 z * (-F_μ z) * Real.exp z| ≤
              MF * Real.exp ((R : ℝ) + 1) := by
            intro z
            by_cases hz : z ∈ Ioo (0 - 1 : ℝ) ((R : ℝ) + 1)
            · rw [abs_mul, abs_mul, abs_of_nonneg (tentFn_nonneg _ _ _ z), abs_neg,
                abs_of_pos (Real.exp_pos z)]
              have hz_Icc : z ∈ Icc (-1 : ℝ) ((R : ℝ) + 1) := ⟨by linarith [hz.1], hz.2.le⟩
              have hFz : |F_μ z| ≤ MF := (Real.norm_eq_abs _ ▸ hMF z hz_Icc).trans (le_max_left _ _)
              have h1 : tentFn 0 (R : ℝ) 1 z * |F_μ z| ≤ MF :=
                (mul_le_mul (tentFn_le_one _ _ _ z) hFz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              exact mul_le_mul h1 (Real.exp_le_exp.mpr hz.2.le) (Real.exp_pos _).le hMF_pos.le
            · rw [tentFn_eq_zero_of_notMem zero_lt_one hz, zero_mul, zero_mul, abs_zero]
              positivity
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y]))
      have htend_g := htend_bcf gBCF
      have hsimp_g : ∀ x : ℝ, gBCF x * Real.exp (-x) = tentFn 0 (R : ℝ) 1 x * (-F_μ x) := by
        intro x; change tentFn 0 (R : ℝ) 1 x * (-F_μ x) * Real.exp x * Real.exp (-x) = _
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      simp_rw [hsimp_g] at htend_g
      -- Show `∫ x, tentFn 0 R 1 x * (-F_μ x) ∂truncPeakMeasure (opt (φ n)) → 0`:
      have hzero_tend : Tendsto (fun n => ∫ x, tentFn 0 (R : ℝ) 1 x * (-F_μ x) ∂truncPeakMeasure (opt (φ n)))
          atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨L_R, B_lip, hLR_pos, _, hlip⟩ := peakAnalyticGap_real_lipschitz ((R : ℝ) + 1) (by positivity)
        -- Uniform continuity of `F_μ` on `[0, R + 1]`:
        have huc := isCompact_Icc (a := (0 : ℝ)) (b := (R : ℝ) + 1) |>.uniformContinuousOn_of_continuous hF_cont.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        set M_mass : ℝ := ((R : ℝ) + 2) * (3 * Real.exp 1)
        have hMm_pos : 0 < M_mass := by positivity
        set η : ℝ := ε / (6 * M_mass)
        have hη_pos : 0 < η := by positivity
        obtain ⟨δ_F, hδF_pos, hδF⟩ := huc η hη_pos
        set δ : ℝ := min δ_F (η / L_R)
        have hδ_pos : 0 < δ := by positivity
        -- Finite grid covering `[0, R + 1]` with mesh `δ`:
        set K_g : ℕ := Nat.ceil (((R : ℝ) + 1) / δ) + 1
        let gPt : Fin K_g → ℝ := fun k => min (((k : ℕ) : ℝ) * δ) ((R : ℝ) + 1)
        have hgPt_ev : ∀ᶠ n in atTop, ∀ k : Fin K_g,
            |(peakAnalyticGap (opt (φ n)) ((gPt k : ℝ) : ℂ)).re - F_μ (gPt k)| ≤ η := by
          rw [eventually_all]
          intro k
          obtain ⟨N_k, hNk⟩ := (Metric.tendsto_atTop.mp (hF_tend (gPt k))) η hη_pos
          filter_upwards [eventually_ge_atTop N_k] with n hn
          exact (Real.dist_eq _ _ ▸ hNk n hn).le
        have hev_n : ∀ᶠ n in atTop,
            (∀ k : Fin K_g, |(peakAnalyticGap (opt (φ n)) ((gPt k : ℝ) : ℂ)).re - F_μ (gPt k)| ≤ η) ∧
            max B_lip (16 * ((R : ℝ) + 4) ^ 2) ≤ A (φ n) + lam₀ (φ n) :=
          hgPt_ev.and (hBφ_tend.eventually (eventually_ge_atTop _))
        rw [Filter.eventually_atTop] at hev_n
        obtain ⟨N₀, hN₀⟩ := hev_n
        refine ⟨N₀, fun n hn => ?_⟩
        obtain ⟨hgrid_n, hB_ge⟩ := hN₀ n hn
        set B := A (φ n) + lam₀ (φ n)
        have hB_lip : B_lip ≤ B := (le_max_left _ _).trans hB_ge
        have hB_R : 16 * ((R : ℝ) + 4) ^ 2 ≤ B := (le_max_right _ _).trans hB_ge
        have hB_pos : 0 < B := by linarith
        have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
        have hrtB_ge : 4 * ((R : ℝ) + 4) ≤ Real.sqrt B := by
          have := Real.sqrt_le_sqrt hB_R
          rwa [show 16 * ((R : ℝ) + 4) ^ 2 = (4 * ((R : ℝ) + 4)) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
        -- Uniform bound `|(peakAnalyticGap (opt (φ n)) x).re - F_μ x| ≤ 3 η` for all `x ∈ [0, R + 1]`!
        have hunif_R : ∀ x ∈ Icc (0 : ℝ) ((R : ℝ) + 1),
            |(peakAnalyticGap (opt (φ n)) (x : ℂ)).re - F_μ x| ≤ 3 * η := by
          intro x hx
          set k_nat : ℕ := Nat.floor (x / δ)
          have hk_lt : k_nat < K_g := by
            have h1 : x / δ ≤ ((R : ℝ) + 1) / δ := div_le_div_of_nonneg_right hx.2 hδ_pos.le
            have h2 : k_nat ≤ Nat.ceil (((R : ℝ) + 1) / δ) := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
            dsimp [K_g]; omega
          let k₀ : Fin K_g := ⟨k_nat, hk_lt⟩
          have hgPt_mem : gPt k₀ ∈ Icc (0 : ℝ) ((R : ℝ) + 1) :=
            ⟨le_min (by positivity) (by positivity), min_le_right _ _⟩
          have hdist_x : |x - gPt k₀| < δ := by
            have hfl1 : (k_nat : ℝ) * δ ≤ x := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hx.1 hδ_pos.le))
            have hfl2 : x < ((k_nat : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (x / δ))
            dsimp [gPt, k₀]
            rw [min_eq_left (hfl1.trans hx.2), abs_of_nonneg (by linarith)]
            linarith
          have h1 := hlip (hlam (φ n)) (hA (φ n)) hB_lip (opt (φ n)) x hx (gPt k₀) hgPt_mem
          have h1' : |(peakAnalyticGap (opt (φ n)) (x : ℂ)).re -
              (peakAnalyticGap (opt (φ n)) ((gPt k₀ : ℝ) : ℂ)).re| ≤ η := by
            have hle : L_R * |x - gPt k₀| ≤ L_R * (η / L_R) :=
              mul_le_mul_of_nonneg_left (hdist_x.le.trans (min_le_right _ _)) hLR_pos.le
            rw [mul_div_cancel₀ _ hLR_pos.ne'] at hle
            exact h1.trans hle
          have h2 : |F_μ x - F_μ (gPt k₀)| ≤ η := by
            have hd : dist x (gPt k₀) < δ_F := (Real.dist_eq _ _).symm ▸ (hdist_x.trans_le (min_le_left _ _))
            exact (Real.dist_eq _ _ ▸ hδF x hx (gPt k₀) hgPt_mem hd).le
          have h3 := hgrid_n k₀
          have htri1 := abs_sub_le (peakAnalyticGap (opt (φ n)) (x : ℂ)).re
            (peakAnalyticGap (opt (φ n)) ((gPt k₀ : ℝ) : ℂ)).re (F_μ x)
          have htri2 := abs_sub_le (peakAnalyticGap (opt (φ n)) ((gPt k₀ : ℝ) : ℂ)).re
            (F_μ (gPt k₀)) (F_μ x)
          rw [abs_sub_comm (F_μ (gPt k₀)) (F_μ x)] at htri2
          linarith
        -- Evaluate the integral on `truncPeakMeasure (opt (φ n))` as a finite sum over atoms!
        set optn := opt (φ n)
        set N_tr : ℕ := Nat.floor (Real.sqrt B / 2)
        have hNtr_ge : (R : ℝ) + 1 ≤ (N_tr : ℝ) := by
          have : Real.sqrt B / 2 - 1 < (N_tr : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt B / 2)]
          linarith
        -- Bound `|∫ tentFn * (-F_μ) ∂truncPeakMeasure| ≤ 3 η * truncPeakMeasure [0, R + 1] ≤ 3 η * M_mass = ε / 2 < ε`!
        let S_R : Set ℝ := ⋃ j ∈ Finset.range (R + 1), Ico (j : ℝ) ((j : ℝ) + 1)
        have hSR_meas : MeasurableSet S_R := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
        have hSR_le : truncPeakMeasure optn S_R ≤ ENNReal.ofReal M_mass := by
          calc truncPeakMeasure optn S_R
              ≤ ∑ j ∈ Finset.range (R + 1), truncPeakMeasure optn (Ico (j : ℝ) ((j : ℝ) + 1)) :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ _j ∈ Finset.range (R + 1), ENNReal.ofReal (3 * Real.exp 1) :=
                Finset.sum_le_sum fun j _ => truncPeakMeasure_Ico_le (hlam (φ n)) (hA (φ n)) (by linarith) optn j
            _ = ENNReal.ofReal (((R + 1 : ℕ) : ℝ) * (3 * Real.exp 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            _ ≤ ENNReal.ofReal M_mass := ENNReal.ofReal_le_ofReal (by dsimp [M_mass]; push_cast; nlinarith [Real.exp_pos 1])
        have hSR_fin : truncPeakMeasure optn S_R ≠ ⊤ := (hSR_le.trans_lt ENNReal.ofReal_lt_top).ne
        -- Every atom of `truncPeakMeasure optn` in `S_R` has `peakAnalyticGap optn x = 0`, so `|-F_μ x| ≤ 3 η`!
        have hae_atoms : ∀ᵐ x ∂truncPeakMeasure optn,
            |tentFn 0 (R : ℝ) 1 x * (-F_μ x)| ≤ S_R.indicator (fun _ => 3 * η) x := by
          -- `truncPeakMeasure optn` is supported on `{peakCoord B (optn.pts i + lam₀ (φ n)) | i}`:
          let A_set : Set ℝ := ⋃ i : Fin optn.k, {peakCoord B (optn.pts i + lam₀ (φ n))}
          have hA_compl : truncPeakMeasure optn A_setᶜ = 0 := by
            unfold truncPeakMeasure peakMeasure
            rw [Measure.restrict_apply (MeasurableSet.iUnion fun _ => measurableSet_singleton _).compl]
            have hsum0 : ∀ s : Finset (Fin optn.k),
                (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats (lam₀ (φ n)) (A (φ n)) (A (φ n))) * optn.w.pmf i) •
                  Measure.dirac (peakCoord B (optn.pts i + lam₀ (φ n))))
                  (A_setᶜ ∩ Ico (0 : ℝ) (N_tr : ℝ)) = 0 := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero,
                  Measure.smul_apply, smul_eq_mul,
                  Measure.dirac_apply' _ ((MeasurableSet.iUnion fun _ => measurableSet_singleton _).compl.inter measurableSet_Ico),
                  Set.indicator_of_notMem (s := A_setᶜ ∩ Ico (0 : ℝ) (N_tr : ℝ)) (fun h => h.1 (mem_iUnion.mpr ⟨a, rfl⟩)), mul_zero]
            exact hsum0 Finset.univ
          have hae_A : ∀ᵐ x ∂truncPeakMeasure optn, x ∈ A_set := by
            rw [ae_iff]; convert hA_compl using 2
          filter_upwards [hae_A] with x hxA
          obtain ⟨i, rfl⟩ := mem_iUnion.mp hxA
          change |tentFn 0 (R : ℝ) 1 (peakCoord B (optn.pts i + lam₀ (φ n))) *
            (-F_μ (peakCoord B (optn.pts i + lam₀ (φ n))))| ≤ _
          set xi := peakCoord B (optn.pts i + lam₀ (φ n))
          have hxi_nn : 0 ≤ xi := div_nonneg (by dsimp [B]; linarith [(optn.pts_mem i).2]) hrtB_pos.le
          by_cases hxi_S : xi ∈ S_R
          · rw [Set.indicator_of_mem hxi_S]
            have hxi_le : xi ≤ (R : ℝ) + 1 := by
              obtain ⟨j, hj, hmem⟩ := by
                dsimp [S_R] at hxi_S; simpa only [mem_iUnion, Finset.mem_range] using hxi_S
              have : (j : ℝ) + 1 ≤ (R : ℝ) + 1 := by exact_mod_cast hj
              linarith [hmem.2]
            have hgap0 : (peakAnalyticGap optn (xi : ℂ)).re = 0 := by
              have hltB : xi * Real.sqrt B < B := by
                have h1 : ((R : ℝ) + 1) * Real.sqrt B < B := by
                  have : ((R : ℝ) + 1) * Real.sqrt B < Real.sqrt B * Real.sqrt B :=
                    mul_lt_mul_of_pos_right (by linarith) hrtB_pos
                  rwa [Real.mul_self_sqrt hB_pos.le] at this
                nlinarith
              have hre := peakAnalyticGap_real_eq (hlam (φ n)) (hA (φ n)) optn hxi_nn hltB
              rw [hre, Complex.ofReal_re]
              have hu_eq : B - xi * Real.sqrt B = optn.pts i + lam₀ (φ n) := by
                dsimp [xi, peakCoord]; field_simp [hrtB_pos.ne']; ring
              rw [hu_eq]; unfold ShamaiOptimizer.optQ; linarith [optn.kkt_eq i]
            have hFxi : |-F_μ xi| ≤ 3 * η := by
              have h1 := hunif_R xi ⟨hxi_nn, hxi_le⟩
              rw [hgap0, zero_sub] at h1; exact h1
            rw [abs_mul, abs_of_nonneg (tentFn_nonneg _ _ _ xi)]
            exact (mul_le_mul (tentFn_le_one _ _ _ xi) hFxi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          · rw [Set.indicator_of_notMem hxi_S]
            have hnot : xi ∉ Ioo (0 - 1 : ℝ) ((R : ℝ) + 1) := by
              intro hmem; apply hxi_S; dsimp [S_R]; simp only [mem_iUnion, Finset.mem_range]
              refine ⟨Nat.floor xi, ?_, Nat.floor_le hxi_nn, Nat.lt_floor_add_one xi⟩
              have : (Nat.floor xi : ℝ) < (R : ℝ) + 1 := (Nat.floor_le hxi_nn).trans_lt hmem.2
              exact_mod_cast this
            rw [tentFn_eq_zero_of_notMem zero_lt_one hnot, zero_mul, abs_zero]
        have hint_ind : Integrable (S_R.indicator (fun _ => 3 * η)) (truncPeakMeasure optn) :=
          (integrableOn_const (hs := hSR_fin)).integrable_indicator hSR_meas
        have hint_lhs : Integrable (fun x => tentFn 0 (R : ℝ) 1 x * (-F_μ x)) (truncPeakMeasure optn) :=
          hint_ind.mono' ((continuous_tentFn _ _ _).mul hF_cont.neg).aestronglyMeasurable
            (by filter_upwards [hae_atoms] with x hx; rwa [Real.norm_eq_abs])
        rw [Real.dist_eq, sub_zero]
        calc |∫ x, tentFn 0 (R : ℝ) 1 x * (-F_μ x) ∂truncPeakMeasure optn|
            ≤ ∫ x, |tentFn 0 (R : ℝ) 1 x * (-F_μ x)| ∂truncPeakMeasure optn := abs_integral_le_integral_abs
          _ ≤ ∫ x, S_R.indicator (fun _ => 3 * η) x ∂truncPeakMeasure optn :=
              integral_mono_ae hint_lhs.abs hint_ind hae_atoms
          _ = (truncPeakMeasure optn S_R).toReal * (3 * η) := by
              rw [integral_indicator hSR_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ M_mass * (3 * η) :=
              mul_le_mul_of_nonneg_right
                ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hSR_le).trans_eq (ENNReal.toReal_ofReal hMm_pos.le))
                (by positivity)
          _ = ε / 2 := by dsimp [η]; field_simp [hMm_pos.ne']; ring
          _ < ε := half_lt_self hε
      -- Conclude `∫ x, tentFn 0 R 1 x * (-F_μ x) ∂μ = 0`:
      have hlim0 : ∫ x, tentFn 0 (R : ℝ) 1 x * (-F_μ x) ∂μ = 0 :=
        tendsto_nhds_unique htend_g hzero_tend
      have hae_nn_μ : ∀ᵐ x ∂μ, 0 ≤ x := by
        rw [ae_iff]; convert hsupp using 2; ext x; simp
      have hnonneg_ae : ∀ᵐ x ∂μ, 0 ≤ tentFn 0 (R : ℝ) 1 x * (-F_μ x) := by
        filter_upwards [hae_nn_μ] with x hx
        exact mul_nonneg (tentFn_nonneg _ _ _ x) (by linarith [hkkt_le x hx])
      have hint_g_μ : Integrable (fun x => tentFn 0 (R : ℝ) 1 x * (-F_μ x)) μ := by
        have hfin_I : μ (Ico (-1 : ℝ) ((R : ℝ) + 1)) < ⊤ := by
          have hsub : Ico (-1 : ℝ) ((R : ℝ) + 1) ⊆ Iio 0 ∪ ⋃ j ∈ Finset.range (R + 1), Ico (j : ℝ) ((j : ℝ) + 1) := by
            intro x hx
            by_cases hx0 : x < 0
            · exact Or.inl hx0
            · right; simp only [mem_iUnion, Finset.mem_range]
              have hnn : 0 ≤ x := not_lt.mp hx0
              refine ⟨Nat.floor x, ?_, Nat.floor_le hnn, Nat.lt_floor_add_one x⟩
              have : (Nat.floor x : ℝ) < (R : ℝ) + 1 := (Nat.floor_le hnn).trans_lt hx.2
              exact_mod_cast this
          calc μ (Ico (-1 : ℝ) ((R : ℝ) + 1))
              ≤ μ (Iio 0) + ∑ j ∈ Finset.range (R + 1), μ (Ico (j : ℝ) ((j : ℝ) + 1)) :=
                (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
            _ ≤ 0 + ∑ _j ∈ Finset.range (R + 1), ENNReal.ofReal (9 * Real.exp 1) := by
                rw [hsupp]; exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hcell j)
            _ < ⊤ := by
                rw [zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
        refine ((integrableOn_const (C := MF) (hs := hfin_I.ne)).integrable_indicator measurableSet_Ico).mono'
          ((continuous_tentFn _ _ _).mul hF_cont.neg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ Ioo (0 - 1 : ℝ) ((R : ℝ) + 1)
        · rw [Set.indicator_of_mem (show x ∈ Ico (-1 : ℝ) ((R : ℝ) + 1) from ⟨by linarith [hx.1], hx.2⟩),
            abs_mul, abs_of_nonneg (tentFn_nonneg _ _ _ x), abs_neg]
          have hFz : |F_μ x| ≤ MF := (Real.norm_eq_abs _ ▸ hMF x ⟨by linarith [hx.1], hx.2.le⟩).trans (le_max_left _ _)
          exact (mul_le_mul (tentFn_le_one _ _ _ x) hFz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [tentFn_eq_zero_of_notMem zero_lt_one hx, zero_mul, abs_zero]
          by_cases hx2 : x ∈ Ico (-1 : ℝ) ((R : ℝ) + 1)
          · rw [Set.indicator_of_mem hx2]; exact hMF_pos.le
          · rw [Set.indicator_of_notMem hx2]
      have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae hint_g_μ).mp hlim0
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hzero_ae] with x hx hxI
      have h1 := hx
      rw [tentFn_eq_one_of_mem zero_lt_one hxI, one_mul] at h1
      change -F_μ x = 0 at h1
      linarith
    -- Take countable union over `R : ℕ`:
    have hall : ∀ᵐ x ∂μ, ∀ R : ℕ, x ∈ Icc (0 : ℝ) (R : ℝ) → F_μ x = 0 := by
      rw [ae_all_iff]
      intro R
      exact (ae_restrict_iff' measurableSet_Icc).mp (hzero_on_Icc R)
    have hae_nn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert hsupp using 2; ext x; simp
    filter_upwards [hae_nn, hall] with x hx hR
    obtain ⟨R, hRx⟩ := exists_nat_ge x
    exact hR R ⟨hx, hRx⟩
  -- 5. Assemble `μ_sol : HalfLineKKTSol`:
  let μ_sol : HalfLineKKTSol :=
    { μ := μ
      supp_nonneg := hsupp
      nonzero := hnonzero
      cell_bound := ⟨9 * Real.exp 1, by positivity, hcell⟩
      q := q_μ
      q_eq := fun _ => rfl
      q_pos := hq_pos
      q_cont := hq_cont
      kkt_le := hkkt_le
      kkt_ae_eq := hkkt_ae
      tilted_finite := htilted_fin
      tilted_exp_moments := htilted_exp }
  -- 6. Prove `F_μ (-1) > 1 / 2` via `halfline_F_neg_one_gt_half`!
  have hF_neg1 : (1 / 2 : ℝ) < F_μ (-1) := by
    let M : ℝ → ℝ := fun t => q_μ t / gaussPdf t
    have hM_pos : ∀ t, 0 < M t := fun t => div_pos (hq_pos t) (gaussPdf_pos t)
    -- Show `μ (Ioi 0) ≠ 0` (otherwise `μ` is concentrated at `{0}`, making `F_μ(x) = x^2/2 - log m₀ → +∞`!):
    have hIoi_ne : μ (Ioi 0) ≠ 0 := by
      intro h0
      have hμ_sing : μ {0} ≠ 0 := by
        intro hsing
        have hIci : μ (Ici 0) = 0 := by
          rw [show Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Ioi 0 by ext x; simp [le_iff_eq_or_lt, eq_comm]]
          exact measure_union_null hsing h0
        exact hnonzero (by rw [← Iio_union_Ici (a := (0 : ℝ))]; exact measure_union_null hsupp hIci)
      have hμ_fin0 : μ {0} < ⊤ :=
        (measure_mono (show ({0} : Set ℝ) ⊆ Ico ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1) by
          intro x hx; rw [mem_singleton_iff.mp hx]; norm_num)).trans_lt
          ((hcell 0).trans_lt ENNReal.ofReal_lt_top)
      set m₀ : ℝ := (μ {0}).toReal
      have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hμ_sing hμ_fin0.ne
      have hae0 : ∀ᵐ z ∂μ, z = 0 := by
        rw [ae_iff]
        have hcompl : {z : ℝ | ¬ z = 0} = Iio 0 ∪ Ioi 0 := by
          ext z; simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi]; exact ne_iff_lt_or_gt
        rw [hcompl]; exact measure_union_null hsupp h0
      have hq_dirac : ∀ t : ℝ, q_μ t = m₀ * gaussPdf t := by
        intro t
        dsimp [q_μ]
        have h1 : ∫ z, gaussPdf (t - z) ∂μ = ∫ _z, gaussPdf t ∂μ :=
          integral_congr_ae (by filter_upwards [hae0] with z hz; rw [hz, sub_zero])
        rw [h1, integral_const, smul_eq_mul, Measure.real_def]
        have huniv : μ univ = μ {0} := by
          have h1 : (univ : Set ℝ) = ({0} : Set ℝ) ∪ (Iio 0 ∪ Ioi 0) := by
            ext z; simp only [mem_univ, mem_union, mem_singleton_iff, mem_Iio, mem_Ioi, true_iff]
            rcases lt_trichotomy z 0 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          refine le_antisymm ?_ (measure_mono (subset_univ _))
          calc μ univ = μ (({0} : Set ℝ) ∪ (Iio 0 ∪ Ioi 0)) := by rw [h1]
            _ ≤ μ {0} + μ (Iio 0 ∪ Ioi 0) := measure_union_le _ _
            _ = μ {0} := by rw [measure_union_null hsupp h0, add_zero]
        rw [huniv]
      -- Then `F_μ(x) = x^2 / 2 - log m₀` for all `x ≥ 0`, contradicting `F_μ(x) ≤ 0` for large `x`!
      have hF_exact : ∀ x : ℝ, F_μ x = x ^ 2 / 2 - Real.log m₀ := by
        intro x; dsimp [F_μ]
        have hlog : ∀ t : ℝ, Real.log (q_μ t) = Real.log m₀ + (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
          intro t; rw [hq_dirac t, Real.log_mul hm₀_pos.ne' (gaussPdf_pos t).ne']
          unfold gaussPdf
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
          ring
        simp_rw [hlog, mul_add]
        have h1 : Integrable (fun t : ℝ => gaussPdf (t - x) * Real.log m₀) volume :=
          (integrable_gaussPdf_shift x).mul_const _
        have h2 : Integrable (fun t : ℝ => gaussPdf (t - x) * (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) volume :=
          integrable_gaussPdf_mul_quad x (1 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|) (by positivity)
            (by fun_prop) (fun t => by
              have htri := abs_sub (-(t ^ 2) / 2) ((1 / 2 : ℝ) * Real.log (2 * Real.pi))
              rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
              nlinarith [sq_nonneg t, abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi))])
        rw [integral_add h1 h2, integral_mul_const,
          MeasureTheory.integral_sub_right_eq_self gaussPdf x, integral_gaussPdf_eq_one, one_mul,
          integral_gaussPdf_mul_neg_half_sq x]
        ring
      set x_big : ℝ := Real.sqrt (2 * (|Real.log m₀| + 1)) + 1
      have h1 := hkkt_le x_big (by positivity)
      rw [hF_exact x_big] at h1
      have h2 : 2 * (|Real.log m₀| + 1) ≤ x_big ^ 2 := by
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (2 * (|Real.log m₀| + 1)) ≤ x_big by dsimp [x_big]; linarith) 2
        rwa [Real.sq_sqrt (by positivity)] at h3
      linarith [le_abs_self (Real.log m₀)]
    -- Since `μ (Ioi 0) ≠ 0`, `M(t) = ∫ z, exp(t z - z^2 / 2) ∂μ` is strictly increasing!
    have hM_eq : ∀ t : ℝ, M t = ∫ z, Real.exp (t * z - z ^ 2 / 2) ∂μ := by
      intro t; dsimp [M, q_μ]
      rw [div_eq_iff (gaussPdf_pos t).ne', mul_comm, ← integral_const_mul]
      congr 1; ext z; unfold gaussPdf
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hM_mono : StrictMono M := by
      intro t₁ t₂ hlt
      rw [hM_eq t₁, hM_eq t₂]
      have hint_exp : ∀ t : ℝ, Integrable (fun z : ℝ => Real.exp (t * z - z ^ 2 / 2)) μ := by
        intro t
        have h1 := htilted_exp (|t| + 1) (by positivity)
        have h2 : Integrable (fun z : ℝ => Real.exp (t * z))
            (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)))) :=
          h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun z => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            apply Real.exp_le_exp.mpr
            have : t * z ≤ |t| * |z| := by rw [← abs_mul]; exact le_abs_self _
            nlinarith [abs_nonneg z])
        have h3 := (integrable_withDensity_iff_integrable_smul₀'
          (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)))).aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h2
        refine h3.congr (Eventually.of_forall fun z => ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]; congr 1; ring
      -- Find `k : ℕ` with `μ (Icc (1 / (k + 1)) (k + 1)) > 0`:
      have hex_k : ∃ k : ℕ, 0 < μ (Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1)) := by
        by_contra hall; push_neg at hall
        have hunion : Ioi (0 : ℝ) = ⋃ k : ℕ, Icc (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := by
          ext z; simp only [mem_Ioi, mem_iUnion, mem_Icc]
          constructor
          · intro hz
            obtain ⟨k₁, hk₁⟩ := exists_nat_gt z
            obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / z)
            refine ⟨max k₁ k₂, ?_, ?_⟩
            · have h2 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
              have hden : 0 < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by positivity
              rw [div_le_iff₀ hden]
              have h1 : 1 < (k₂ : ℝ) * z := by rwa [div_lt_iff₀ hz] at hk₂
              nlinarith
            · have h1 : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
              linarith
          · rintro ⟨k, h1, _⟩; exact lt_of_lt_of_le (by positivity) h1
        exact hIoi_ne (by rw [hunion]; exact measure_iUnion_null fun k => le_antisymm (hall k) bot_le)
      obtain ⟨k, hk_pos⟩ := hex_k
      set a_k : ℝ := 1 / ((k : ℝ) + 1)
      set b_k : ℝ := (k : ℝ) + 1
      have hk_fin : μ (Icc a_k b_k) ≠ ⊤ := by
        have hsub : Icc a_k b_k ⊆ ⋃ j ∈ Finset.range (k + 2), Ico (j : ℝ) ((j : ℝ) + 1) := by
          intro z hz; simp only [mem_iUnion, Finset.mem_range]
          have hnn : 0 ≤ z := le_trans (by dsimp [a_k]; positivity) hz.1
          refine ⟨Nat.floor z, ?_, Nat.floor_le hnn, Nat.lt_floor_add_one z⟩
          have : (Nat.floor z : ℝ) < (k : ℝ) + 2 := (Nat.floor_le hnn).trans_lt (by dsimp [b_k] at hz; linarith [hz.2])
          exact_mod_cast this
        refine ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans_lt ?_ |>.ne
        calc ∑ j ∈ Finset.range (k + 2), μ (Ico (j : ℝ) ((j : ℝ) + 1))
            ≤ ∑ _j ∈ Finset.range (k + 2), ENNReal.ofReal (9 * Real.exp 1) := Finset.sum_le_sum fun j _ => hcell j
          _ < ⊤ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
      have hdiff_nn : ∀ᵐ z ∂μ, 0 ≤ Real.exp (t₂ * z - z ^ 2 / 2) - Real.exp (t₁ * z - z ^ 2 / 2) := by
        have hae_nn : ∀ᵐ z ∂μ, 0 ≤ z := by rw [ae_iff]; convert hsupp using 2; ext z; simp
        filter_upwards [hae_nn] with z hz
        exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      -- On `[a_k, b_k]`, `exp(t₂ z - z^2/2) - exp(t₁ z - z^2/2) ≥ c_k > 0`:
      set c_k : ℝ := (Real.exp ((t₂ - t₁) * a_k) - 1) * Real.exp (-|t₁| * b_k - b_k ^ 2 / 2)
      have hck_pos : 0 < c_k := by
        have h1 : 0 < (t₂ - t₁) * a_k := mul_pos (by linarith) (by dsimp [a_k]; positivity)
        have h2 : 1 < Real.exp ((t₂ - t₁) * a_k) := Real.one_lt_exp_iff.mpr h1
        exact mul_pos (by linarith) (Real.exp_pos _)
      have hlow_k : c_k * (μ (Icc a_k b_k)).toReal ≤
          ∫ z in Icc a_k b_k, (Real.exp (t₂ * z - z ^ 2 / 2) - Real.exp (t₁ * z - z ^ 2 / 2)) ∂μ := by
        have hconst : ∫ _z in Icc a_k b_k, c_k ∂μ = c_k * (μ (Icc a_k b_k)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (C := c_k) (hs := hk_fin))
          ((hint_exp t₂).sub (hint_exp t₁)).integrableOn measurableSet_Icc fun z hz => ?_
        have hfac : Real.exp (t₂ * z - z ^ 2 / 2) - Real.exp (t₁ * z - z ^ 2 / 2) =
            (Real.exp ((t₂ - t₁) * z) - 1) * Real.exp (t₁ * z - z ^ 2 / 2) := by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        have h1 : Real.exp ((t₂ - t₁) * a_k) - 1 ≤ Real.exp ((t₂ - t₁) * z) - 1 :=
          sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.1 (by linarith))) 1
        have h2 : Real.exp (-|t₁| * b_k - b_k ^ 2 / 2) ≤ Real.exp (t₁ * z - z ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have hz_nn : 0 ≤ z := le_trans (by dsimp [a_k]; positivity) hz.1
          have ht1z : -|t₁| * b_k ≤ t₁ * z := by
            have ha : -|t₁| * z ≤ t₁ * z := mul_le_mul_of_nonneg_right (neg_abs_le t₁) hz_nn
            have hb : -|t₁| * b_k ≤ -|t₁| * z := by nlinarith [abs_nonneg t₁, hz.2]
            linarith
          have hz2 : z ^ 2 ≤ b_k ^ 2 := pow_le_pow_left₀ hz_nn hz.2 2
          linarith
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp (by nlinarith [hz.1, show 0 < a_k by dsimp [a_k]; positivity])))
      have hset_le : ∫ z in Icc a_k b_k, (Real.exp (t₂ * z - z ^ 2 / 2) - Real.exp (t₁ * z - z ^ 2 / 2)) ∂μ ≤
          ∫ z, (Real.exp (t₂ * z - z ^ 2 / 2) - Real.exp (t₁ * z - z ^ 2 / 2)) ∂μ :=
        setIntegral_le_integral (s := Icc a_k b_k) ((hint_exp t₂).sub (hint_exp t₁)) hdiff_nn
      have hpos_m : 0 < (μ (Icc a_k b_k)).toReal := ENNReal.toReal_pos hk_pos.ne' hk_fin
      rw [integral_sub (hint_exp t₂) (hint_exp t₁)] at hset_le
      linarith [mul_pos hck_pos hpos_m]
    -- Rewrite `F_μ(x) = x^2 / 2 - ∫ z, gaussPdf z * log (M (x + z))` and apply `halfline_F_neg_one_gt_half`!
    obtain ⟨C_q, hCq_pos, hCq_bd⟩ := gaussConv_log_quad_bound (by positivity : (0 : ℝ) < 9 * Real.exp 1)
      hsupp hnonzero hcell
    have hint_M : ∀ x : ℝ, Integrable (fun z : ℝ => gaussPdf z * Real.log (M (x + z))) volume := by
      intro x
      have h := integrable_gaussPdf_mul_quad (f := fun z : ℝ => Real.log (M (x + z))) 0
        (C_q + 2 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)| + (C_q + 1) * (2 * x ^ 2 + 1)) (by positivity)
        (((hq_cont.comp (continuous_const.add continuous_id)).div
          (continuous_gaussPdf.comp (continuous_const.add continuous_id)) (fun z => (gaussPdf_pos _).ne')).measurable.log)
        (fun z => by
          have hφ_log : Real.log (gaussPdf (x + z)) = -((x + z) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
            unfold gaussPdf
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
            ring
          have hlogM : Real.log (M (x + z)) = Real.log (q_μ (x + z)) - (-((x + z) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
            dsimp [M]; rw [Real.log_div (hq_pos _).ne' (gaussPdf_pos _).ne', hφ_log]
          rw [hlogM]
          have h1 : |Real.log (q_μ (x + z))| ≤ C_q * (1 + (x + z) ^ 2) := hCq_bd (x + z)
          have h2 : (x + z) ^ 2 ≤ 2 * x ^ 2 + 2 * z ^ 2 := by nlinarith [sq_nonneg (x - z)]
          have h1' : |Real.log (q_μ (x + z))| ≤ C_q * (1 + 2 * x ^ 2 + 2 * z ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCq_pos.le)
          have htri := abs_sub (Real.log (q_μ (x + z))) (-((x + z) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))
          have htri2 := abs_sub (-((x + z) ^ 2) / 2) ((1 / 2 : ℝ) * Real.log (2 * Real.pi))
          rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (x + z)), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
          have hxz_nn : 0 ≤ 2 * x ^ 2 * z ^ 2 := by positivity
          nlinarith [hCq_pos.le, sq_nonneg x, sq_nonneg z, abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi))])
      exact h.congr (Eventually.of_forall fun z => by dsimp only; rw [sub_zero])
    have hF_M_eq : ∀ x : ℝ, F_μ x = x ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (M (x + z)) := by
      intro x; dsimp [F_μ]
      have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun t : ℝ => gaussPdf (t - x) * Real.log (q_μ t)) x
      rw [← hshift]
      have hlogq : ∀ z : ℝ, Real.log (q_μ (z + x)) =
          Real.log (M (x + z)) + (-((z + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
        intro z
        have hφ_log : Real.log (gaussPdf (z + x)) = -((z + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
          unfold gaussPdf
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
          ring
        dsimp [M]; rw [add_comm x z, Real.log_div (hq_pos _).ne' (gaussPdf_pos _).ne', hφ_log]; ring
      have hrew : (fun z : ℝ => gaussPdf (z + x - x) * Real.log (q_μ (z + x))) =
          fun z => gaussPdf z * Real.log (M (x + z)) +
            gaussPdf (z + x - x) * (-((z + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
        ext z; rw [hlogq z, add_sub_cancel_right]; ring
      rw [hrew]
      have hint_quad : Integrable (fun z : ℝ => gaussPdf (z + x - x) * (-((z + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) volume := by
        have h := integrable_gaussPdf_mul_quad (f := fun z : ℝ => -((z + x) ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))
          0 (1 + 2 * x ^ 2 + |(1 / 2 : ℝ) * Real.log (2 * Real.pi)|)
          (by positivity) (by fun_prop) (fun z => by
            have htri := abs_sub (-((z + x) ^ 2) / 2) ((1 / 2 : ℝ) * Real.log (2 * Real.pi))
            rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (z + x)), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
            have hsq : (z + x) ^ 2 ≤ 2 * z ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (z - x)]
            nlinarith [sq_nonneg z, sq_nonneg x, abs_nonneg ((1 / 2 : ℝ) * Real.log (2 * Real.pi))])
        exact h.congr (Eventually.of_forall fun z => by dsimp only; rw [sub_zero, add_sub_cancel_right])
      rw [integral_add (hint_M x) hint_quad]
      have hshift2 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun t : ℝ => gaussPdf (t - x) * (-(t ^ 2) / 2 - (1 / 2 : ℝ) * Real.log (2 * Real.pi))) x
      rw [hshift2, integral_gaussPdf_mul_neg_half_sq x]
      ring
    have hF0_M : (0 : ℝ) ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (M (0 + z)) = 0 := by
      rw [← hF_M_eq 0]; exact hF0
    have hgt := halfline_F_neg_one_gt_half hM_pos hM_mono
      (by simpa only [zero_add] using hint_M 0) (hint_M (-1)) hF0_M
    rwa [← hF_M_eq (-1)] at hgt
  exact ⟨φ, μ_sol, hφ_mono, htend_bcf, hF_tend, hF0, hF_neg1⟩

/-! ## 4. Unconditional Anchor Bound `‖peakAnalyticGap opt (-1)‖ ≥ 1/4` -/

/-- **Unconditional Peak-Layer Anchor Lower Bound:**
    There exists an absolute constant `S₀ ≥ 16` such that for ALL `λ₀ ≥ 0`, `A > 0` with
    `A / √(A + λ₀) ≥ S₀` and EVERY `opt : ShamaiOptimizer lam₀ A`,
    `1 / 4 ≤ ‖peakAnalyticGap opt (-1 : ℂ)‖`. -/
theorem peakAnalyticGap_neg_one_ge_quarter :
    ∃ S₀ : ℝ, 16 ≤ S₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
        (hS : S₀ ≤ A / Real.sqrt (A + lam₀)) (opt : ShamaiOptimizer lam₀ A),
        (1 / 4 : ℝ) ≤ ‖peakAnalyticGap opt (-1 : ℂ)‖ := by
  by_contra hnot
  push_neg at hnot
  -- For each `n : ℕ`, choose `(lam₀ n, A n, opt n)` with `A n / √(A n + lam₀ n) ≥ n + 16` and `‖peakAnalyticGap (opt n) (-1)‖ < 1/4`:
  have hex : ∀ n : ℕ, ∃ (lam₀ A : ℝ) (_ : 0 ≤ lam₀) (_ : 0 < A) (_ : (n : ℝ) + 16 ≤ A / Real.sqrt (A + lam₀))
      (opt : ShamaiOptimizer lam₀ A), ‖peakAnalyticGap opt (-1 : ℂ)‖ < 1 / 4 := fun n => by
    obtain ⟨lam₀, A, hlam, hA, hS, opt, hlt⟩ := hnot ((n : ℝ) + 16) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨lam₀, A, hlam, hA, hS, opt, hlt⟩
  choose lam₀ A hlam hA hS opt hlt using hex
  have hS_tend : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_ge M
    exact ⟨N, fun n hn => by have : (N : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith [hS n]⟩
  obtain ⟨φ, μ_sol, _, _, hF_tend, _, hF_neg1⟩ := extract_halfline_limit_subseq hlam hA hS_tend opt
  have hlim_le : -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - (-1)) * Real.log (μ_sol.q t) ≤ 1 / 4 := by
    refine le_of_tendsto (hF_tend (-1)) (Eventually.of_forall fun n => ?_)
    have hre_le : (peakAnalyticGap (opt (φ n)) ((-1 : ℝ) : ℂ)).re ≤ ‖peakAnalyticGap (opt (φ n)) (-1 : ℂ)‖ := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using Complex.re_le_norm (peakAnalyticGap (opt (φ n)) (-1 : ℂ))
    exact hre_le.trans (hlt (φ n)).le
  linarith

/-! ## 5. Complete Theorem 4 (`thm:edge-limit`) -/

/-- **Theorem 4 (Complete — Universal Half-Line Gaussian Edge Limit & `O(1 + R^2)` Peak-Layer Count):**
    1. **Existence, Uniqueness, and Full Convergence:** Given any sequence `(lam₀ n, A n, opt n)`
       with `S_n = A_n / √(A_n + lam₀_n) → ∞`, there exists a `HalfLineKKTSol` `μ_star` —
       which is **unconditionally unique** (`∀ μ₂ : HalfLineKKTSol, μ₂.μ = μ_star.μ`) —
       satisfying `F_{μ_star}(0) = 0` and `F_{μ_star}(-1) > 1 / 2`, such that the **entire**
       sequence `truncPeakMeasure (opt n)` converges in the `e^{-x}`-tilted weak topology to
       `μ_star.μ` and `(peakAnalyticGap (opt n) (x : ℂ)).re → F_{μ_star}(x)` for every `x : ℝ`.
    2. **Unconditional `O(1 + R^2)` Peak-Layer Atom Count:** There exist absolute constants
       `C₁ > 0` and `S₀ ≥ 16` such that for all `λ₀ ≥ 0`, `A > 0`, `R ≥ 0` with
       `S₀ ≤ A / √(A + λ₀)` and `4 * (R + 1) ≤ √(A + λ₀)`, and every `opt : ShamaiOptimizer lam₀ A`,
       the number of distinct support points in `[B - R √B, B]` is at most `C₁ * (1 + R^2)`. -/
theorem theorem4_edge_limit_complete :
    (∀ {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
      (hS_tend : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop)
      (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)),
      ∃ μ_star : HalfLineKKTSol,
        (∀ μ₂ : HalfLineKKTSol, μ₂.μ = μ_star.μ) ∧
        (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - 0) * Real.log (μ_star.q t) = 0) ∧
        ((1 / 2 : ℝ) < -gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - (-1)) * Real.log (μ_star.q t)) ∧
        (∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt n))
            atTop (nhds (∫ x, f x * Real.exp (-x) ∂μ_star.μ))) ∧
        (∀ x : ℝ,
          Tendsto (fun n => (peakAnalyticGap (opt n) (x : ℂ)).re) atTop
            (nhds (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (μ_star.q t))))) ∧
    (∃ (C₁ S₀ : ℝ), 0 < C₁ ∧ 16 ≤ S₀ ∧
      ∀ {lam₀ A R : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hR : 0 ≤ R)
        (hS : S₀ ≤ A / Real.sqrt (A + lam₀)) (hRB : 4 * (R + 1) ≤ Real.sqrt (A + lam₀))
        (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        (((Finset.univ.image (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀))).filter
          (fun t => t ∈ Icc (0 : ℝ) R)).card : ℝ) ≤ C₁ * (1 + R ^ 2)) := by
  constructor
  · -- Part 1: Existence, unconditional uniqueness, and full-sequence convergence via Urysohn subsequence principle!
    intro lam₀ A hlam hA hS_tend opt
    obtain ⟨_, μ_star, _, _, _, hF0, hF_neg1⟩ := extract_halfline_limit_subseq hlam hA hS_tend opt
    refine ⟨μ_star, fun μ₂ => halfline_kkt_uniqueness_unconditional μ₂ μ_star, hF0, hF_neg1, ?_, ?_⟩
    · -- Full-sequence tilted-weak convergence:
      intro f
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push_neg at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      -- Build strictly increasing subsequence `ψ : ℕ → ℕ` staying `≥ ε` away from the limit:
      have hstep : ∀ m : ℕ, ∃ n ≥ m,
          ε ≤ dist (∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt n))
            (∫ x, f x * Real.exp (-x) ∂μ_star.μ) := hfreq
      choose next hnext_ge hnext_far using hstep
      let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
        Nat.lt_of_succ_le (hnext_ge (ψ n + 1))
      have hψ_far : ∀ n, ε ≤ dist (∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt (ψ n)))
          (∫ x, f x * Real.exp (-x) ∂μ_star.μ) := fun n => by
        cases n with
        | zero => exact hnext_far 0
        | succ m => exact hnext_far (ψ m + 1)
      obtain ⟨φ, μ_sub, _, htend_sub, _, _, _⟩ := extract_halfline_limit_subseq
        (fun n => hlam (ψ n)) (fun n => hA (ψ n)) (hS_tend.comp hψ_mono.tendsto_atTop) (fun n => opt (ψ n))
      have hμ_eq : μ_sub.μ = μ_star.μ := halfline_kkt_uniqueness_unconditional μ_sub μ_star
      have ht := htend_sub f
      rw [hμ_eq] at ht
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
      linarith [hN N le_rfl, hψ_far (φ N)]
    · -- Full-sequence pointwise KKT gap convergence:
      intro x
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push_neg at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      choose next hnext_ge hnext_far using hfreq
      let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n =>
        Nat.lt_of_succ_le (hnext_ge (ψ n + 1))
      have hψ_far : ∀ n, ε ≤ dist ((peakAnalyticGap (opt (ψ n)) (x : ℂ)).re)
          (-gaussEntropyH0 - ∫ t : ℝ, gaussPdf (t - x) * Real.log (μ_star.q t)) := fun n => by
        cases n with
        | zero => exact hnext_far 0
        | succ m => exact hnext_far (ψ m + 1)
      obtain ⟨φ, μ_sub, _, _, hF_sub, _, _⟩ := extract_halfline_limit_subseq
        (fun n => hlam (ψ n)) (fun n => hA (ψ n)) (hS_tend.comp hψ_mono.tendsto_atTop) (fun n => opt (ψ n))
      have hμ_eq : μ_sub.μ = μ_star.μ := halfline_kkt_uniqueness_unconditional μ_sub μ_star
      have hq_eq : μ_sub.q = μ_star.q := by ext t; rw [μ_sub.q_eq t, μ_star.q_eq t, hμ_eq]
      have ht := hF_sub x
      rw [hq_eq] at ht
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
      linarith [hN N le_rfl, hψ_far (φ N)]
  · -- Part 2: Unconditional `O(1 + R^2)` peak-layer atom count via `theorem4_peak_layer_jensen_count`!
    obtain ⟨S₁, hS₁_16, hanchor⟩ := peakAnalyticGap_neg_one_ge_quarter
    obtain ⟨C_half, B₁, hCh_pos, hB1_16, hana_all⟩ :=
      peakAnalyticGap_analytic_and_growth (γ := 1 / 2) (by norm_num) (by norm_num)
    set S₀ : ℝ := max S₁ (Real.sqrt B₁ + 1)
    set C₀ : ℝ := Real.log (max C_half 1) + 40
    set C₁ : ℝ := (C₀ + Real.log 4) / Real.log 2
    have hC0_nn : 0 ≤ C₀ := by
      dsimp [C₀]; linarith [Real.log_nonneg (le_max_right C_half 1)]
    have hC1_pos : 0 < C₁ := by
      dsimp [C₁]
      have h1 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      positivity
    refine ⟨C₁, S₀, hC1_pos, le_trans hS₁_16 (le_max_left _ _), ?_⟩
    intro lam₀ A R hlam hA hR hS hRB opt B
    have hB_pos : 0 < B := by dsimp [B]; linarith
    have hS1 : S₁ ≤ A / Real.sqrt B := (le_max_left _ _).trans hS
    have hB1 : B₁ ≤ B := by
      have h1 : Real.sqrt B₁ ≤ Real.sqrt B := by
        have hS_le : A / Real.sqrt B ≤ Real.sqrt B := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hB_pos), Real.mul_self_sqrt hB_pos.le]
          dsimp [B]; linarith
        linarith [(le_max_right S₁ (Real.sqrt B₁ + 1)).trans hS]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by linarith), Real.sq_sqrt hB_pos.le] at h2
    obtain ⟨hana, hgrowth⟩ := hana_all hlam hA hB1 opt
    have hsub_disk : closedBall (-1 : ℂ) (2 * (R + 1)) ⊆ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) :=
      closedBall_subset_closedBall (by linarith)
    have hF_ana : AnalyticOnNhd ℂ (peakAnalyticGap opt) (closedBall (-1 : ℂ) (2 * (R + 1))) :=
      hana.mono hsub_disk
    have hF_anchor : (1 / 4 : ℝ) ≤ ‖peakAnalyticGap opt (-1 : ℂ)‖ := hanchor hlam hA hS1 opt
    have hF_bound : ∀ z ∈ sphere (-1 : ℂ) (2 * (R + 1)),
        Real.log ‖peakAnalyticGap opt z‖ ≤ C₀ * (1 + R ^ 2) := by
      intro z hz
      have hmem : z ∈ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) := hsub_disk (sphere_subset_closedBall hz)
      have hg := hgrowth z hmem
      have hz_norm : ‖z‖ ≤ 2 * R + 3 := by
        have h1 : ‖z - (-1 : ℂ)‖ = 2 * (R + 1) := mem_sphere_iff_norm.mp hz
        have h2 : ‖z‖ ≤ ‖z - (-1 : ℂ)‖ + ‖(-1 : ℂ)‖ := by
          simpa using norm_add_le (z - (-1 : ℂ)) (-1 : ℂ)
        rw [h1, norm_neg, norm_one] at h2; linarith
      set u : ℂ := (B : ℂ) - z * (Real.sqrt B : ℂ)
      have hu_re : B / 4 ≤ u.re := by
        have hzr : z.re ≤ 2 * R + 3 := (Complex.re_le_norm z).trans hz_norm
        have hu_re_eq : u.re = B - z.re * Real.sqrt B := by simp [u]
        rw [hu_re_eq]
        have h1 : z.re * Real.sqrt B ≤ ((3 / 4 : ℝ) * Real.sqrt B) * Real.sqrt B :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg B)
        rw [mul_assoc, Real.mul_self_sqrt hB_pos.le] at h1
        linarith
      have hu_im : |u.im| ≤ (2 * R + 3) * Real.sqrt B := by
        have hzi : |z.im| ≤ 2 * R + 3 := (Complex.abs_im_le_norm z).trans hz_norm
        have hu_im_eq : u.im = -(z.im * Real.sqrt B) := by simp [u]
        rw [hu_im_eq, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg B)]
        exact mul_le_mul_of_nonneg_right hzi (Real.sqrt_nonneg B)
      have hu_diff : ‖u‖ - u.re ≤ 2 * (2 * R + 3) ^ 2 := by
        have hnorm_sq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hmul : (‖u‖ - u.re) * (‖u‖ + u.re) = u.im ^ 2 := by nlinarith
        have hsum_ge : B / 2 ≤ ‖u‖ + u.re := by linarith [Complex.re_le_norm u]
        have him_sq : u.im ^ 2 ≤ (2 * R + 3) ^ 2 * B := by
          have := pow_le_pow_left₀ (abs_nonneg u.im) hu_im 2
          rwa [sq_abs, mul_pow, Real.sq_sqrt hB_pos.le] at this
        have hdiff_nn : 0 ≤ ‖u‖ - u.re := sub_nonneg.mpr (Complex.re_le_norm u)
        nlinarith
      by_cases h0 : ‖peakAnalyticGap opt z‖ = 0
      · rw [h0, Real.log_zero]; positivity
      · have hpos : 0 < ‖peakAnalyticGap opt z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hle := Real.log_le_log hpos hg
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hCh_pos.ne' (by positivity),
          Real.log_exp] at hle
        have hlog1 : Real.log (1 + ‖z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity)]
        have hz2 : ‖z‖ ^ 2 ≤ (2 * R + 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        have h2R3 : (2 * R + 3) ^ 2 ≤ 13 * (1 + R ^ 2) := by nlinarith [sq_nonneg (3 * R - 2)]
        have hlogC : Real.log C_half ≤ Real.log (max C_half 1) :=
          Real.log_le_log hCh_pos (le_max_left _ _)
        have hlogC_nn : 0 ≤ Real.log (max C_half 1) := Real.log_nonneg (le_max_right _ _)
        dsimp [C₀]
        nlinarith [sq_nonneg R]
    set S_fin := (Finset.univ.image (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀))).filter
      (fun t => t ∈ Icc (0 : ℝ) R)
    have hS_zero : ∀ t ∈ S_fin, peakAnalyticGap opt (t : ℂ) = 0 := by
      intro t ht
      have h1 := Finset.mem_filter.mp ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1.1
      have ht_mem := h1.2
      have hltB : peakCoord B (opt.pts i + lam₀) * Real.sqrt B < B := by
        have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
        have : R * Real.sqrt B < Real.sqrt B * Real.sqrt B :=
          mul_lt_mul_of_pos_right (by linarith) hrtB_pos
        rw [Real.mul_self_sqrt hB_pos.le] at this
        nlinarith [ht_mem.2]
      rw [peakAnalyticGap_real_eq hlam hA opt ht_mem.1 hltB]
      have hu_eq : B - peakCoord B (opt.pts i + lam₀) * Real.sqrt B = opt.pts i + lam₀ := by
        unfold peakCoord; field_simp [(Real.sqrt_pos.mpr hB_pos).ne']; ring
      rw [hu_eq]; unfold ShamaiOptimizer.optQ
      rw [opt.kkt_eq i, sub_self, Complex.ofReal_zero]
    exact theorem4_peak_layer_jensen_count hC0_nn hR hF_ana hF_anchor hF_bound
      (fun t ht => (Finset.mem_filter.mp ht).2) hS_zero

/-! ## 6. Complete Unconditional Theorem 6 (`thm:0692-upper`) -/

/-- **Theorem 6 (Completely Unconditional — Improved Linear Upper Bound `(173/250) A + O_{λ₀}(√A)`):**
    Fix `λ₀ ≥ 0`. There exist `C > 0` and `A₁ ≥ 1` (depending only on `λ₀`) such that for
    all `A ≥ A₁` and every `opt : ShamaiOptimizer lam₀ A`, the number of distinct support
    points satisfies `N(λ₀, A) ≤ (173 / 250) * A + C * √A`. -/
theorem theorem6_linear_upper_complete {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ (C A₁ : ℝ), 0 < C ∧ 1 ≤ A₁ ∧
      ∀ {A : ℝ} (hA : A₁ ≤ A) (opt : ShamaiOptimizer lam₀ A),
        (((Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).card : ℝ)) ≤
          (173 / 250 : ℝ) * A + C * Real.sqrt A := by
  obtain ⟨S₀, hS0_16, hanchor⟩ := peakAnalyticGap_neg_one_ge_quarter
  obtain ⟨C_49, B₀, hC49_pos, hB0_16, hana_all⟩ :=
    peakAnalyticGap_analytic_and_growth (γ := 49 / 50) (by norm_num) (by norm_num)
  set C_F : ℝ := Real.log (max C_49 1) + 20
  have hCF_nn : 0 ≤ C_F := by dsimp [C_F]; linarith [Real.log_nonneg (le_max_right C_49 1)]
  set A₀ : ℝ := max (max B₀ 100) (max (4 * lam₀ + 4) (4 * S₀ ^ 2))
  have hA0_ge1 : 1 ≤ A₀ := le_trans (by norm_num : (1 : ℝ) ≤ 100)
    ((le_max_right B₀ 100).trans (le_max_left _ _))
  obtain ⟨C, A₁, hC_pos, hA0_le_A1, hmain⟩ := theorem6_linear_upper_full hlam hCF_nn hA0_ge1 (by
    intro A hA opt B
    have hA_B0 : B₀ ≤ A := ((le_max_left B₀ 100).trans (le_max_left _ _)).trans hA
    have hA_100 : 100 ≤ A := ((le_max_right B₀ 100).trans (le_max_left _ _)).trans hA
    have hA_lam : 4 * lam₀ + 4 ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
    have hA_S0 : 4 * S₀ ^ 2 ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
    have hA_pos : 0 < A := by linarith
    have hB_pos : 0 < B := by dsimp [B]; linarith
    have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have hB_ge_B0 : B₀ ≤ B := by dsimp [B]; linarith
    -- Check `S₀ ≤ A / √B` (since `B = A + lam₀ ≤ 2 A`, `A / √B ≥ √(A / 2) ≥ S₀`!):
    have hS_ge : S₀ ≤ A / Real.sqrt B := by
      rw [le_div_iff₀ hrtB_pos]
      have hB_le : B ≤ 2 * A := by dsimp [B]; linarith
      have hsq : (S₀ * Real.sqrt B) ^ 2 ≤ A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hB_pos.le]
        nlinarith
      nlinarith [mul_nonneg (show 0 ≤ S₀ by linarith) hrtB_pos.le]
    obtain ⟨hana, hgrowth⟩ := hana_all hlam hA_pos hB_ge_B0 opt
    refine ⟨peakAnalyticGap opt, hana, hanchor hlam hA_pos hS_ge opt, ?_, ?_, ?_⟩
    · -- Real-axis sign on `(0, (63/100) √B)`:
      intro t ht
      have ht_lt_B : t * Real.sqrt B < B := by
        have h1 : (63 / 100 : ℝ) * Real.sqrt B * Real.sqrt B < B := by
          rw [mul_assoc, Real.mul_self_sqrt hB_pos.le]; linarith
        nlinarith [ht.2]
      rw [peakAnalyticGap_real_eq hlam hA_pos opt ht.1.le ht_lt_B, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_⟩
      -- `B - t √B = (A - t √B) + lam₀` with `A - t √B ∈ [0, A]` (since `t √B < (63/100) B ≤ (63/100) (5/4 A) < A`):
      have hB_le_54A : B ≤ (5 / 4 : ℝ) * A := by dsimp [B]; linarith
      have ht_le_A : t * Real.sqrt B ≤ A := by
        have h1 : t * Real.sqrt B ≤ (63 / 100 : ℝ) * B := by
          have := mul_le_mul_of_nonneg_right ht.2.le hrtB_pos.le
          rwa [mul_assoc, Real.mul_self_sqrt hB_pos.le] at this
        linarith
      have hk := opt.kkt_le (A - t * Real.sqrt B) (by linarith) (by nlinarith [ht.1])
      have heq : B - t * Real.sqrt B = (A - t * Real.sqrt B) + lam₀ := by dsimp [B]; ring
      rw [heq]; unfold ShamaiOptimizer.optQ; linarith
    · -- Growth bound on `sphere (-1) ((49/50) √B)`:
      intro x hx
      have hg := hgrowth x (sphere_subset_closedBall hx)
      by_cases h0 : ‖peakAnalyticGap opt x‖ = 0
      · rw [h0, Real.log_zero]
        have h1 : 0 ≤ ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ - ((B : ℂ) - x * (Real.sqrt B : ℂ)).re :=
          sub_nonneg.mpr (Complex.re_le_norm _)
        have h2 : 0 ≤ C_F * Real.sqrt B := mul_nonneg hCF_nn hrtB_pos.le
        linarith
      · have hpos : 0 < ‖peakAnalyticGap opt x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hle := Real.log_le_log hpos hg
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hC49_pos.ne' (by positivity),
          Real.log_exp] at hle
        have hx_norm : ‖x‖ ≤ 2 * Real.sqrt B := by
          have h1 : ‖x - (-1 : ℂ)‖ = (49 / 50 : ℝ) * Real.sqrt B := mem_sphere_iff_norm.mp hx
          have h2 : ‖x‖ ≤ ‖x - (-1 : ℂ)‖ + ‖(-1 : ℂ)‖ := by
            simpa using norm_add_le (x - (-1 : ℂ)) (-1 : ℂ)
          rw [h1, norm_neg, norm_one] at h2
          have hrt10 : 10 ≤ Real.sqrt B := by
            have := Real.sqrt_le_sqrt (show (100 : ℝ) ≤ B by dsimp [B]; linarith)
            rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          linarith
        have hlogx : Real.log (1 + ‖x‖ ^ 2) ≤ 20 * Real.sqrt B := by
          have h1 : 1 + ‖x‖ ^ 2 ≤ 5 * B := by
            have : ‖x‖ ^ 2 ≤ (2 * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
            rw [mul_pow, Real.sq_sqrt hB_pos.le] at this
            linarith
          have h2 : Real.log (1 + ‖x‖ ^ 2) ≤ Real.log (5 * B) := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) hB_pos.ne'] at h2
          have hlog5 : Real.log 5 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
          have hlogB : Real.log B ≤ 2 * Real.sqrt B := by
            have ha : Real.log B = 2 * Real.log (Real.sqrt B) := by rw [Real.log_sqrt hB_pos.le]; ring
            have hb : Real.log (Real.sqrt B) ≤ Real.sqrt B := by linarith [Real.log_le_sub_one_of_pos hrtB_pos]
            linarith
          have hrt1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
          nlinarith
        have hlogC : Real.log C_49 ≤ Real.log (max C_49 1) := Real.log_le_log hC49_pos (le_max_left _ _)
        have hlogC_nn : 0 ≤ Real.log (max C_49 1) := Real.log_nonneg (le_max_right _ _)
        have hrt1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
        dsimp [C_F, B] at hle ⊢
        nlinarith
    · -- Zeros at every upper support atom `(1 - 63/100) B ≤ opt.pts i + lam₀`:
      intro i hi
      set t := (B - (opt.pts i + lam₀)) / Real.sqrt B
      have ht_nn : 0 ≤ t := div_nonneg (by dsimp [B]; linarith [(opt.pts_mem i).2]) hrtB_pos.le
      have ht_lt_B : t * Real.sqrt B < B := by
        have : t * Real.sqrt B = B - (opt.pts i + lam₀) := by dsimp [t]; field_simp [hrtB_pos.ne']
        rw [this]; linarith
      rw [peakAnalyticGap_real_eq hlam hA_pos opt ht_nn ht_lt_B]
      have hu_eq : B - t * Real.sqrt B = opt.pts i + lam₀ := by
        dsimp [t]; field_simp [hrtB_pos.ne']; ring
      rw [hu_eq]; unfold ShamaiOptimizer.optQ
      rw [opt.kkt_eq i, sub_self, Complex.ofReal_zero])
  exact ⟨C, A₁, hC_pos, hA0_ge1.trans hA0_le_A1, hmain⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
