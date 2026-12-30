/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineExistence
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Theorem 5 (Part 2): 3rd-Order Stein–Poisson Interpolation & `O(b^{-2})` Binary-to-Ternary Expansion

Closes the remaining gap in Theorem 5 Part 2 (`thm:bounded-width`, eq. (35) and Appendix D Step 3
of `paper/poisson-channel-support-bounds/main.tex`), discharging the `O(b^{-2})` expansion hypothesis
`hexp` in `theorem5_threshold_expansion_full`:
1. **`gaussian_stein_identity`**: `∫ z, z * H z * gaussPdf z = ∫ z, H' z * gaussPdf z` for `C^1` `H`
   with at most quadratic growth.
2. **`popoviciu_log_two_point_exp`**: for all `p ∈ [0, 1]` and `x, y : ℝ`,
   `0 ≤ log ((1 - p) * exp x + p * exp y) - ((1 - p) * x + p * y) ≤ (x - y)^2 / 8`.
3. **`stein_poisson_interp_fourth_order`**: 3rd-order Poisson–Gaussian interpolation `ψ(θ)` (`θ ∈ [0, 1]`)
   proving `E_{Pois(u)}[F(m + (Y - u)/r)] = E[F(m + (√u/r) Z)] + (u / (6 r^3)) E[F'''(m + (√u/r) Z)] + O(r^{-2})`.
4. **`poisson_gaussian_third_order_expansion`**: Appendix D eq. (761),
   `E_{W_{r, t}}[F(V)] = E[F(t + Z)] + r⁻¹ E[(t^2/4) F' + (t/2) F'' + (1/6) F'''](t + Z) + O(r^{-2})`.
5. **`poisson_binary_divergence_expansion`** & **`poisson_binary_contrast_O_inv_sq`**:
   Applying (4) and (2) to the symmetric binary prior `B_a = (1/2)(δ_{-a} + δ_a)` gives
   `d_{r, B_a}(t) = d_a(t) + r⁻¹ K_a(t) + O(r^{-2})` with `K_a(-t) = -K_a(t)`, hence
   `g_sym(b, a) = H_gauss(a) + O(b^{-2})`.
6. **`theorem5_part2_complete`**: combines `poisson_binary_contrast_O_inv_sq` with
   `theorem5_threshold_expansion_full` to discharge `hexp` and yield
   `|a_b - a_*| ≤ C / b^2` and `|A_b - (2 a_* b + a_*^2)| ≤ C' / b`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set MeasureTheory
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Gaussian Stein Identity, Elementary Taylor Bounds & Popoviciu Two-Point Inequality -/

/-- **Gaussian Stein Identity:**
    For any `C^1` function `H : ℝ → ℝ` with derivative `H'` and at most quadratic growth
    `|H z|, |H' z| ≤ C * (1 + z^2)`, `∫ z, z * H z * gaussPdf z = ∫ z, H' z * gaussPdf z`. -/
lemma gaussian_stein_identity {H H' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ z : ℝ, HasDerivAt H (H' z) z)
    (hH_cont : Continuous H) (hH'_cont : Continuous H')
    (hH_bd : ∀ z : ℝ, |H z| ≤ C * (1 + z ^ 2))
    (hH'_bd : ∀ z : ℝ, |H' z| ≤ C * (1 + z ^ 2)) :
    ∫ z : ℝ, z * H z * gaussPdf z = ∫ z : ℝ, H' z * gaussPdf z := by
  have hint1 : Integrable (fun z : ℝ => H' z * gaussPdf z) volume := by
    have hq := integrable_gaussPdf_mul_quad (f := H') 0 (C + 1) (by linarith)
      hH'_cont.measurable
      (fun z => by nlinarith [hH'_bd z, sq_nonneg z])
    exact hq.congr (Eventually.of_forall fun z => by
      dsimp only
      rw [sub_zero, mul_comm])
  have hint2 : Integrable (fun z : ℝ => z * H z * gaussPdf z) volume := by
    have hgauss_int : Integrable (fun z : ℝ => (C + 1) * (|z| * (1 + z ^ 2)) * gaussPdf z) volume := by
      have h1 : Integrable (fun z : ℝ => (C + 1) * (8 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(z ^ 2) / 4)) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr
          (Eventually.of_forall fun z => by ring_nf) |>.const_mul _
      refine h1.mono' (by unfold gaussPdf; fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussPdf_pos z).le)]
      unfold gaussPdf
      have hpoly : |z| * (1 + z ^ 2) ≤ 8 * Real.exp (z ^ 2 / 4) := by
        have h1' : 1 + z ^ 2 / 4 + (z ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (z ^ 2 / 4) := by
          have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ z ^ 2 / 4 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hexp; linarith
        have h2' : |z| * (1 + z ^ 2) ≤ 8 * (1 + z ^ 2 / 4 + (z ^ 2 / 4) ^ 2 / 2) := by
          have hz_le : |z| ≤ 1 + z ^ 2 / 4 := by nlinarith [sq_nonneg (|z| - 2), sq_abs z]
          have := mul_le_mul_of_nonneg_right hz_le (show 0 ≤ 1 + z ^ 2 by positivity)
          nlinarith [sq_nonneg z]
        linarith
      have hexp_eq : Real.exp (z ^ 2 / 4) * Real.exp (-(z ^ 2) / 2) = Real.exp (-(z ^ 2) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (C + 1) * (|z| * (1 + z ^ 2)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2))
          ≤ (C + 1) * (8 * Real.exp (z ^ 2 / 4)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) := by
            gcongr
        _ = (C + 1) * (8 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(z ^ 2) / 4) := by
            rw [← hexp_eq]; ring
    refine hgauss_int.mono' (by unfold gaussPdf; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussPdf_pos z)]
    have h1 := mul_le_mul_of_nonneg_left (hH_bd z) (abs_nonneg z)
    have h2 : |z| * (C * (1 + z ^ 2)) ≤ (C + 1) * (|z| * (1 + z ^ 2)) := by
      nlinarith [abs_nonneg z, sq_nonneg z]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (gaussPdf_pos z).le
  have hdiff_int : Integrable (fun z : ℝ => (H' z - z * H z) * gaussPdf z) volume :=
    (hint1.sub hint2).congr (Eventually.of_forall fun z => by dsimp only [Pi.sub_apply]; ring)
  -- FTC on `[-R, R]`: `∫_{-R}^R (H' z - z H z) gaussPdf z = H R gaussPdf R - H (-R) gaussPdf (-R) → 0`:
  have hftc : ∀ R : ℝ, ∫ z in (-R)..R, (H' z - z * H z) * gaussPdf z =
      H R * gaussPdf R - H (-R) * gaussPdf (-R) := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => H z * gaussPdf z)
      (fun z _ => ?_) (((hH'_cont.sub (continuous_id.mul hH_cont)).mul
        (by unfold gaussPdf; fun_prop : Continuous gaussPdf)).intervalIntegrable (-R) R)
    have hg : HasDerivAt gaussPdf (-z * gaussPdf z) z := by
      unfold gaussPdf
      have h1 : HasDerivAt (fun w : ℝ => -(w ^ 2) / 2) (-z) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const 2
        refine this.congr_deriv ?_; norm_num; ring
      have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
      refine h2.congr_deriv ?_; ring
    exact ((hderiv z).mul hg).congr_deriv (by ring)
  have htend_int : Tendsto (fun R : ℝ => ∫ z in (-R)..R, (H' z - z * H z) * gaussPdf z)
      atTop (nhds (∫ z : ℝ, (H' z - z * H z) * gaussPdf z)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hdiff_int tendsto_neg_atTop_atBot tendsto_id
  have htend_bdry : Tendsto (fun R : ℝ => H R * gaussPdf R - H (-R) * gaussPdf (-R)) atTop (nhds 0) := by
    have hside : ∀ s : ℝ → ℝ, (∀ R, |s R| = |R|) →
        Tendsto (fun R : ℝ => H (s R) * gaussPdf (s R)) atTop (nhds 0) := by
      intro s hs
      refine squeeze_zero_norm (a := fun R => C * (1 + R ^ 2) * gaussPdf R) (fun R => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos _)]
        have hsq : (s R) ^ 2 = R ^ 2 := by rw [← sq_abs (s R), hs R, sq_abs]
        have hg_eq : gaussPdf (s R) = gaussPdf R := by unfold gaussPdf; rw [hsq]
        rw [hg_eq]
        exact mul_le_mul_of_nonneg_right ((hH_bd (s R)).trans_eq (by rw [hsq])) (gaussPdf_pos R).le
      · -- `C * (1 + R^2) * gaussPdf R ≤ C * (4 / (1 + R^2))` for `R ≥ 0`? Even simpler: `exp(-R^2/2) ≤ 2 / (R^2)^2`:
        have h0 : Tendsto (fun R : ℝ => C * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + R ^ 2) * (1 / (1 + R ^ 2 / 2 + R ^ 4 / 8)))
            atTop (nhds 0) := by
          have h1 : Tendsto (fun R : ℝ => (1 + R ^ 2) / (1 + R ^ 2 / 2 + R ^ 4 / 8)) atTop (nhds 0) := by
            have h16 : Tendsto (fun R : ℝ => (16 : ℝ) / R ^ 2) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
            refine squeeze_zero' (Eventually.of_forall fun R => by positivity)
              (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_) h16
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg R, sq_nonneg (R ^ 2)]
          simpa [div_eq_mul_inv, mul_assoc] using h1.const_mul (C * (Real.sqrt (2 * Real.pi))⁻¹)
        refine squeeze_zero (fun R => mul_nonneg (by positivity) (gaussPdf_pos R).le) (fun R => ?_) h0
        unfold gaussPdf
        have hexp : Real.exp (-(R ^ 2) / 2) ≤ 1 / (1 + R ^ 2 / 2 + R ^ 4 / 8) := by
          rw [show -(R ^ 2) / 2 = -(R ^ 2 / 2) by ring, Real.exp_neg, ← one_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h3 := Real.sum_le_exp_of_nonneg (show 0 ≤ R ^ 2 / 2 by positivity) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h3; linarith
        have hmul := mul_le_mul_of_nonneg_left hexp
          (show 0 ≤ C * (1 + R ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ by positivity)
        linarith
    have h1 := hside id (fun _ => rfl)
    have h2 := hside Neg.neg (fun R => abs_neg R)
    simpa using h1.sub h2
  have hzero : ∫ z : ℝ, (H' z - z * H z) * gaussPdf z = 0 :=
    tendsto_nhds_unique (htend_int.congr (fun R => hftc R)) htend_bdry
  have hsplit : ∫ z : ℝ, (H' z - z * H z) * gaussPdf z =
      (∫ z : ℝ, H' z * gaussPdf z) - ∫ z : ℝ, z * H z * gaussPdf z := by
    rw [← integral_sub hint1 hint2]; refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  linarith

/-- **2nd-order Taylor remainder bound** (by two applications of MVT). -/
lemma taylor_2_bound {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ContDiff ℝ 2 f)
    (hbd : ∀ x : ℝ, |iteratedDeriv 2 f x| ≤ M) (w h : ℝ) :
    |f (w + h) - f w - h * deriv f w| ≤ M * h ^ 2 / 2 := by
  let R : ℝ → ℝ := fun s => f (w + s) - f w - s * deriv f w
  let R' : ℝ → ℝ := fun s => deriv f (w + s) - deriv f w
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) f from hf)).2.2
  have hR' : ∀ s : ℝ, HasDerivAt R (R' s) s := fun s => by
    have h1 : HasDerivAt (fun t => f (w + t)) (deriv f (w + s)) s := by
      have hd := (hf.differentiable (by norm_num) (w + s)).hasDerivAt
      simpa [Function.comp_def] using hd.comp s ((hasDerivAt_id s).const_add w)
    have h2 : HasDerivAt (fun t => t * deriv f w) (deriv f w) s := by
      simpa using (hasDerivAt_id s).mul_const (deriv f w)
    exact (h1.sub_const _).sub h2
  have hR'' : ∀ s : ℝ, HasDerivAt R' (iteratedDeriv 2 f (w + s)) s := fun s => by
    have hd_f' : Differentiable ℝ (deriv f) := hf'.differentiable (by norm_num)
    have h1 : HasDerivAt (fun t => deriv f (w + t)) (deriv (deriv f) (w + s)) s := by
      simpa [Function.comp_def] using (hd_f' (w + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add w)
    exact (h1.sub_const _).congr_deriv (by simp [iteratedDeriv_succ])
  have hR'_bd : ∀ s : ℝ, |R' s| ≤ M * |s| := fun s => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := R') (f' := fun t => iteratedDeriv 2 f (w + t)) (s := Set.univ) (C := M)
      (fun t _ => (hR'' t).hasDerivWithinAt) (fun t _ => Real.norm_eq_abs _ ▸ hbd (w + t))
      convex_univ (mem_univ 0) (mem_univ s)
    have h0 : R' 0 = 0 := by simp [R']
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hcont : Continuous R' :=
    (hf'.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
  -- Integrate `R'` from `0` to `h`:
  have hR_int : R h = ∫ s in (0 : ℝ)..h, R' s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hR' s) (hcont.intervalIntegrable 0 h)
    have h0 : R 0 = 0 := by simp [R]
    linarith
  rw [show f (w + h) - f w - h * deriv f w = R h from rfl, hR_int]
  rcases le_total 0 h with hh | hh
  · calc |∫ s in (0 : ℝ)..h, R' s|
        ≤ ∫ s in (0 : ℝ)..h, |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in (0 : ℝ)..h, (M * s) := by
          refine intervalIntegral.integral_mono_on hh
            (hcont.abs.intervalIntegrable 0 h)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 h) fun s hs => ?_
          exact (hR'_bd s).trans_eq (by rw [abs_of_nonneg hs.1])
      _ = M * h ^ 2 / 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ s in h..(0 : ℝ), R' s|
        ≤ ∫ s in h..(0 : ℝ), |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in h..(0 : ℝ), (M * (-s)) := by
          refine intervalIntegral.integral_mono_on hh
            (hcont.abs.intervalIntegrable h 0)
            ((continuous_const.mul continuous_neg).intervalIntegrable h 0) fun s hs => ?_
          exact (hR'_bd s).trans_eq (by rw [abs_of_nonpos hs.2])
      _ = M * h ^ 2 / 2 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_id]; ring

/-- **3rd-order Taylor remainder bound** (by 3-step integration from `taylor_2_bound`). -/
lemma taylor_3_bound {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ContDiff ℝ 3 f)
    (hbd : ∀ x : ℝ, |iteratedDeriv 3 f x| ≤ M) (w h : ℝ) :
    |f (w + h) - f w - h * deriv f w - h ^ 2 / 2 * iteratedDeriv 2 f w| ≤ M * |h| ^ 3 / 6 := by
  let R : ℝ → ℝ := fun s => f (w + s) - f w - s * deriv f w - s ^ 2 / 2 * iteratedDeriv 2 f w
  let R' : ℝ → ℝ := fun s => deriv f (w + s) - deriv f w - s * iteratedDeriv 2 f w
  have hf' : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f from hf)).2.2
  have hR' : ∀ s : ℝ, HasDerivAt R (R' s) s := fun s => by
    have h1 : HasDerivAt (fun t => f (w + t)) (deriv f (w + s)) s := by
      simpa [Function.comp_def] using (hf.differentiable (by norm_num) (w + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add w)
    have h2 : HasDerivAt (fun t => t * deriv f w) (deriv f w) s := by
      simpa using (hasDerivAt_id s).mul_const (deriv f w)
    have h3 : HasDerivAt (fun t => t ^ 2 / 2 * iteratedDeriv 2 f w) (s * iteratedDeriv 2 f w) s := by
      have := (((hasDerivAt_pow 2 s).div_const 2).mul_const (iteratedDeriv 2 f w))
      refine this.congr_deriv ?_; push_cast; ring
    exact ((h1.sub_const _).sub h2).sub h3
  have hR'_bd : ∀ s : ℝ, |R' s| ≤ M * s ^ 2 / 2 := fun s => by
    have h2 := taylor_2_bound hM hf' (fun x => by
      have heq : iteratedDeriv 2 (deriv f) x = iteratedDeriv 3 f x := by
        rw [← iteratedDeriv_succ']
      rw [heq]; exact hbd x) w s
    have hd2 : deriv (deriv f) w = iteratedDeriv 2 f w := by simp [iteratedDeriv_succ]
    rwa [hd2] at h2
  have hcont : Continuous R' :=
    ((hf'.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (continuous_id.mul continuous_const)
  have hR_int : R h = ∫ s in (0 : ℝ)..h, R' s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hR' s) (hcont.intervalIntegrable 0 h)
    have h0 : R 0 = 0 := by simp [R]
    linarith
  rw [show f (w + h) - f w - h * deriv f w - h ^ 2 / 2 * iteratedDeriv 2 f w = R h from rfl, hR_int]
  rcases le_total 0 h with hh | hh
  · calc |∫ s in (0 : ℝ)..h, R' s|
        ≤ ∫ s in (0 : ℝ)..h, |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in (0 : ℝ)..h, (M / 2 * s ^ 2) := by
          refine intervalIntegral.integral_mono_on hh (hcont.abs.intervalIntegrable 0 h)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 h) fun s _ => by
              linarith [hR'_bd s]
      _ = M * |h| ^ 3 / 6 := by
          rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonneg hh]; norm_num; ring
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ s in h..(0 : ℝ), R' s|
        ≤ ∫ s in h..(0 : ℝ), |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in h..(0 : ℝ), (M / 2 * s ^ 2) := by
          refine intervalIntegral.integral_mono_on hh (hcont.abs.intervalIntegrable h 0)
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable h 0) fun s _ => by
              linarith [hR'_bd s]
      _ = M * |h| ^ 3 / 6 := by
          rw [intervalIntegral.integral_const_mul, integral_pow, abs_of_nonpos hh]; norm_num; ring

/-- **4th-order Taylor remainder bound** (by 1-step integration from `taylor_3_bound`). -/
lemma taylor_4_bound {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ContDiff ℝ 4 f)
    (hbd : ∀ x : ℝ, |iteratedDeriv 4 f x| ≤ M) (w h : ℝ) :
    |f (w + h) - f w - h * deriv f w - h ^ 2 / 2 * iteratedDeriv 2 f w - h ^ 3 / 6 * iteratedDeriv 3 f w| ≤
      M * h ^ 4 / 24 := by
  let R : ℝ → ℝ := fun s => f (w + s) - f w - s * deriv f w - s ^ 2 / 2 * iteratedDeriv 2 f w -
    s ^ 3 / 6 * iteratedDeriv 3 f w
  let R' : ℝ → ℝ := fun s => deriv f (w + s) - deriv f w - s * iteratedDeriv 2 f w -
    s ^ 2 / 2 * iteratedDeriv 3 f w
  have hf' : ContDiff ℝ 3 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((3 : ℕ) + 1) f from hf)).2.2
  have hR' : ∀ s : ℝ, HasDerivAt R (R' s) s := fun s => by
    have h1 : HasDerivAt (fun t => f (w + t)) (deriv f (w + s)) s := by
      simpa [Function.comp_def] using (hf.differentiable (by norm_num) (w + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add w)
    have h2 : HasDerivAt (fun t => t * deriv f w) (deriv f w) s := by
      simpa using (hasDerivAt_id s).mul_const (deriv f w)
    have h3 : HasDerivAt (fun t => t ^ 2 / 2 * iteratedDeriv 2 f w) (s * iteratedDeriv 2 f w) s := by
      have := (((hasDerivAt_pow 2 s).div_const 2).mul_const (iteratedDeriv 2 f w))
      refine this.congr_deriv ?_; push_cast; ring
    have h4 : HasDerivAt (fun t => t ^ 3 / 6 * iteratedDeriv 3 f w) (s ^ 2 / 2 * iteratedDeriv 3 f w) s := by
      have := (((hasDerivAt_pow 3 s).div_const 6).mul_const (iteratedDeriv 3 f w))
      refine this.congr_deriv ?_; push_cast; ring
    exact (((h1.sub_const _).sub h2).sub h3).sub h4
  have hR'_bd : ∀ s : ℝ, |R' s| ≤ M * |s| ^ 3 / 6 := fun s => by
    have h3 := taylor_3_bound hM hf' (fun x => by
      have heq : iteratedDeriv 3 (deriv f) x = iteratedDeriv 4 f x := by rw [← iteratedDeriv_succ']
      rw [heq]; exact hbd x) w s
    have hd2 : deriv (deriv f) w = iteratedDeriv 2 f w := by simp [iteratedDeriv_succ]
    have hd3 : iteratedDeriv 2 (deriv f) w = iteratedDeriv 3 f w := by rw [← iteratedDeriv_succ']
    rwa [hd2, hd3] at h3
  have hcont : Continuous R' :=
    (((hf'.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
      (continuous_id.mul continuous_const)).sub (((continuous_pow 2).div_const 2).mul continuous_const)
  have hR_int : R h = ∫ s in (0 : ℝ)..h, R' s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hR' s) (hcont.intervalIntegrable 0 h)
    have h0 : R 0 = 0 := by simp [R]
    linarith
  rw [show f (w + h) - f w - h * deriv f w - h ^ 2 / 2 * iteratedDeriv 2 f w -
      h ^ 3 / 6 * iteratedDeriv 3 f w = R h from rfl, hR_int]
  rcases le_total 0 h with hh | hh
  · calc |∫ s in (0 : ℝ)..h, R' s|
        ≤ ∫ s in (0 : ℝ)..h, |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in (0 : ℝ)..h, (M / 6 * s ^ 3) := by
          refine intervalIntegral.integral_mono_on hh (hcont.abs.intervalIntegrable 0 h)
            ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 h) fun s hs => by
              have := hR'_bd s; rw [abs_of_nonneg hs.1] at this; linarith
      _ = M * h ^ 4 / 24 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ s in h..(0 : ℝ), R' s|
        ≤ ∫ s in h..(0 : ℝ), |R' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ s in h..(0 : ℝ), (M / 6 * (-s ^ 3)) := by
          refine intervalIntegral.integral_mono_on hh (hcont.abs.intervalIntegrable h 0)
            ((continuous_const.mul (continuous_pow 3).neg).intervalIntegrable h 0) fun s hs => by
              have := hR'_bd s; rw [abs_of_nonpos hs.2] at this; linarith
      _ = M * h ^ 4 / 24 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, integral_pow]; norm_num; ring

/-- **Popoviciu Two-Point Log-MGF Bound (Global, No Smallness Assumption):**
    For all `p ∈ [0, 1]` and all `x, y : ℝ`,
    `0 ≤ log ((1 - p) * exp x + p * exp y) - ((1 - p) * x + p * y) ≤ (x - y)^2 / 8`. -/
lemma popoviciu_log_two_point_exp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℝ) :
    0 ≤ Real.log ((1 - p) * Real.exp x + p * Real.exp y) - ((1 - p) * x + p * y) ∧
    Real.log ((1 - p) * Real.exp x + p * Real.exp y) - ((1 - p) * x + p * y) ≤ (x - y) ^ 2 / 8 := by
  let g : ℝ → ℝ := fun s => Real.log ((1 - p) * Real.exp (s * x) + p * Real.exp (s * y))
  have hpos : ∀ s : ℝ, 0 < (1 - p) * Real.exp (s * x) + p * Real.exp (s * y) := fun s => by
    by_cases hp : p = 0
    · subst hp; simp [Real.exp_pos]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have h1 : 0 ≤ (1 - p) * Real.exp (s * x) := mul_nonneg (by linarith) (Real.exp_pos _).le
      have h2 : 0 < p * Real.exp (s * y) := mul_pos hp_pos (Real.exp_pos _)
      linarith
  let q : ℝ → ℝ := fun s => p * Real.exp (s * y) / ((1 - p) * Real.exp (s * x) + p * Real.exp (s * y))
  have hq01 : ∀ s : ℝ, 0 ≤ q s ∧ q s ≤ 1 := fun s => by
    dsimp [q]
    have hden := hpos s
    constructor
    · exact div_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) hden.le
    · rw [div_le_one hden]; linarith [mul_nonneg (show 0 ≤ 1 - p by linarith) (Real.exp_pos (s * x)).le]
  let g' : ℝ → ℝ := fun s => (1 - q s) * x + q s * y
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
    have h1 : HasDerivAt (fun t => (1 - p) * Real.exp (t * x) + p * Real.exp (t * y))
        ((1 - p) * (x * Real.exp (s * x)) + p * (y * Real.exp (s * y))) s := by
      have ha : HasDerivAt (fun t => Real.exp (t * x)) (x * Real.exp (s * x)) s :=
        ((hasDerivAt_mul_const x).exp).congr_deriv (by ring)
      have hb : HasDerivAt (fun t => Real.exp (t * y)) (y * Real.exp (s * y)) s :=
        ((hasDerivAt_mul_const y).exp).congr_deriv (by ring)
      exact (ha.const_mul (1 - p)).add (hb.const_mul p)
    have hlog := h1.log (hpos s).ne'
    refine hlog.congr_deriv ?_
    dsimp [g', q]
    set D : ℝ := (1 - p) * Real.exp (s * x) + p * Real.exp (s * y)
    have hden : D ≠ 0 := (hpos s).ne'
    have h1 : (1 - p) * Real.exp (s * x) = D - p * Real.exp (s * y) := by dsimp [D]; ring
    have h2 : (1 - p * Real.exp (s * y) / D) * x + p * Real.exp (s * y) / D * y =
        ((D - p * Real.exp (s * y)) * x + p * Real.exp (s * y) * y) / D := by field_simp [hden]
    rw [h2, ← h1]; ring
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (q s * (1 - q s) * (x - y) ^ 2) s := fun s => by
    have hnum : HasDerivAt (fun t => p * Real.exp (t * y)) (p * y * Real.exp (s * y)) s :=
      (((hasDerivAt_mul_const y).exp).const_mul p).congr_deriv (by ring)
    have hden : HasDerivAt (fun t => (1 - p) * Real.exp (t * x) + p * Real.exp (t * y))
        ((1 - p) * x * Real.exp (s * x) + p * y * Real.exp (s * y)) s := by
      have ha := ((hasDerivAt_mul_const (x := s) x).exp).const_mul (1 - p)
      have hb := ((hasDerivAt_mul_const (x := s) y).exp).const_mul p
      exact (ha.add hb).congr_deriv (by ring)
    have hq_d := hnum.div hden (hpos s).ne'
    have hg'_eq : g' = fun t => x + (y - x) * q t := by ext t; dsimp [g']; ring
    rw [hg'_eq]
    have h2 := (hq_d.const_mul (y - x)).const_add x
    refine h2.congr_deriv ?_
    dsimp [q]
    set D : ℝ := (1 - p) * Real.exp (s * x) + p * Real.exp (s * y)
    have hd : D ≠ 0 := (hpos s).ne'
    have h1 : (1 - p) * Real.exp (s * x) = D - p * Real.exp (s * y) := by dsimp [D]; ring
    have hL : (y - x) * ((p * y * Real.exp (s * y) * D - p * Real.exp (s * y) *
          ((1 - p) * x * Real.exp (s * x) + p * y * Real.exp (s * y))) / D ^ 2) =
        (p * Real.exp (s * y) * ((1 - p) * Real.exp (s * x)) * (x - y) ^ 2) / D ^ 2 := by
      rw [show D = (1 - p) * Real.exp (s * x) + p * Real.exp (s * y) from rfl]; ring
    have hR : p * Real.exp (s * y) / D * (1 - p * Real.exp (s * y) / D) * (x - y) ^ 2 =
        (p * Real.exp (s * y) * (D - p * Real.exp (s * y)) * (x - y) ^ 2) / D ^ 2 := by
      field_simp [hd]
    rw [hL, hR, ← h1]
  have hvar_bd : ∀ s : ℝ, 0 ≤ q s * (1 - q s) * (x - y) ^ 2 ∧
      q s * (1 - q s) * (x - y) ^ 2 ≤ (x - y) ^ 2 / 4 := fun s => by
    have ⟨h0, h1⟩ := hq01 s
    constructor
    · positivity
    · have hq4 : q s * (1 - q s) ≤ 1 / 4 := by nlinarith [sq_nonneg (q s - 1 / 2)]
      nlinarith [sq_nonneg (x - y)]
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = (1 - p) * x + p * y := by simp [g', q]
  have hg1 : g 1 = Real.log ((1 - p) * Real.exp x + p * Real.exp y) := by simp [g]
  have hg'_cont : Continuous g' := by
    have hq_cont : Continuous q := (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).div
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))))
      (fun s => (hpos s).ne')
    exact ((continuous_const.sub hq_cont).mul continuous_const).add (hq_cont.mul continuous_const)
  have hq_cont : Continuous q := (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).div
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))))
    (fun s => (hpos s).ne')
  have hg'_range : ∀ s ∈ Icc (0 : ℝ) 1, g' 0 ≤ g' s ∧ g' s ≤ g' 0 + s * ((x - y) ^ 2 / 4) := fun s hs => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun t _ => hg'_deriv t)
      (((hq_cont.mul (continuous_const.sub hq_cont)).mul continuous_const).intervalIntegrable 0 s)
    constructor
    · have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, q t * (1 - q t) * (x - y) ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun t _ => (hvar_bd t).1
      linarith
    · have hle : ∫ t in (0 : ℝ)..s, q t * (1 - q t) * (x - y) ^ 2 ≤ ∫ _t in (0 : ℝ)..s, ((x - y) ^ 2 / 4) :=
        intervalIntegral.integral_mono_on hs.1
          (((hq_cont.mul (continuous_const.sub hq_cont)).mul continuous_const).intervalIntegrable 0 s)
          intervalIntegrable_const fun t _ => (hvar_bd t).2
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      linarith
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hg_deriv s) (hg'_cont.intervalIntegrable 0 1)
  rw [hg1, hg0, sub_zero] at hftc_g
  rw [← hftc_g, ← hg'0]
  constructor
  · have hlo : ∫ _s in (0 : ℝ)..1, g' 0 ≤ ∫ s in (0 : ℝ)..1, g' s :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (hg'_cont.intervalIntegrable 0 1)
        fun s hs => (hg'_range s hs).1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hlo; linarith
  · have hhi : ∫ s in (0 : ℝ)..1, g' s ≤ ∫ s in (0 : ℝ)..1, (g' 0 + s * ((x - y) ^ 2 / 4)) :=
      intervalIntegral.integral_mono_on zero_le_one (hg'_cont.intervalIntegrable 0 1)
        ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
        fun s hs => (hg'_range s hs).2
    have heval : ∫ s in (0 : ℝ)..1, (g' 0 + s * ((x - y) ^ 2 / 4)) = g' 0 + (x - y) ^ 2 / 8 := by
      have hint2 : IntervalIntegrable (fun s : ℝ => s * ((x - y) ^ 2 / 4)) volume 0 1 :=
        (continuous_id.mul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        intervalIntegral.integral_mul_const, integral_id]
      ring
    linarith

/-! ## 2. Stein–Poisson Interpolation (`ψ(θ)`) & 3rd-Order Expansion -/

/-- Gaussian-smoothed function `gaussSmooth F σ w := ∫ z, gaussPdf z * F (w + σ * z)`. -/
noncomputable def gaussSmooth (F : ℝ → ℝ) (σ w : ℝ) : ℝ :=
  ∫ z : ℝ, gaussPdf z * F (w + σ * z)

/-- Stein–Poisson interpolation `ψ(θ)` between Gaussian (`θ = 0`) and Poisson (`θ = 1`). -/
noncomputable def poissonGaussInterp (F : ℝ → ℝ) (u r m θ : ℝ) : ℝ :=
  ∑' y : ℕ, poissonPmf (θ * u) y * gaussSmooth F (Real.sqrt ((1 - θ) * u) / r) (m + ((y : ℝ) - θ * u) / r)

/-- Basic linear-growth bound from bounded first derivative: `|F x| ≤ |F 0| + M * |x|`. -/
lemma abs_le_of_deriv_le {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hdiff : Differentiable ℝ F)
    (hbd : ∀ x : ℝ, |deriv F x| ≤ M) (x : ℝ) :
    |F x| ≤ |F 0| + M * |x| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := deriv F) (s := univ) (C := M)
    (fun t _ => (hdiff t).hasDerivAt.hasDerivWithinAt) (fun t _ => Real.norm_eq_abs _ ▸ hbd t)
    convex_univ (mem_univ 0) (mem_univ x)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have htri : |F x| ≤ |F x - F 0| + |F 0| := by
    calc |F x| = |(F x - F 0) + F 0| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

/-- Integrability of `z ↦ gaussPdf z * F (w + σ * z)` when `|F x| ≤ A + B * |x|`. -/
lemma integrable_gaussPdf_mul_linear {F : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF_cont : Continuous F) (hF_bd : ∀ x : ℝ, |F x| ≤ A + B * |x|) (σ w : ℝ) :
    Integrable (fun z : ℝ => gaussPdf z * F (w + σ * z)) volume := by
  have hq := integrable_gaussPdf_mul_quad (f := fun z => F (w + σ * z)) 0
    (A + B * |w| + B * |σ| + 1) (by positivity)
    (hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).measurable
    (fun z => by
      have h1 := hF_bd (w + σ * z)
      have htri : |w + σ * z| ≤ |w| + |σ| * |z| := by
        simpa [abs_mul] using abs_add_le w (σ * z)
      have hBtri : B * |w + σ * z| ≤ B * |w| + B * |σ| * |z| := by
        have := mul_le_mul_of_nonneg_left htri hB; linarith
      have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
      have hBσ : B * |σ| * |z| ≤ B * |σ| * (1 + z ^ 2) :=
        mul_le_mul_of_nonneg_left hz1 (mul_nonneg hB (abs_nonneg σ))
      nlinarith [sq_nonneg z, hA, mul_nonneg hB (abs_nonneg w)])
  exact hq.congr (Eventually.of_forall fun z => by dsimp only; rw [sub_zero])

/-- Derivatives of `gaussSmooth F σ` with respect to `w`:
    `iteratedDeriv k (gaussSmooth F σ) w = gaussSmooth (iteratedDeriv k F) σ w`. -/
lemma gaussSmooth_hasDerivAt_w {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_diff : Differentiable ℝ F) (hF'_cont : Continuous (deriv F))
    (hF'_bd : ∀ x : ℝ, |deriv F x| ≤ M) (σ w : ℝ) :
    HasDerivAt (gaussSmooth F σ) (gaussSmooth (deriv F) σ w) w := by
  have hF_bd : ∀ x : ℝ, |F x| ≤ |F 0| + M * |x| := abs_le_of_deriv_le hM hF_diff hF'_bd
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t z => gaussPdf z * F (t + σ * z))
    (F' := fun t z => gaussPdf z * deriv F (t + σ * z))
    (x₀ := w) (s := univ) (bound := fun z => M * gaussPdf z)
    univ_mem
    (Eventually.of_forall fun t => ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
      (hF_diff.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous hF_bd σ w)
    ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
      (hF'_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    (Eventually.of_forall fun z t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
      linarith [mul_le_mul_of_nonneg_left (hF'_bd (t + σ * z)) (gaussPdf_pos z).le])
    ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).const_mul M)
    (Eventually.of_forall fun z t _ => by
      have h1 : HasDerivAt (fun s => F (s + σ * z)) (deriv F (t + σ * z)) t := by
        simpa [Function.comp_def] using (hF_diff (t + σ * z)).hasDerivAt.comp t ((hasDerivAt_id t).add_const (σ * z))
      exact h1.const_mul (gaussPdf z))
  exact hd.2

lemma gaussSmooth_continuous_of_bounded {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF_cont : Continuous F) (hF_bd : ∀ x : ℝ, |F x| ≤ M) (σ : ℝ) :
    Continuous (gaussSmooth F σ) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun w z => gaussPdf z * F (w + σ * z))
    (bound := fun z => M * gaussPdf z)
    (fun w => ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
      (hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (fun w => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
      linarith [mul_le_mul_of_nonneg_left (hF_bd (w + σ * z)) (gaussPdf_pos z).le])
    ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).const_mul M)
    (Eventually.of_forall fun z => continuous_const.mul (hF_cont.comp (continuous_id.add continuous_const)))

lemma gaussSmooth_contDiff_w : ∀ (k : ℕ) {F : ℝ → ℝ} {M : ℝ}, 0 ≤ M →
    ContDiff ℝ (k + 1) F →
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M) →
    ∀ σ : ℝ,
      ContDiff ℝ (k + 1) (gaussSmooth F σ) ∧
      ∀ j ≤ k + 1, iteratedDeriv j (gaussSmooth F σ) = gaussSmooth (iteratedDeriv j F) σ := by
  intro k
  induction k with
  | zero =>
    intro F M hM hF hbd σ
    have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
    have hF'_cont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
    have hF'_bd : ∀ x : ℝ, |deriv F x| ≤ M := fun x => by
      simpa [iteratedDeriv_one] using hbd 1 le_rfl le_rfl x
    have hderiv : ∀ w : ℝ, HasDerivAt (gaussSmooth F σ) (gaussSmooth (deriv F) σ w) w :=
      fun w => gaussSmooth_hasDerivAt_w hM hF_diff hF'_cont hF'_bd σ w
    have hderiv_eq : deriv (gaussSmooth F σ) = gaussSmooth (deriv F) σ := by
      ext w; exact (hderiv w).deriv
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun w => (hderiv w).differentiableAt,
      hderiv_eq ▸ gaussSmooth_continuous_of_bounded hM hF'_cont hF'_bd σ⟩, ?_⟩
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp [iteratedDeriv_zero]
    · simp [iteratedDeriv_one, hderiv_eq]
  | succ k ih =>
    intro F M hM hF hbd σ
    have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
    have hF' : ContDiff ℝ (k + 1) (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
    have hF'_cont : Continuous (deriv F) := hF'.continuous
    have hF'_bd : ∀ x : ℝ, |deriv F x| ≤ M := fun x => by
      simpa [iteratedDeriv_one] using hbd 1 le_rfl (by omega) x
    have hderiv : ∀ w : ℝ, HasDerivAt (gaussSmooth F σ) (gaussSmooth (deriv F) σ w) w :=
      fun w => gaussSmooth_hasDerivAt_w hM hF_diff hF'_cont hF'_bd σ w
    have hderiv_eq : deriv (gaussSmooth F σ) = gaussSmooth (deriv F) σ := by
      ext w; exact (hderiv w).deriv
    have hbd' : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ x : ℝ, |iteratedDeriv j (deriv F) x| ≤ M := fun j hj1 hj2 x => by
      have heq : iteratedDeriv j (deriv F) x = iteratedDeriv (j + 1) F x :=
        congrFun (iteratedDeriv_succ' (f := F) (n := j)).symm x
      rw [heq]; exact hbd (j + 1) (by omega) (by omega) x
    obtain ⟨hcd', hiter'⟩ := ih hM hF' hbd' σ
    refine ⟨contDiff_succ_iff_deriv.mpr ⟨fun w => (hderiv w).differentiableAt, by simp, hderiv_eq ▸ hcd'⟩, ?_⟩
    intro j hj
    cases j with
    | zero => simp [iteratedDeriv_zero]
    | succ j =>
      rw [iteratedDeriv_succ', hderiv_eq, hiter' j (by omega)]
      congr 1; exact (iteratedDeriv_succ' (f := F) (n := j)).symm

set_option maxHeartbeats 800000 in
/-- **Heat-equation derivative of `θ ↦ gaussSmooth F (√((1-θ)u)/r) (m + (y - θ u)/r)` on `θ ∈ (0, 1)`:**
    Using `gaussian_stein_identity`, `∂_θ g_θ(w_y(θ)) = -(u / r) g_θ'(w_y(θ)) - (u / (2 r^2)) g_θ''(w_y(θ))`. -/
lemma gaussSmooth_heat_deriv {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 3 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (m : ℝ) (y : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    let σ : ℝ → ℝ := fun s => Real.sqrt ((1 - s) * u) / r
    let w : ℝ → ℝ := fun s => m + ((y : ℝ) - s * u) / r
    HasDerivAt (fun s => gaussSmooth F (σ s) (w s))
      (-(u / r) * gaussSmooth (deriv F) (σ θ) (w θ) -
        (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w θ)) θ := by
  intro σ w
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF' : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
  have hF'_diff : Differentiable ℝ (deriv F) := hF'.differentiable (by norm_num)
  have hF'' : ContDiff ℝ 1 (iteratedDeriv 2 F) := by
    have h1 : ContDiff ℝ 1 (deriv (deriv F)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv F) from hF')).2.2
    have h2 : iteratedDeriv 2 F = deriv (deriv F) := by ext x; simp [iteratedDeriv_succ]
    rwa [h2]
  have hF'_bd : ∀ x, |deriv F x| ≤ M := fun x => by simpa [iteratedDeriv_one] using hbd 1 le_rfl (by norm_num) x
  have hF''_bd : ∀ x, |iteratedDeriv 2 F x| ≤ M := fun x => hbd 2 (by norm_num) (by norm_num) x
  have hF_bd : ∀ x, |F x| ≤ |F 0| + M * |x| := abs_le_of_deriv_le hM hF_diff hF'_bd
  -- Choose a small interval `Ioo (θ / 2) ((1 + θ) / 2)` containing `θ` where `1 - s ≥ (1 - θ) / 2 > 0`:
  set s_lo : ℝ := θ / 2
  set s_hi : ℝ := (1 + θ) / 2
  have hmem_Ioo : θ ∈ Ioo s_lo s_hi := ⟨by dsimp [s_lo]; linarith [hθ.1], by dsimp [s_hi]; linarith [hθ.2]⟩
  have h1s_pos : ∀ s ∈ Ioo s_lo s_hi, (1 - θ) / 2 < 1 - s := fun s hs => by dsimp [s_hi] at hs; linarith [hs.2]
  have hσ_deriv : ∀ s ∈ Ioo s_lo s_hi,
      HasDerivAt σ (-(u / (2 * r * Real.sqrt ((1 - s) * u)))) s := by
    intro s hs
    have hpos : 0 < (1 - s) * u := mul_pos (by linarith [h1s_pos s hs, hθ.2]) hu
    have h1 : HasDerivAt (fun t => (1 - t) * u) (-u) s := by
      have := ((hasDerivAt_id s).const_sub 1).mul_const u
      refine this.congr_deriv ?_; ring
    have h2 := (h1.sqrt hpos.ne').div_const r
    refine h2.congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hpos).ne', hr.ne']
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (-(u / r)) s := fun s => by
    dsimp [w]
    have h1 : HasDerivAt (fun t => (y : ℝ) - t * u) (-u) s := by
      have := ((hasDerivAt_id s).mul_const u).const_sub (y : ℝ)
      refine this.congr_deriv ?_; ring
    exact ((h1.div_const r).const_add m).congr_deriv (by ring)
  -- Dominated differentiation under the integral on `Ioo s_lo s_hi`:
  set C_σ : ℝ := u / (2 * r * Real.sqrt (((1 - θ) / 2) * u))
  have hCσ_pos : 0 < C_σ := by
    dsimp [C_σ]; have : 0 < ((1 - θ) / 2) * u := mul_pos (by linarith [hθ.2]) hu; positivity
  let bound : ℝ → ℝ := fun z => gaussPdf z * M * (u / r + C_σ * |z|)
  have hbound_int : Integrable bound volume := by
    have hq := integrable_gaussPdf_mul_quad (f := fun z => M * (u / r + C_σ * |z|)) 0
      (M * (u / r + C_σ) + 1) (by positivity)
      (by fun_prop : Continuous fun z : ℝ => M * (u / r + C_σ * |z|)).measurable
      (fun z => by
        rw [abs_of_nonneg (by positivity)]
        have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
        have hMC : M * C_σ * |z| ≤ M * C_σ * (1 + z ^ 2) :=
          mul_le_mul_of_nonneg_left hz1 (mul_nonneg hM hCσ_pos.le)
        have hMur : 0 ≤ M * (u / r) := mul_nonneg hM (div_nonneg hu.le hr.le)
        nlinarith [sq_nonneg z, hMC, hMur])
    exact hq.congr (Eventually.of_forall fun z => by dsimp [bound]; simp; ring)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun s z => gaussPdf z * F (w s + σ s * z))
    (F' := fun s z => gaussPdf z * deriv F (w s + σ s * z) * (-(u / r) - (u / (2 * r * Real.sqrt ((1 - s) * u))) * z))
    (x₀ := θ) (s := Ioo s_lo s_hi) (bound := bound)
    (isOpen_Ioo.mem_nhds hmem_Ioo)
    (Eventually.of_forall fun s => ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
      (hF_diff.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous hF_bd (σ θ) (w θ))
    (((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
      (hF'.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
      (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
    (Eventually.of_forall fun z s hs => by
      dsimp only [bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussPdf_pos z)]
      have hsq_ge : Real.sqrt (((1 - θ) / 2) * u) ≤ Real.sqrt ((1 - s) * u) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (h1s_pos s hs).le hu.le)
      have hsq_pos : 0 < Real.sqrt (((1 - θ) / 2) * u) := Real.sqrt_pos.mpr (mul_pos (by linarith [hθ.2]) hu)
      have hsq_s_pos : 0 < Real.sqrt ((1 - s) * u) := lt_of_lt_of_le hsq_pos hsq_ge
      have hσ_le : u / (2 * r * Real.sqrt ((1 - s) * u)) ≤ C_σ := by
        dsimp [C_σ]
        exact div_le_div_of_nonneg_left hu.le (by positivity) (by nlinarith)
      have htri : |-(u / r) - u / (2 * r * Real.sqrt ((1 - s) * u)) * z| ≤ u / r + C_σ * |z| := by
        calc |-(u / r) - u / (2 * r * Real.sqrt ((1 - s) * u)) * z|
            ≤ |-(u / r)| + |u / (2 * r * Real.sqrt ((1 - s) * u)) * z| := abs_sub _ _
          _ = u / r + (u / (2 * r * Real.sqrt ((1 - s) * u))) * |z| := by
              rw [abs_neg, abs_of_pos (div_pos hu hr), abs_mul, abs_of_pos (div_pos hu (mul_pos (mul_pos two_pos hr) hsq_s_pos))]
          _ ≤ u / r + C_σ * |z| := add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ_le (abs_nonneg z))
      calc gaussPdf z * |deriv F (w s + σ s * z)| * |-(u / r) - u / (2 * r * Real.sqrt ((1 - s) * u)) * z|
          ≤ gaussPdf z * M * (u / r + C_σ * |z|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le) htri (abs_nonneg _)
              (mul_nonneg (gaussPdf_pos z).le hM))
    hbound_int
    (Eventually.of_forall fun z s hs => by
      have harg : HasDerivAt (fun t => w t + σ t * z)
          (-(u / r) - u / (2 * r * Real.sqrt ((1 - s) * u)) * z) s := by
        have h1 := (hw_deriv s).add ((hσ_deriv s hs).mul_const z)
        refine h1.congr_deriv ?_; ring
      have hcomp := (hF_diff (w s + σ s * z)).hasDerivAt.comp s harg
      exact (hcomp.const_mul (gaussPdf z)).congr_deriv (by ring))
  -- Apply `gaussian_stein_identity` to simplify the `z`-term!
  have hstein : ∫ z : ℝ, z * deriv F (w θ + σ θ * z) * gaussPdf z =
      σ θ * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w θ) := by
    have hH := gaussian_stein_identity (H := fun z => deriv F (w θ + σ θ * z))
      (H' := fun z => σ θ * iteratedDeriv 2 F (w θ + σ θ * z))
      (C := (1 + |σ θ|) * M) (by positivity)
      (fun z => by
        have h1 : HasDerivAt (fun t => w θ + σ θ * t) (σ θ) z := by
          simpa using ((hasDerivAt_id z).const_mul (σ θ)).const_add (w θ)
        have h2 := (hF'_diff (w θ + σ θ * z)).hasDerivAt.comp z h1
        have hd2 : deriv (deriv F) (w θ + σ θ * z) = iteratedDeriv 2 F (w θ + σ θ * z) := by
          simp [iteratedDeriv_succ]
        rw [hd2] at h2
        exact h2.congr_deriv (by ring))
      (hF'.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
      (continuous_const.mul (hF''.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))))
      (fun z => by
        have h1 : M ≤ (1 + |σ θ|) * M := by nlinarith [abs_nonneg (σ θ), hM]
        have h2 : 0 ≤ (1 + |σ θ|) * M := by positivity
        exact (hF'_bd _).trans (by nlinarith [sq_nonneg z]))
      (fun z => by
        rw [abs_mul]
        have h1 : |σ θ| * M ≤ (1 + |σ θ|) * M := by nlinarith [abs_nonneg (σ θ), hM]
        have h2 : 0 ≤ (1 + |σ θ|) * M := by positivity
        exact (mul_le_mul_of_nonneg_left (hF''_bd _) (abs_nonneg _)).trans
          (by nlinarith [sq_nonneg z]))
    rw [hH]; unfold gaussSmooth
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  have h1θ : 0 < (1 - θ) * u := mul_pos (by linarith [hθ.2]) hu
  have hprod_σ : (u / (2 * r * Real.sqrt ((1 - θ) * u))) * σ θ = u / (2 * r ^ 2) := by
    dsimp [σ]
    have hsq := (Real.sqrt_pos.mpr h1θ).ne'
    field_simp [hsq, hr.ne']
    rw [div_self (Real.sqrt_pos.mpr (by linarith)).ne']
  have hint_a : Integrable (fun z : ℝ => -(u / r) * (gaussPdf z * deriv F (w θ + σ θ * z))) volume :=
    ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).const_mul M).mono'
      ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
        (hF'.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
        exact (mul_le_mul_of_nonneg_left (hF'_bd (w θ + σ θ * z)) (gaussPdf_pos z).le).trans_eq (mul_comm _ _)) |>.const_mul _
  have hint_b : Integrable (fun z : ℝ => (u / (2 * r * Real.sqrt ((1 - θ) * u))) * (z * deriv F (w θ + σ θ * z) * gaussPdf z)) volume := by
    have hq := integrable_gaussPdf_mul_quad (f := fun z => z * deriv F (w θ + σ θ * z)) 0 (M + 1) (by linarith)
      (continuous_id.mul (hF'.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).measurable
      (fun z => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hF'_bd _) (abs_nonneg z)).trans (by nlinarith [sq_nonneg (|z| - 1), sq_abs z, hM]))
    exact (hq.congr (Eventually.of_forall fun z => by simp [mul_comm])).const_mul _
  have heval : ∫ z : ℝ, gaussPdf z * deriv F (w θ + σ θ * z) * (-(u / r) - u / (2 * r * Real.sqrt ((1 - θ) * u)) * z) =
      -(u / r) * gaussSmooth (deriv F) (σ θ) (w θ) -
        (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w θ) := by
    have hsplit : (fun z : ℝ => gaussPdf z * deriv F (w θ + σ θ * z) * (-(u / r) - u / (2 * r * Real.sqrt ((1 - θ) * u)) * z)) =
        fun z => -(u / r) * (gaussPdf z * deriv F (w θ + σ θ * z)) -
          (u / (2 * r * Real.sqrt ((1 - θ) * u))) * (z * deriv F (w θ + σ θ * z) * gaussPdf z) := by
      ext z; ring
    rw [hsplit, integral_sub hint_a hint_b, integral_const_mul, integral_const_mul, hstein,
      ← mul_assoc, hprod_σ]; rfl
  exact heval ▸ hd.2

set_option maxHeartbeats 800000 in
/-- **Stein–Poisson Interpolation Derivative & 3rd-Order Bound (`θ ∈ [0, 1]`):**
    For `ContDiff ℝ 3 F` with bounded derivatives `1..3` (`|F^{(j)}| ≤ M`), `0 < u`, `0 < r`:
    1. `poissonGaussInterp F u r m` is continuous on `Icc 0 1`;
    2. For every `θ ∈ Ioo 0 1`, `HasDerivAt (poissonGaussInterp F u r m) (u * ∑' y, poissonPmf (θ * u) y * R_3(θ, y)) θ`
       where `R_3(θ, y) = g_θ(w_y + 1/r) - g_θ(w_y) - (1/r) g_θ'(w_y) - (1/(2 r^2)) g_θ''(w_y)`;
    3. For every `θ ∈ Icc 0 1`, `|poissonGaussInterp F u r m θ - poissonGaussInterp F u r m 0| ≤ θ * (u * M / (6 * r ^ 3))`. -/
theorem stein_poisson_interp_core {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 3 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (m : ℝ) :
    ContinuousOn (poissonGaussInterp F u r m) (Icc 0 1) ∧
    (∀ θ ∈ Ioo (0 : ℝ) 1,
      let σ := Real.sqrt ((1 - θ) * u) / r
      let w : ℕ → ℝ := fun y => m + ((y : ℝ) - θ * u) / r
      HasDerivAt (poissonGaussInterp F u r m)
        (u * ∑' y : ℕ, poissonPmf (θ * u) y *
          (gaussSmooth F σ (w y + 1 / r) - gaussSmooth F σ (w y) -
            (1 / r) * gaussSmooth (deriv F) σ (w y) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) σ (w y))) θ) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      |poissonGaussInterp F u r m θ - poissonGaussInterp F u r m 0| ≤ θ * (u * M / (6 * r ^ 3))) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF'_bd : ∀ x, |deriv F x| ≤ M := fun x => by simpa [iteratedDeriv_one] using hbd 1 le_rfl (by norm_num) x
  have hF''_bd : ∀ x, |iteratedDeriv 2 F x| ≤ M := fun x => hbd 2 (by norm_num) (by norm_num) x
  have hF_bd : ∀ x, |F x| ≤ |F 0| + M * |x| := abs_le_of_deriv_le hM hF_diff hF'_bd
  let σ : ℝ → ℝ := fun s => Real.sqrt ((1 - s) * u) / r
  let w : ℕ → ℝ → ℝ := fun y s => m + ((y : ℝ) - s * u) / r
  let g : ℕ → ℝ → ℝ := fun y s => poissonPmf (s * u) y * gaussSmooth F (σ s) (w y s)
  -- Uniform linear bound on `|gaussSmooth F (σ s) (w y s)|` for `s ∈ Icc 0 1`:
  set C_g : ℝ := |F 0| + M * (|m| + u / r + Real.sqrt u / r) + 1
  have hCg_pos : 0 < C_g := by positivity
  have hg_smooth_bd : ∀ y : ℕ, ∀ s ∈ Icc (0 : ℝ) 1,
      |gaussSmooth F (σ s) (w y s)| ≤ C_g + (M / r) * (y : ℝ) := by
    intro y s hs
    unfold gaussSmooth
    have hσ_le : |σ s| ≤ Real.sqrt u / r := by
      dsimp [σ]
      rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2, hu])) hr.le
    have hw_le : |w y s| ≤ |m| + (y : ℝ) / r + u / r := by
      dsimp [w]
      calc |m + ((y : ℝ) - s * u) / r| ≤ |m| + |((y : ℝ) - s * u) / r| := abs_add_le _ _
        _ = |m| + |(y : ℝ) - s * u| / r := by rw [abs_div, abs_of_pos hr]
        _ ≤ |m| + ((y : ℝ) + u) / r := by
            gcongr
            calc |(y : ℝ) - s * u| ≤ |(y : ℝ)| + |s * u| := abs_sub _ _
              _ = (y : ℝ) + s * u := by rw [abs_of_nonneg (Nat.cast_nonneg y), abs_of_nonneg (mul_nonneg hs.1 hu.le)]
              _ ≤ (y : ℝ) + u := by nlinarith [hs.2, hu]
        _ = |m| + (y : ℝ) / r + u / r := by ring
    have hint_lin : Integrable (fun z : ℝ => gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|)) volume := by
      have hMsr : 0 ≤ M * (Real.sqrt u / r) := mul_nonneg hM (div_nonneg (Real.sqrt_nonneg u) hr.le)
      have hq := integrable_gaussPdf_mul_quad (f := fun z => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|) 0
        (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) + 1) (by positivity)
        (by fun_prop : Continuous fun z : ℝ => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|).measurable
        (fun z => by
          rw [abs_of_nonneg (by positivity)]
          have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
          have h1 := mul_le_mul_of_nonneg_left hz1 hMsr
          have hC0 : 0 ≤ |F 0| + M * (|m| + (y : ℝ) / r + u / r) := by positivity
          nlinarith [sq_nonneg z, h1, hC0])
      exact hq.congr (Eventually.of_forall fun z => by simp)
    calc |∫ z : ℝ, gaussPdf z * F (w y s + σ s * z)|
        ≤ ∫ z : ℝ, |gaussPdf z * F (w y s + σ s * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|) := by
          refine integral_mono (integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous hF_bd (σ s) (w y s)).abs
            hint_lin fun z => ?_
          rw [abs_mul, abs_of_pos (gaussPdf_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
          have h1 := hF_bd (w y s + σ s * z)
          have htri : |w y s + σ s * z| ≤ |w y s| + |σ s| * |z| := by simpa [abs_mul] using abs_add_le (w y s) (σ s * z)
          have h2 : |σ s| * |z| ≤ (Real.sqrt u / r) * |z| := mul_le_mul_of_nonneg_right hσ_le (abs_nonneg z)
          have h3 : M * |w y s + σ s * z| ≤ M * ((|m| + (y : ℝ) / r + u / r) + (Real.sqrt u / r) * |z|) :=
            mul_le_mul_of_nonneg_left (htri.trans (add_le_add hw_le h2)) hM
          linarith
      _ ≤ ∫ z : ℝ, gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2)) := by
          have hMsr : 0 ≤ M * (Real.sqrt u / r) := mul_nonneg hM (div_nonneg (Real.sqrt_nonneg u) hr.le)
          have hint_q : Integrable (fun z : ℝ => gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2))) volume := by
            have hq := integrable_gaussPdf_mul_quad (f := fun z => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2)) 0
              (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) + 1) (by positivity)
              (by fun_prop : Continuous fun z : ℝ => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2)).measurable
              (fun z => by
                rw [abs_of_nonneg (by positivity)]
                have h1 : M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2) ≤ M * (Real.sqrt u / r) * (1 + z ^ 2) :=
                  mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) hMsr
                have hC0 : 0 ≤ |F 0| + M * (|m| + (y : ℝ) / r + u / r) := by positivity
                nlinarith [sq_nonneg z, h1, hC0])
            exact hq.congr (Eventually.of_forall fun z => by simp)
          refine integral_mono hint_lin hint_q fun z => ?_
          refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
          have hz1 : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
          linarith [mul_le_mul_of_nonneg_left hz1 hMsr]
      _ = |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) := by
          have hsplit : (fun z : ℝ => gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * ((1 + z ^ 2) / 2))) =
              fun z => (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) / 2) * gaussPdf z +
                (M * (Real.sqrt u / r) / 2) * (z ^ 2 * gaussPdf z) := by ext z; ring
          have hg_int : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
          have hg2_int : Integrable (fun z : ℝ => z ^ 2 * gaussPdf z) volume := by
            have hq := integrable_gaussPdf_mul_quad (f := fun z => z ^ 2) 0 1 zero_le_one
              (by fun_prop : Continuous fun z : ℝ => z ^ 2).measurable
              (fun z => by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith)
            exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
          rw [hsplit, integral_add (hg_int.const_mul _) (hg2_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_gaussPdf_eq_one, integral_sq_mul_gaussPdf_eq_one]
          ring
      _ ≤ C_g + (M / r) * (y : ℝ) := by
          dsimp [C_g]; linarith [show M * (|m| + (y : ℝ) / r + u / r) = M * (|m| + u / r) + (M / r) * (y : ℝ) by ring]
  -- Part 1: `ContinuousOn (poissonGaussInterp F u r m) (Icc 0 1)` via `continuousOn_tsum`:
  have hM_sum : Summable (fun y : ℕ => (u ^ y / (y.factorial : ℝ)) * (C_g + (M / r) * (y : ℝ))) := by
    have h1 : Summable (fun y : ℕ => u ^ y / (y.factorial : ℝ)) := Real.summable_pow_div_factorial u
    have h2 : Summable (fun y : ℕ => (y : ℝ) * (u ^ y / (y.factorial : ℝ))) := by
      have := (poissonPmf_hasSum_mean hu.le).summable.mul_left (Real.exp u)
      refine this.congr fun y => ?_; unfold poissonPmf
      have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp u * (Real.exp (-u) * u ^ y / (y.factorial : ℝ) * (y : ℝ))
          = (Real.exp u * Real.exp (-u)) * ((y : ℝ) * (u ^ y / (y.factorial : ℝ))) := by ring
        _ = (y : ℝ) * (u ^ y / (y.factorial : ℝ)) := by rw [he, one_mul]
    refine ((h1.mul_right C_g).add (h2.mul_left (M / r))).congr fun y => by ring
  have hcont_on : ContinuousOn (poissonGaussInterp F u r m) (Icc 0 1) := by
    refine continuousOn_tsum (f := g) (u := fun y : ℕ => (u ^ y / (y.factorial : ℝ)) * (C_g + (M / r) * (y : ℝ)))
      (fun y => ?_) hM_sum (fun y s hs => ?_)
    · -- Continuity of `s ↦ poissonPmf (s * u) y * gaussSmooth F (σ s) (w y s)` on `Icc 0 1`:
      have hp_cont : ContinuousOn (fun s => poissonPmf (s * u) y) (Icc 0 1) := by
        unfold poissonPmf; exact (by fun_prop : Continuous _).continuousOn
      have hgs_cont : ContinuousOn (fun s => gaussSmooth F (σ s) (w y s)) (Icc 0 1) := by
        refine MeasureTheory.continuousOn_of_dominated
          (F := fun s z => gaussPdf z * F (w y s + σ s * z))
          (bound := fun z => gaussPdf z * (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|))
          (fun s _ => ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF_diff.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
          (fun s hs => Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
            have h1 := hF_bd (w y s + σ s * z)
            have hσ_le : |σ s| ≤ Real.sqrt u / r := by
              dsimp [σ]; rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)]
              exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2, hu])) hr.le
            have hw_le : |w y s| ≤ |m| + (y : ℝ) / r + u / r := by
              dsimp [w]
              calc |m + ((y : ℝ) - s * u) / r| ≤ |m| + |(y : ℝ) - s * u| / r := by
                    simpa [abs_div, abs_of_pos hr] using abs_add_le m (((y : ℝ) - s * u) / r)
                _ ≤ |m| + ((y : ℝ) + u) / r := by
                    gcongr
                    calc |(y : ℝ) - s * u| ≤ (y : ℝ) + s * u := by
                          simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y), abs_of_nonneg (mul_nonneg hs.1 hu.le)] using abs_sub (y : ℝ) (s * u)
                      _ ≤ (y : ℝ) + u := by nlinarith [hs.2, hu]
                _ = |m| + (y : ℝ) / r + u / r := by ring
            have htri : |w y s + σ s * z| ≤ |w y s| + |σ s| * |z| := by simpa [abs_mul] using abs_add_le (w y s) (σ s * z)
            have h2 : |σ s| * |z| ≤ (Real.sqrt u / r) * |z| := mul_le_mul_of_nonneg_right hσ_le (abs_nonneg z)
            have h3 : M * |w y s + σ s * z| ≤ M * ((|m| + (y : ℝ) / r + u / r) + (Real.sqrt u / r) * |z|) :=
              mul_le_mul_of_nonneg_left (htri.trans (add_le_add hw_le h2)) hM
            linarith)
          (by
            have hMsr : 0 ≤ M * (Real.sqrt u / r) := mul_nonneg hM (div_nonneg (Real.sqrt_nonneg u) hr.le)
            have hq := integrable_gaussPdf_mul_quad (f := fun z => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|) 0
              (|F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) + 1) (by positivity)
              (by fun_prop : Continuous fun z : ℝ => |F 0| + M * (|m| + (y : ℝ) / r + u / r) + M * (Real.sqrt u / r) * |z|).measurable
              (fun z => by
                rw [abs_of_nonneg (by positivity)]
                have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
                have h1 := mul_le_mul_of_nonneg_left hz1 hMsr
                have hC0 : 0 ≤ |F 0| + M * (|m| + (y : ℝ) / r + u / r) := by positivity
                nlinarith [sq_nonneg z, h1, hC0])
            exact hq.congr (Eventually.of_forall fun z => by simp))
          (Eventually.of_forall fun z => continuousOn_const.mul
            (hF_diff.continuous.comp_continuousOn
              ((continuous_const.add ((continuous_const.sub (continuous_id.mul continuous_const)).div_const r)).continuousOn.add
                ((((Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).mul continuous_const)).div_const r)).continuousOn.mul continuousOn_const))))
      exact hp_cont.mul hgs_cont
    · change ‖poissonPmf (s * u) y * gaussSmooth F (σ s) (w y s)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hs.1 hu.le) y)]
      have hp_le : poissonPmf (s * u) y ≤ u ^ y / (y.factorial : ℝ) := by
        unfold poissonPmf
        have he1 : Real.exp (-(s * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hu])
        have hpow : (s * u) ^ y ≤ u ^ y := pow_le_pow_left₀ (mul_nonneg hs.1 hu.le) (by nlinarith [hs.2, hu]) y
        calc Real.exp (-(s * u)) * (s * u) ^ y / (y.factorial : ℝ)
            ≤ 1 * u ^ y / (y.factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul he1 hpow (pow_nonneg (mul_nonneg hs.1 hu.le) y) zero_le_one) (Nat.cast_nonneg _)
          _ = u ^ y / (y.factorial : ℝ) := by rw [one_mul]
      exact mul_le_mul hp_le (hg_smooth_bd y s hs) (abs_nonneg _) (by positivity)
  -- Part 2: `HasDerivAt (poissonGaussInterp F u r m) ... θ` for every `θ ∈ Ioo 0 1`:
  have hderiv_Ioo : ∀ θ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (poissonGaussInterp F u r m)
        (u * ∑' y : ℕ, poissonPmf (θ * u) y *
          (gaussSmooth F (σ θ) (w y θ + 1 / r) - gaussSmooth F (σ θ) (w y θ) -
            (1 / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ))) θ := by
    intro θ hθ
    -- Derivative of `s ↦ poissonPmf (s * u) y`:
    have hp_deriv : ∀ y : ℕ, ∀ s : ℝ,
        HasDerivAt (fun t => poissonPmf (t * u) y)
          (u * ((if y = 0 then 0 else poissonPmf (s * u) (y - 1)) - poissonPmf (s * u) y)) s := by
      intro y s
      unfold poissonPmf
      cases y with
      | zero =>
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte, zero_sub]
        have h1 : HasDerivAt (fun t => -(t * u)) (-u) s :=
          ((hasDerivAt_mul_const u).neg).congr_deriv (by ring)
        exact h1.exp.congr_deriv (by ring)
      | succ y =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have h1 : HasDerivAt (fun t => Real.exp (-(t * u))) (-u * Real.exp (-(s * u))) s :=
          (((hasDerivAt_mul_const u).neg).exp).congr_deriv (by dsimp only [Pi.neg_apply]; ring)
        have h2 : HasDerivAt (fun t => (t * u) ^ (y + 1)) (((y + 1 : ℕ) : ℝ) * (s * u) ^ y * u) s := by
          have := (hasDerivAt_mul_const (x := s) u).pow (y + 1)
          refine this.congr_deriv ?_; push_cast; ring
        have h3 := (h1.mul h2).div_const ((y + 1).factorial : ℝ)
        refine h3.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne1 : ((y + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero y)
        have hne2 : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
        field_simp [hne1, hne2]; ring
    let g' : ℕ → ℝ → ℝ := fun y s =>
      u * ((if y = 0 then 0 else poissonPmf (s * u) (y - 1)) - poissonPmf (s * u) y) * gaussSmooth F (σ s) (w y s) +
      poissonPmf (s * u) y *
        (-(u / r) * gaussSmooth (deriv F) (σ s) (w y s) -
          (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ s) (w y s))
    have hg_deriv : ∀ y : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g y) (g' y s) s := fun y s hs =>
      (hp_deriv y s).mul (gaussSmooth_heat_deriv hM hF hbd hu hr m y hs)
    -- Uniform summable bound on `‖g' y s‖` for `s ∈ Ioo 0 1`:
    let U_bd : ℕ → ℝ := fun y =>
      u * ((if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) + u ^ y / (y.factorial : ℝ)) * (C_g + (M / r) * (y : ℝ)) +
      (u ^ y / (y.factorial : ℝ)) * ((u / r + u / (2 * r ^ 2)) * M)
    have hU_sum : Summable U_bd := by
      have hshift : Summable (fun y : ℕ => (if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) * (C_g + (M / r) * (y : ℝ))) := by
        rw [← summable_nat_add_iff 1]
        have h1 := Real.summable_pow_div_factorial u
        have h2 : Summable (fun y : ℕ => (y : ℝ) * (u ^ y / (y.factorial : ℝ))) := by
          have := (poissonPmf_hasSum_mean hu.le).summable.mul_left (Real.exp u)
          refine this.congr fun y => ?_; unfold poissonPmf
          have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc Real.exp u * (Real.exp (-u) * u ^ y / (y.factorial : ℝ) * (y : ℝ))
              = (Real.exp u * Real.exp (-u)) * ((y : ℝ) * (u ^ y / (y.factorial : ℝ))) := by ring
            _ = (y : ℝ) * (u ^ y / (y.factorial : ℝ)) := by rw [he, one_mul]
        refine ((h1.mul_right (C_g + M / r)).add (h2.mul_left (M / r))).congr fun y => ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
      have h3 : Summable (fun y : ℕ => (u ^ y / (y.factorial : ℝ)) * ((u / r + u / (2 * r ^ 2)) * M)) :=
        (Real.summable_pow_div_factorial u).mul_right _
      refine (((hshift.add hM_sum).mul_left u).add h3).congr fun y => by dsimp [U_bd]; ring
    have hg'_bd : ∀ y : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1, ‖g' y s‖ ≤ U_bd y := by
      intro y s hs
      have hp_le : ∀ k : ℕ, poissonPmf (s * u) k ≤ u ^ k / (k.factorial : ℝ) := fun k => by
        unfold poissonPmf
        have he1 : Real.exp (-(s * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hu])
        have hpow : (s * u) ^ k ≤ u ^ k := pow_le_pow_left₀ (mul_nonneg hs.1.le hu.le) (by nlinarith [hs.2, hu]) k
        calc Real.exp (-(s * u)) * (s * u) ^ k / (k.factorial : ℝ)
            ≤ 1 * u ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul he1 hpow (pow_nonneg (mul_nonneg hs.1.le hu.le) k) zero_le_one) (Nat.cast_nonneg _)
          _ = u ^ k / (k.factorial : ℝ) := by rw [one_mul]
      have hgs1 : |gaussSmooth (deriv F) (σ s) (w y s)| ≤ M := by
        unfold gaussSmooth
        have hF'_cd : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
        calc |∫ z : ℝ, gaussPdf z * deriv F (w y s + σ s * z)|
            ≤ ∫ z : ℝ, |gaussPdf z * deriv F (w y s + σ s * z)| := abs_integral_le_integral_abs
          _ ≤ ∫ z : ℝ, gaussPdf z * M := by
              refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
              · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
                  ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                    (hF'_cd.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
                  (Eventually.of_forall fun z => by
                    dsimp only [Pi.mul_apply, Function.comp_apply]
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                    exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le)).abs
              · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le
          _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
      have hgs2 : |gaussSmooth (iteratedDeriv 2 F) (σ s) (w y s)| ≤ M := by
        unfold gaussSmooth
        have hF2_cont : Continuous (iteratedDeriv 2 F) := by
          have h1 : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
          have h1' : ContDiff ℝ 1 (deriv (deriv F)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) _ from h1)).2.2
          have h2 : iteratedDeriv 2 F = deriv (deriv F) := by ext x; simp [iteratedDeriv_succ]
          rw [h2]; exact h1'.continuous
        calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 2 F (w y s + σ s * z)|
            ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 2 F (w y s + σ s * z)| := abs_integral_le_integral_abs
          _ ≤ ∫ z : ℝ, gaussPdf z * M := by
              refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
              · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
                  ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                    (hF2_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
                  (Eventually.of_forall fun z => by
                    dsimp only [Pi.mul_apply, Function.comp_apply]
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                    exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le)).abs
              · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le
          _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
      dsimp only [g', U_bd]; rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hu]
        have h1 : |(if y = 0 then 0 else poissonPmf (s * u) (y - 1)) - poissonPmf (s * u) y| ≤
            (if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) + u ^ y / (y.factorial : ℝ) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · split_ifs
            · simp
            · rw [abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hs.1.le hu.le) _)]; exact hp_le _
          · rw [abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hs.1.le hu.le) _)]; exact hp_le _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hu.le) (hg_smooth_bd y s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hs.1.le hu.le) y)]
        have h2 : |-(u / r) * gaussSmooth (deriv F) (σ s) (w y s) -
            (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ s) (w y s)| ≤ (u / r + u / (2 * r ^ 2)) * M := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos (div_pos hu hr), abs_mul, abs_of_pos (by positivity : 0 < u / (2 * r ^ 2))]
          have ha := mul_le_mul_of_nonneg_left hgs1 (div_pos hu hr).le
          have hb := mul_le_mul_of_nonneg_left hgs2 (show 0 ≤ u / (2 * r ^ 2) by positivity)
          linarith
        exact mul_le_mul (hp_le y) h2 (abs_nonneg _) (by positivity)
    have hg0_sum : Summable (fun y => g y θ) := by
      refine Summable.of_norm_bounded hM_sum fun y => ?_
      change ‖poissonPmf (θ * u) y * gaussSmooth F (σ θ) (w y θ)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hθ.1.le hu.le) y)]
      have hp_le : poissonPmf (θ * u) y ≤ u ^ y / (y.factorial : ℝ) := by
        unfold poissonPmf
        have he1 : Real.exp (-(θ * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hθ.1, hu])
        have hpow : (θ * u) ^ y ≤ u ^ y := pow_le_pow_left₀ (mul_nonneg hθ.1.le hu.le) (by nlinarith [hθ.2, hu]) y
        calc Real.exp (-(θ * u)) * (θ * u) ^ y / (y.factorial : ℝ)
            ≤ 1 * u ^ y / (y.factorial : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul he1 hpow (pow_nonneg (mul_nonneg hθ.1.le hu.le) y) zero_le_one) (Nat.cast_nonneg _)
          _ = u ^ y / (y.factorial : ℝ) := by rw [one_mul]
      exact mul_le_mul hp_le (hg_smooth_bd y θ ⟨hθ.1.le, hθ.2.le⟩) (abs_nonneg _) (by positivity)
    have htsum_d := hasDerivAt_tsum_of_isPreconnected hU_sum isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bd hθ hg0_sum hθ
    -- Simplify `∑' y, g' y θ` by shifting the `(if y = 0 then 0 else poissonPmf (θ * u) (y - 1))` term by 1!
    have hshift_eq : ∑' y : ℕ, g' y θ =
        u * ∑' y : ℕ, poissonPmf (θ * u) y *
          (gaussSmooth F (σ θ) (w y θ + 1 / r) - gaussSmooth F (σ θ) (w y θ) -
            (1 / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ)) := by
      have hs_prev : Summable (fun y : ℕ => u * (if y = 0 then 0 else poissonPmf (θ * u) (y - 1)) * gaussSmooth F (σ θ) (w y θ)) := by
        refine Summable.of_norm_bounded (hU_sum) fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu]
        have h1 : |if y = 0 then 0 else poissonPmf (θ * u) (y - 1)| ≤
            (if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) + u ^ y / (y.factorial : ℝ) := by
          split_ifs
          · simp; positivity
          · rw [abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hθ.1.le hu.le) _)]
            have hp_le : poissonPmf (θ * u) (y - 1) ≤ u ^ (y - 1) / ((y - 1).factorial : ℝ) := by
              unfold poissonPmf
              have he1 : Real.exp (-(θ * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hθ.1, hu])
              have hpow : (θ * u) ^ (y - 1) ≤ u ^ (y - 1) := pow_le_pow_left₀ (mul_nonneg hθ.1.le hu.le) (by nlinarith [hθ.2, hu]) _
              calc Real.exp (-(θ * u)) * (θ * u) ^ (y - 1) / ((y - 1).factorial : ℝ)
                  ≤ 1 * u ^ (y - 1) / ((y - 1).factorial : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul he1 hpow (pow_nonneg (mul_nonneg hθ.1.le hu.le) _) zero_le_one) (Nat.cast_nonneg _)
                _ = u ^ (y - 1) / ((y - 1).factorial : ℝ) := by rw [one_mul]
            linarith [show 0 ≤ u ^ y / (y.factorial : ℝ) by positivity]
        dsimp [U_bd]
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hu.le) (hg_smooth_bd y θ ⟨hθ.1.le, hθ.2.le⟩) (abs_nonneg _) (by positivity)
        linarith [show 0 ≤ u ^ y / (y.factorial : ℝ) * ((u / r + u / (2 * r ^ 2)) * M) by positivity]
      have hs_curr : Summable (fun y : ℕ => u * poissonPmf (θ * u) y * gaussSmooth F (σ θ) (w y θ)) :=
        hg0_sum.mul_left u |>.congr fun y => by dsimp [g]; ring
      have hs_rest : Summable (fun y : ℕ => poissonPmf (θ * u) y *
          (-(u / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
            (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ))) := by
        refine Summable.of_norm_bounded (hU_sum) fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hθ.1.le hu.le) y)]
        have h1 := hg'_bd y θ hθ
        -- Simpler: bound directly by `(u^y / y!) * ((u/r + u/(2r^2)) * M) ≤ U_bd y`:
        have hgs1 : |gaussSmooth (deriv F) (σ θ) (w y θ)| ≤ M := by
          unfold gaussSmooth
          have hF'_cd : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
          calc |∫ z : ℝ, gaussPdf z * deriv F (w y θ + σ θ * z)|
              ≤ ∫ z : ℝ, |gaussPdf z * deriv F (w y θ + σ θ * z)| := abs_integral_le_integral_abs
            _ ≤ ∫ z : ℝ, gaussPdf z * M := by
                refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
                · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
                    ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                      (hF'_cd.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
                    (Eventually.of_forall fun z => by
                      dsimp only [Pi.mul_apply, Function.comp_apply]
                      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                      exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le)).abs
                · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le
            _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
        have hgs2 : |gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ)| ≤ M := by
          unfold gaussSmooth
          have hF2_cont : Continuous (iteratedDeriv 2 F) := by
            have h1 : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
            have h1' : ContDiff ℝ 1 (deriv (deriv F)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) _ from h1)).2.2
            have h2 : iteratedDeriv 2 F = deriv (deriv F) := by ext x; simp [iteratedDeriv_succ]
            rw [h2]; exact h1'.continuous
          calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 2 F (w y θ + σ θ * z)|
              ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 2 F (w y θ + σ θ * z)| := abs_integral_le_integral_abs
            _ ≤ ∫ z : ℝ, gaussPdf z * M := by
                refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
                · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
                    ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                      (hF2_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
                    (Eventually.of_forall fun z => by
                      dsimp only [Pi.mul_apply, Function.comp_apply]
                      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                      exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le)).abs
                · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le
            _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
        have hp_le : poissonPmf (θ * u) y ≤ u ^ y / (y.factorial : ℝ) := by
          unfold poissonPmf
          have he1 : Real.exp (-(θ * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hθ.1, hu])
          have hpow : (θ * u) ^ y ≤ u ^ y := pow_le_pow_left₀ (mul_nonneg hθ.1.le hu.le) (by nlinarith [hθ.2, hu]) y
          calc Real.exp (-(θ * u)) * (θ * u) ^ y / (y.factorial : ℝ)
              ≤ 1 * u ^ y / (y.factorial : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul he1 hpow (pow_nonneg (mul_nonneg hθ.1.le hu.le) y) zero_le_one) (Nat.cast_nonneg _)
            _ = u ^ y / (y.factorial : ℝ) := by rw [one_mul]
        have h2 : |-(u / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
            (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ)| ≤ (u / r + u / (2 * r ^ 2)) * M := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos (div_pos hu hr), abs_mul, abs_of_pos (by positivity : 0 < u / (2 * r ^ 2))]
          linarith [mul_le_mul_of_nonneg_left hgs1 (div_pos hu hr).le,
            mul_le_mul_of_nonneg_left hgs2 (show 0 ≤ u / (2 * r ^ 2) by positivity)]
        dsimp [U_bd]
        have h3 := mul_le_mul hp_le h2 (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ u * ((if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) + u ^ y / (y.factorial : ℝ)) *
            (C_g + (M / r) * (y : ℝ)) := by
          have : 0 ≤ (if y = 0 then 0 else u ^ (y - 1) / ((y - 1).factorial : ℝ)) := by split_ifs <;> positivity
          positivity
        linarith
      have hsplit : ∑' y : ℕ, g' y θ =
          (∑' y : ℕ, u * (if y = 0 then 0 else poissonPmf (θ * u) (y - 1)) * gaussSmooth F (σ θ) (w y θ)) -
          (∑' y : ℕ, u * poissonPmf (θ * u) y * gaussSmooth F (σ θ) (w y θ)) +
          (∑' y : ℕ, poissonPmf (θ * u) y *
            (-(u / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
              (u / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ))) := by
        rw [← Summable.tsum_sub hs_prev hs_curr, ← Summable.tsum_add (hs_prev.sub hs_curr) hs_rest]
        congr 1; ext y; dsimp [g']; ring
      have hshift_prev : ∑' y : ℕ, u * (if y = 0 then 0 else poissonPmf (θ * u) (y - 1)) * gaussSmooth F (σ θ) (w y θ) =
          ∑' y : ℕ, u * poissonPmf (θ * u) y * gaussSmooth F (σ θ) (w y θ + 1 / r) := by
        rw [hs_prev.tsum_eq_zero_add]
        simp only [↓reduceIte, mul_zero, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel]
        congr 1; ext y; congr 1; dsimp [w]; push_cast; ring
      have hs_prev' : Summable (fun y : ℕ => u * poissonPmf (θ * u) y * gaussSmooth F (σ θ) (w y θ + 1 / r)) := by
        have h1 := (summable_nat_add_iff 1).mpr hs_prev
        refine h1.congr fun y => ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 1; dsimp [w]; push_cast; ring
      rw [hsplit, hshift_prev, ← Summable.tsum_sub hs_prev' hs_curr, ← Summable.tsum_add (hs_prev'.sub hs_curr) hs_rest,
        ← tsum_mul_left]
      congr 1; ext y; ring
    exact hshift_eq ▸ htsum_d
  -- Part 3: 3rd-order bound via `exists_hasDerivAt_eq_slope` + `taylor_3_bound`!
  refine ⟨hcont_on, hderiv_Ioo, ?_⟩
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (poissonGaussInterp F u r m)
      (fun s => u * ∑' y : ℕ, poissonPmf (s * u) y *
        (gaussSmooth F (σ s) (w y s + 1 / r) - gaussSmooth F (σ s) (w y s) -
          (1 / r) * gaussSmooth (deriv F) (σ s) (w y s) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ s) (w y s)))
      hθ_pos (hcont_on.mono (Icc_subset_Icc le_rfl hθ.2))
      (fun s hs => hderiv_Ioo s ⟨hs.1, hs.2.trans_le hθ.2⟩)
    obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
    have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨hc_mem.1, hc_mem.2.trans_le hθ.2⟩
    have hdiff_eq : poissonGaussInterp F u r m θ - poissonGaussInterp F u r m 0 =
        θ * (u * ∑' y : ℕ, poissonPmf (c * u) y *
          (gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
            (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c))) := by
      rw [sub_zero] at hc_eq; exact ((eq_div_iff hθ_pos.ne').mp hc_eq).symm.trans (by ring)
    rw [hdiff_eq, abs_mul, abs_of_pos hθ_pos, abs_mul, abs_of_pos hu]
    have ⟨hcd_gs, hiter_gs⟩ := gaussSmooth_contDiff_w 2 hM hF hbd (σ c)
    have hterm_bd : ∀ y : ℕ,
        |gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
          (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)| ≤ M / (6 * r ^ 3) := by
      intro y
      have h3_bd : ∀ x : ℝ, |iteratedDeriv 3 (gaussSmooth F (σ c)) x| ≤ M := fun x => by
        rw [hiter_gs 3 le_rfl]; unfold gaussSmooth
        have hF3_cont : Continuous (iteratedDeriv 3 F) := by
          have h1 : ContDiff ℝ 2 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) F from hF)).2.2
          have h2 : ContDiff ℝ 1 (deriv (deriv F)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) _ from h1)).2.2
          have h3 : Continuous (deriv (deriv (deriv F))) := (contDiff_one_iff_deriv.mp h2).2
          have heq : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by ext t; simp [iteratedDeriv_succ]
          rwa [heq]
        calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (x + σ c * z)|
            ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 3 F (x + σ c * z)| := abs_integral_le_integral_abs
          _ ≤ ∫ z : ℝ, gaussPdf z * M := by
              refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
              · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
                  ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                    (hF3_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
                  (Eventually.of_forall fun z => by
                    dsimp only [Pi.mul_apply, Function.comp_apply]
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                    exact mul_le_mul_of_nonneg_left (hbd 3 (by norm_num) le_rfl _) (gaussPdf_pos z).le)).abs
              · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]
                exact mul_le_mul_of_nonneg_left (hbd 3 (by norm_num) le_rfl _) (gaussPdf_pos z).le
          _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
      have ht3 := taylor_3_bound hM hcd_gs h3_bd (w y c) (1 / r)
      have hd1 : deriv (gaussSmooth F (σ c)) (w y c) = gaussSmooth (deriv F) (σ c) (w y c) := by
        have := congrFun (hiter_gs 1 (by norm_num)) (w y c); simpa [iteratedDeriv_one] using this
      have hd2 : iteratedDeriv 2 (gaussSmooth F (σ c)) (w y c) = gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c) :=
        congrFun (hiter_gs 2 (by norm_num)) (w y c)
      rw [hd1, hd2, abs_of_pos (div_pos zero_lt_one hr)] at ht3
      have hrew1 : (1 / r) ^ 2 / 2 = 1 / (2 * r ^ 2) := by ring
      have hrew2 : M * (1 / r) ^ 3 / 6 = M / (6 * r ^ 3) := by ring
      rwa [hrew1, hrew2] at ht3
    have htsum_bd : |∑' y : ℕ, poissonPmf (c * u) y *
          (gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
            (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c))| ≤ M / (6 * r ^ 3) := by
      have hdom : Summable (fun y : ℕ => poissonPmf (c * u) y * (M / (6 * r ^ 3))) :=
        (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).summable.mul_right _
      have hle := (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
          exact mul_le_mul_of_nonneg_left (hterm_bd y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))) :
          |∑' y : ℕ, poissonPmf (c * u) y *
            (gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
              (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
              (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c))| ≤ _)
      refine hle.trans ?_
      have hsum_eq : ∑' y : ℕ, poissonPmf (c * u) y * (M / (6 * r ^ 3)) = M / (6 * r ^ 3) := by
        rw [tsum_mul_right, (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).tsum_eq, one_mul]
      rw [← hsum_eq]
      exact Summable.tsum_le_tsum (fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
        exact mul_le_mul_of_nonneg_left (hterm_bd y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))
        (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
          exact mul_le_mul_of_nonneg_left (hterm_bd y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))) hdom
    calc θ * (u * |∑' y : ℕ, _|) ≤ θ * (u * (M / (6 * r ^ 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_bd hu.le) hθ_pos.le
      _ = θ * (u * M / (6 * r ^ 3)) := by ring

/-- **4th-Order Stein–Poisson Interpolation Expansion (`ψ(1) - ψ(0) = (u / (6 r^3)) E[F'''(m + √u/r Z)] + O(r^{-2})`):** -/
theorem stein_poisson_interp_fourth_order {F : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : ContDiff ℝ 6 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 6 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) (m : ℝ) :
    |(∑' y : ℕ, poissonPmf u y * F (m + ((y : ℝ) - u) / r)) -
      gaussSmooth F (Real.sqrt u / r) m -
      (u / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (Real.sqrt u / r) m| ≤
      (u / (24 * r ^ 4) + u ^ 2 / (36 * r ^ 6)) * M := by
  have hF3 : ContDiff ℝ 3 F := hF.of_le (by norm_num)
  have hF4 : ContDiff ℝ 4 F := hF.of_le (by norm_num)
  have hF3_deriv : ContDiff ℝ 3 (iteratedDeriv 3 F) := by
    have h1 : ContDiff ℝ 5 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) F from hF)).2.2
    have h2 : ContDiff ℝ 4 (deriv (deriv F)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) _ from h1)).2.2
    have h3 : ContDiff ℝ 3 (deriv (deriv (deriv F))) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((3 : ℕ) + 1) _ from h2)).2.2
    have heq : iteratedDeriv 3 F = deriv (deriv (deriv F)) := by ext x; simp [iteratedDeriv_succ]
    rwa [heq]
  have hbd3 : ∀ j, 1 ≤ j → j ≤ 3 → ∀ x : ℝ, |iteratedDeriv j (iteratedDeriv 3 F) x| ≤ M := by
    have hiter_add : ∀ n : ℕ, iteratedDeriv n (iteratedDeriv 3 F) = iteratedDeriv (n + 3) F := by
      intro n; induction n with
      | zero => simp [iteratedDeriv_zero]
      | succ n ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]
    intro j hj1 hj2 x
    rw [hiter_add j]; exact hbd (j + 3) (by omega) (by omega) x
  obtain ⟨hcont_F, hderiv_F, _⟩ := stein_poisson_interp_core hM hF3 (fun j h1 h2 => hbd j h1 (by omega)) hu hr m
  obtain ⟨_, _, hdiff_F3⟩ := stein_poisson_interp_core hM hF3_deriv hbd3 hu hr m
  -- Apply `exists_hasDerivAt_eq_slope` on `[0, 1]` to `θ ↦ poissonGaussInterp F u r m θ - θ * (u / (6 r^3)) * gaussSmooth (iteratedDeriv 3 F) (√u/r) m`:
  set c3 : ℝ := (u / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (Real.sqrt u / r) m
  let h : ℝ → ℝ := fun θ => poissonGaussInterp F u r m θ - θ * c3
  let σ : ℝ → ℝ := fun s => Real.sqrt ((1 - s) * u) / r
  let w : ℕ → ℝ → ℝ := fun y s => m + ((y : ℝ) - s * u) / r
  have hh_cont : ContinuousOn h (Icc 0 1) := hcont_F.sub (continuousOn_id.mul continuousOn_const)
  have hh_deriv : ∀ θ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h
        (u * ∑' y : ℕ, poissonPmf (θ * u) y *
          (gaussSmooth F (σ θ) (w y θ + 1 / r) - gaussSmooth F (σ θ) (w y θ) -
            (1 / r) * gaussSmooth (deriv F) (σ θ) (w y θ) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ θ) (w y θ)) - c3) θ := fun θ hθ =>
    (hderiv_F θ hθ).sub (by simpa using (hasDerivAt_id θ).mul_const c3)
  obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope h _ zero_lt_one hh_cont hh_deriv
  -- Evaluate `h 1` and `h 0`:
  have hψ0 : poissonGaussInterp F u r m 0 = gaussSmooth F (Real.sqrt u / r) m := by
    unfold poissonGaussInterp
    rw [zero_mul, sub_zero, one_mul, tsum_eq_single 0 (fun y hy => by
      unfold poissonPmf; rw [zero_pow hy, mul_zero, zero_div, zero_mul])]
    unfold poissonPmf; simp
  have hψ1 : poissonGaussInterp F u r m 1 = ∑' y : ℕ, poissonPmf u y * F (m + ((y : ℝ) - u) / r) := by
    unfold poissonGaussInterp
    simp only [one_mul, sub_self, zero_mul, Real.sqrt_zero, zero_div]
    congr 1; ext y; congr 1
    unfold gaussSmooth; simp only [zero_mul, add_zero, integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  have hh_diff : (∑' y : ℕ, poissonPmf u y * F (m + ((y : ℝ) - u) / r)) -
      gaussSmooth F (Real.sqrt u / r) m - c3 = h 1 - h 0 := by
    dsimp [h]; rw [hψ1, hψ0]; ring
  rw [hh_diff, show h 1 - h 0 = (h 1 - h 0) / (1 - 0) by norm_num, ← hc_eq]
  -- Split `h' c` into Taylor-4 remainder (`≤ u M / (24 r^4)`) + `c3` shift (`≤ u^2 M / (36 r^6)`):
  have hψ3_0 : poissonGaussInterp (iteratedDeriv 3 F) u r m 0 = gaussSmooth (iteratedDeriv 3 F) (Real.sqrt u / r) m := by
    unfold poissonGaussInterp
    rw [zero_mul, sub_zero, one_mul, tsum_eq_single 0 (fun y hy => by
      unfold poissonPmf; rw [zero_pow hy, mul_zero, zero_div, zero_mul])]
    unfold poissonPmf; simp
  have ⟨hcd_gs, hiter_gs⟩ := gaussSmooth_contDiff_w 3 hM hF4 (fun j h1 h2 => hbd j h1 (by omega)) (σ c)
  have h4_bd : ∀ x : ℝ, |iteratedDeriv 4 (gaussSmooth F (σ c)) x| ≤ M := fun x => by
    rw [hiter_gs 4 le_rfl]; unfold gaussSmooth
    have hF4_cont : Continuous (iteratedDeriv 4 F) := by
      have h1 : ContDiff ℝ 2 (deriv (iteratedDeriv 3 F)) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) _ from hF3_deriv)).2.2
      have h2 : iteratedDeriv 4 F = deriv (iteratedDeriv 3 F) := by rw [iteratedDeriv_succ]
      rw [h2]; exact h1.continuous
    calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 4 F (x + σ c * z)|
        ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 4 F (x + σ c * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, gaussPdf z * M := by
          refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
          · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
              ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                (hF4_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                exact mul_le_mul_of_nonneg_left (hbd 4 (by norm_num) (by norm_num) _) (gaussPdf_pos z).le)).abs
          · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hbd 4 (by norm_num) (by norm_num) _) (gaussPdf_pos z).le
      _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  have hterm4 : ∀ y : ℕ,
      |(gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
        (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
        (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
        (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c)| ≤ M / (24 * r ^ 4) := by
    intro y
    have ht4 := taylor_4_bound hM hcd_gs h4_bd (w y c) (1 / r)
    have hd1 : deriv (gaussSmooth F (σ c)) (w y c) = gaussSmooth (deriv F) (σ c) (w y c) := by
      have := congrFun (hiter_gs 1 (by norm_num)) (w y c); simpa [iteratedDeriv_one] using this
    have hd2 : iteratedDeriv 2 (gaussSmooth F (σ c)) (w y c) = gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c) :=
      congrFun (hiter_gs 2 (by norm_num)) (w y c)
    have hd3 : iteratedDeriv 3 (gaussSmooth F (σ c)) (w y c) = gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c) :=
      congrFun (hiter_gs 3 (by norm_num)) (w y c)
    rw [hd1, hd2, hd3] at ht4
    have h1 : (1 / r) ^ 2 / 2 = 1 / (2 * r ^ 2) := by ring
    have h2 : (1 / r) ^ 3 / 6 = 1 / (6 * r ^ 3) := by ring
    have h3 : M * (1 / r) ^ 4 / 24 = M / (24 * r ^ 4) := by ring
    rwa [h1, h2, h3] at ht4
  -- Combine: `|u * ∑' p_y R_3(y) - c3| ≤ |u * ∑' p_y (R_3(y) - (1/(6 r^3)) g_3(y))| + (u / (6 r^3)) * |ψ_3(c) - ψ_3(0)|`!
  have hs3 : Summable (fun y : ℕ => poissonPmf (c * u) y * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c)) := by
    have hdom := (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).summable.mul_right M
    refine Summable.of_norm_bounded hdom fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
    refine mul_le_mul_of_nonneg_left ?_ (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)
    have := congrFun (hiter_gs 3 (by norm_num)) (w y c)
    -- Bound `|gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c)| ≤ M`:
    unfold gaussSmooth
    have hF3_cont : Continuous (iteratedDeriv 3 F) := hF3_deriv.continuous
    calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (w y c + σ c * z)|
        ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 3 F (w y c + σ c * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, gaussPdf z * M := by
          refine integral_mono ?_ ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => ?_
          · exact (((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
              ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
                (hF3_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
                exact mul_le_mul_of_nonneg_left (hbd 3 (by norm_num) (by norm_num) _) (gaussPdf_pos z).le)).abs
          · rw [abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hbd 3 (by norm_num) (by norm_num) _) (gaussPdf_pos z).le
      _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  have hs_rem : Summable (fun y : ℕ => poissonPmf (c * u) y *
      ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
        (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
        (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
        (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c))) := by
    have hdom := (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).summable.mul_right (M / (24 * r ^ 4))
    refine Summable.of_norm_bounded hdom fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
    exact mul_le_mul_of_nonneg_left (hterm4 y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)
  have hsplit_sum : u * (∑' y : ℕ, poissonPmf (c * u) y *
        (gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
          (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c))) - c3 =
      u * (∑' y : ℕ, poissonPmf (c * u) y *
        ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
          (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
          (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c))) +
      (u / (6 * r ^ 3)) * (poissonGaussInterp (iteratedDeriv 3 F) u r m c - poissonGaussInterp (iteratedDeriv 3 F) u r m 0) := by
    rw [hψ3_0]; unfold poissonGaussInterp; dsimp [c3, σ, w]
    have hadd := Summable.tsum_add hs_rem (hs3.mul_right (1 / (6 * r ^ 3)))
    have heq1 : (∑' y : ℕ, poissonPmf (c * u) y *
        (gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
          (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c))) =
        (∑' y : ℕ, poissonPmf (c * u) y *
          ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
            (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
            (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c))) +
        (∑' y : ℕ, poissonPmf (c * u) y * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c) * (1 / (6 * r ^ 3))) := by
      rw [← hadd]; congr 1; ext y; ring
    rw [heq1, tsum_mul_right]; dsimp [σ, w]; ring
  rw [hsplit_sum]
  have hpart1 : |u * (∑' y : ℕ, poissonPmf (c * u) y *
        ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
          (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
          (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
          (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c)))| ≤ (u / (24 * r ^ 4)) * M := by
    rw [abs_mul, abs_of_pos hu]
    have hdom := (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).summable.mul_right (M / (24 * r ^ 4))
    have h1 : |∑' y : ℕ, poissonPmf (c * u) y *
          ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
            (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
            (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
            (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c))| ≤ M / (24 * r ^ 4) := by
      have hle := (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
          exact mul_le_mul_of_nonneg_left (hterm4 y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))) :
          |∑' y : ℕ, poissonPmf (c * u) y *
            ((gaussSmooth F (σ c) (w y c + 1 / r) - gaussSmooth F (σ c) (w y c) -
              (1 / r) * gaussSmooth (deriv F) (σ c) (w y c) -
              (1 / (2 * r ^ 2)) * gaussSmooth (iteratedDeriv 2 F) (σ c) (w y c)) -
              (1 / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (σ c) (w y c))| ≤ _)
      refine hle.trans ?_
      have hsum_eq : ∑' y : ℕ, poissonPmf (c * u) y * (M / (24 * r ^ 4)) = M / (24 * r ^ 4) := by
        rw [tsum_mul_right, (poissonPmf_hasSum_one (mul_nonneg hc_Ioo.1.le hu.le)).tsum_eq, one_mul]
      rw [← hsum_eq]
      exact Summable.tsum_le_tsum (fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
        exact mul_le_mul_of_nonneg_left (hterm4 y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))
        (hdom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y)]
          exact mul_le_mul_of_nonneg_left (hterm4 y) (poissonPmf_nonneg (mul_nonneg hc_Ioo.1.le hu.le) y))) hdom
    calc u * |∑' y : ℕ, _| ≤ u * (M / (24 * r ^ 4)) := mul_le_mul_of_nonneg_left h1 hu.le
      _ = (u / (24 * r ^ 4)) * M := by ring
  have hpart2 : |(u / (6 * r ^ 3)) * (poissonGaussInterp (iteratedDeriv 3 F) u r m c -
      poissonGaussInterp (iteratedDeriv 3 F) u r m 0)| ≤ (u ^ 2 / (36 * r ^ 6)) * M := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < u / (6 * r ^ 3))]
    have h2 := hdiff_F3 c ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
    have h3 : c * (u * M / (6 * r ^ 3)) ≤ u * M / (6 * r ^ 3) := by
      nlinarith [hc_Ioo.2, show 0 ≤ u * M / (6 * r ^ 3) by positivity]
    calc (u / (6 * r ^ 3)) * |poissonGaussInterp (iteratedDeriv 3 F) u r m c -
          poissonGaussInterp (iteratedDeriv 3 F) u r m 0|
        ≤ (u / (6 * r ^ 3)) * (u * M / (6 * r ^ 3)) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = (u ^ 2 / (36 * r ^ 6)) * M := by ring
  exact (abs_add_le _ _).trans (by linarith)

/-! ## 3. Standardized Poisson–Gaussian 3rd-Order Expansion (Appendix D, eq. (761)) -/

set_option maxHeartbeats 600000 in
/-- **Appendix D eq. (761) (3rd-Order Standardized Poisson–Gaussian Expansion):**
    For any `C^6` function `F : ℝ → ℝ` with `|iteratedDeriv j F x| ≤ M` (`1 ≤ j ≤ 6`),
    for all `A ≥ 0`, `|t| ≤ A`, and `r ≥ 2 * A + 2`,
    `E_{Pois((r + t/2)^2)}[F((Y - r^2) / r)] = E[F(t + Z)] + r⁻¹ E[(t^2/4) F' + (t/2) F'' + (1/6) F'''](t + Z) + O_{A, M}(r^{-2})`. -/
theorem poisson_gaussian_third_order_expansion {F : ℝ → ℝ} {M A t r : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hF : ContDiff ℝ 6 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 6 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M)
    (ht : |t| ≤ A) (hr : 2 * A + 2 ≤ r) :
    |(∑' y : ℕ, poissonPmf ((r + t / 2) ^ 2) y * F (((y : ℝ) - r ^ 2) / r)) -
      (∫ z : ℝ, gaussPdf z * (F (t + z) +
        r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z) +
          (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))))| ≤
      (4 * (A + 1) ^ 4 * M) / r ^ 2 := by
  have hr_pos : 0 < r := by linarith
  have hrt_pos : 0 < r + t / 2 := by linarith [(abs_le.mp ht).1]
  set u : ℝ := (r + t / 2) ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hrt_pos
  set m : ℝ := t + t ^ 2 / (4 * r)
  have harg_eq : ∀ y : ℕ, m + ((y : ℝ) - u) / r = ((y : ℝ) - r ^ 2) / r := fun y => by
    dsimp [m, u]; field_simp [hr_pos.ne']; ring
  have hsq_u : Real.sqrt u / r = 1 + t / (2 * r) := by
    dsimp [u]; rw [Real.sqrt_sq hrt_pos.le]; field_simp [hr_pos.ne']
  have h4 := stein_poisson_interp_fourth_order hM hF hbd hu_pos hr_pos m
  simp_rw [harg_eq, hsq_u] at h4
  -- Bound `u ≤ 2 r^2`:
  have hu_le : u ≤ 2 * r ^ 2 := by
    dsimp [u]
    have h1 : r + t / 2 ≤ (5 / 4 : ℝ) * r := by linarith [(abs_le.mp ht).2]
    calc (r + t / 2) ^ 2 ≤ ((5 / 4 : ℝ) * r) ^ 2 := pow_le_pow_left₀ hrt_pos.le h1 2
      _ ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
  -- Step A: `|gaussSmooth F (1 + t/(2r)) m - (E[F(t+Z)] + r⁻¹ E[(t^2/4) F' + (t/2) F''](t+Z))| ≤ (A + 1)^4 M / r^2`:
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hF'_cd : ContDiff ℝ 5 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) F from hF)).2.2
  have hF2_cd : ContDiff ℝ 4 (iteratedDeriv 2 F) := by
    have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) _ from hF'_cd)).2.2
    have heq : iteratedDeriv 2 F = deriv (deriv F) := by ext x; simp [iteratedDeriv_succ]
    rwa [heq]
  have hF3_cd : ContDiff ℝ 3 (iteratedDeriv 3 F) := by
    have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((3 : ℕ) + 1) _ from hF2_cd)).2.2
    have heq : iteratedDeriv 3 F = deriv (iteratedDeriv 2 F) := by rw [iteratedDeriv_succ]
    rwa [heq]
  have hF'_diff : Differentiable ℝ (deriv F) := hF'_cd.differentiable (by norm_num)
  have hF'_bd : ∀ x, |deriv F x| ≤ M := fun x => by simpa [iteratedDeriv_one] using hbd 1 le_rfl (by norm_num) x
  have hF''_bd : ∀ x, |iteratedDeriv 2 F x| ≤ M := fun x => hbd 2 (by norm_num) (by norm_num) x
  have hF'''_bd : ∀ x, |iteratedDeriv 3 F x| ≤ M := fun x => hbd 3 (by norm_num) (by norm_num) x
  have hF4_bd : ∀ x, |iteratedDeriv 4 F x| ≤ M := fun x => hbd 4 (by norm_num) (by norm_num) x
  have hstein_F : ∫ z : ℝ, z * deriv F (t + z) * gaussPdf z = ∫ z : ℝ, iteratedDeriv 2 F (t + z) * gaussPdf z := by
    refine gaussian_stein_identity hM (fun z => ?_)
      (hF'_cd.continuous.comp (continuous_const.add continuous_id))
      (hF2_cd.continuous.comp (continuous_const.add continuous_id))
      (fun z => (hF'_bd _).trans (by nlinarith [sq_nonneg z, hM]))
      (fun z => (hF''_bd _).trans (by nlinarith [sq_nonneg z, hM]))
    have h1 : HasDerivAt (fun x => deriv F (t + x)) (deriv (deriv F) (t + z)) z := by
      simpa [Function.comp_def] using (hF'_diff (t + z)).hasDerivAt.comp z ((hasDerivAt_id z).const_add t)
    exact h1.congr_deriv (by simp [iteratedDeriv_succ])
  have hstepA : |gaussSmooth F (1 + t / (2 * r)) m -
      (∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z))))| ≤
      (A ^ 4 / 32 + A ^ 2 / 8) * M / r ^ 2 := by
    -- Pointwise 2nd-order Taylor of `F ((t + z) + h(z))` with `h(z) = t^2 / (4 r) + (t / (2 r)) * z`:
    have harg_z : ∀ z : ℝ, m + (1 + t / (2 * r)) * z = (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) := fun z => by
      dsimp [m]; ring
    have hint_F : Integrable (fun z : ℝ => gaussPdf z * F (t + z)) volume := by
      have := integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous (abs_le_of_deriv_le hM hF_diff hF'_bd) 1 t
      exact this.congr (Eventually.of_forall fun z => by ring_nf)
    have hint_F' : Integrable (fun z : ℝ => gaussPdf z * deriv F (t + z)) volume :=
      ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
        ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
          (hF'_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
          exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le)
    have hint_zF' : Integrable (fun z : ℝ => gaussPdf z * (z * deriv F (t + z))) volume := by
      have hq := integrable_gaussPdf_mul_quad (f := fun z => z * deriv F (t + z)) 0 (M + 1) (by linarith)
        (continuous_id.mul (hF'_cd.continuous.comp (continuous_const.add continuous_id))).measurable
        (fun z => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hF'_bd _) (abs_nonneg z)).trans (by nlinarith [sq_nonneg (|z| - 1), sq_abs z, hM]))
      exact hq.congr (Eventually.of_forall fun z => by simp)
    have hint_F'' : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 2 F (t + z)) volume :=
      ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
        ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
          (hF2_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
          exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le)
    have hint_gs : Integrable (fun z : ℝ => gaussPdf z * F (m + (1 + t / (2 * r)) * z)) volume :=
      integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous (abs_le_of_deriv_le hM hF_diff hF'_bd) (1 + t / (2 * r)) m
    have hlin_eq : ∫ z : ℝ, gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z)) =
        ∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z))) := by
      have hL : (fun z : ℝ => gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z))) =
          fun z => (gaussPdf z * F (t + z) + (t ^ 2 / (4 * r)) * (gaussPdf z * deriv F (t + z))) +
            (t / (2 * r)) * (gaussPdf z * (z * deriv F (t + z))) := by ext z; ring
      have hR : (fun z : ℝ => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z)))) =
          fun z => (gaussPdf z * F (t + z) + (t ^ 2 / (4 * r)) * (gaussPdf z * deriv F (t + z))) +
            (t / (2 * r)) * (gaussPdf z * iteratedDeriv 2 F (t + z)) := by ext z; ring
      have hsum12 : Integrable (fun z : ℝ => gaussPdf z * F (t + z) + (t ^ 2 / (4 * r)) * (gaussPdf z * deriv F (t + z))) volume :=
        hint_F.add (hint_F'.const_mul (t ^ 2 / (4 * r)))
      rw [hL, hR, integral_add hsum12 (hint_zF'.const_mul (t / (2 * r))),
        integral_add hsum12 (hint_F''.const_mul (t / (2 * r))),
        integral_const_mul, integral_const_mul]
      congr 2
      have hcomm1 : (fun z : ℝ => gaussPdf z * (z * deriv F (t + z))) = fun z => z * deriv F (t + z) * gaussPdf z := by ext z; ring
      have hcomm2 : (fun z : ℝ => gaussPdf z * iteratedDeriv 2 F (t + z)) = fun z => iteratedDeriv 2 F (t + z) * gaussPdf z := by ext z; ring
      rw [hcomm1, hcomm2, hstein_F]
    rw [← hlin_eq]; unfold gaussSmooth
    have hint_lin2 : Integrable (fun z : ℝ => gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z))) volume := by
      have hL : (fun z : ℝ => gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z))) =
          fun z => gaussPdf z * F (t + z) + (t ^ 2 / (4 * r)) * (gaussPdf z * deriv F (t + z)) +
            (t / (2 * r)) * (gaussPdf z * (z * deriv F (t + z))) := by ext z; ring
      rw [hL]; exact (hint_F.add (hint_F'.const_mul _)).add (hint_zF'.const_mul _)
    rw [← integral_sub hint_gs hint_lin2]
    have hdom_q : Integrable (fun z : ℝ => gaussPdf z * (M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2)) volume := by
      have hq := integrable_gaussPdf_mul_quad (f := fun z => M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2) 0
        (M * (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 + 1) (by positivity)
        (by fun_prop : Continuous fun z : ℝ => M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2).measurable
        (fun z => by
          rw [abs_of_nonneg (by positivity)]
          have h1 : (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2 ≤ 2 * ((t ^ 2 / (4 * r)) ^ 2 + (t / (2 * r)) ^ 2 * z ^ 2) := by
            nlinarith [sq_nonneg (t ^ 2 / (4 * r) - t / (2 * r) * z)]
          have hsqt : (t / (2 * r)) ^ 2 = (|t| / (2 * r)) ^ 2 := by rw [div_pow, div_pow, sq_abs]
          have h2 : (t ^ 2 / (4 * r)) ^ 2 ≤ (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 := by
            nlinarith [mul_nonneg (show 0 ≤ t ^ 2 / (4 * r) by positivity) (show 0 ≤ |t| / (2 * r) by positivity),
              sq_nonneg (|t| / (2 * r))]
          have h3 : (t / (2 * r)) ^ 2 ≤ (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 := by
            rw [hsqt]
            nlinarith [mul_nonneg (show 0 ≤ t ^ 2 / (4 * r) by positivity) (show 0 ≤ |t| / (2 * r) by positivity),
              sq_nonneg (t ^ 2 / (4 * r))]
          have h4 : (t ^ 2 / (4 * r)) ^ 2 + (t / (2 * r)) ^ 2 * z ^ 2 ≤ (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 * (1 + z ^ 2) := by
            have := mul_le_mul_of_nonneg_right h3 (sq_nonneg z); linarith
          have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 zero_le_two)) (show 0 ≤ M / 2 by positivity)
          have h6 : M / 2 * (2 * ((t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 * (1 + z ^ 2))) =
              M * (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 * (1 + z ^ 2) := by ring
          have h7 : (M * (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 + 1) * (1 + z ^ 2) =
              M * (t ^ 2 / (4 * r) + |t| / (2 * r)) ^ 2 * (1 + z ^ 2) + (1 + z ^ 2) := by ring
          linarith [h5, h6, h7, sq_nonneg z])
      exact hq.congr (Eventually.of_forall fun z => by simp)
    calc |∫ z : ℝ, (gaussPdf z * F (m + (1 + t / (2 * r)) * z) -
          gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z)))|
        ≤ ∫ z : ℝ, |gaussPdf z * F (m + (1 + t / (2 * r)) * z) -
          gaussPdf z * (F (t + z) + (t ^ 2 / (4 * r) + t / (2 * r) * z) * deriv F (t + z))| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, gaussPdf z * (M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2) := by
          refine integral_mono (hint_gs.sub hint_lin2).abs hdom_q fun z => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (gaussPdf_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
          rw [harg_z z, ← sub_sub]
          have ht2 := taylor_2_bound hM hF2 hF''_bd (t + z) (t ^ 2 / (4 * r) + t / (2 * r) * z)
          linarith [show M * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2 / 2 = M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2 by ring]
      _ = M / 2 * ((t ^ 2 / (4 * r)) ^ 2 + (t / (2 * r)) ^ 2) := by
          have hsplit : (fun z : ℝ => gaussPdf z * (M / 2 * (t ^ 2 / (4 * r) + t / (2 * r) * z) ^ 2)) =
              fun z => ((M / 2 * (t ^ 2 / (4 * r)) ^ 2) * gaussPdf z +
                (M / 2 * (2 * (t ^ 2 / (4 * r)) * (t / (2 * r)))) * (z * gaussPdf z)) +
                (M / 2 * (t / (2 * r)) ^ 2) * (z ^ 2 * gaussPdf z) := by ext z; ring
          have hg0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
          have hg1 : Integrable (fun z : ℝ => z * gaussPdf z) volume := by
            have hq := integrable_gaussPdf_mul_quad (f := fun z => z) 0 1 zero_le_one continuous_id.measurable
              (fun z => by nlinarith [sq_nonneg (|z| - 1), sq_abs z])
            exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
          have hg2 : Integrable (fun z : ℝ => z ^ 2 * gaussPdf z) volume := by
            have hq := integrable_gaussPdf_mul_quad (f := fun z => z ^ 2) 0 1 zero_le_one (continuous_pow 2).measurable
              (fun z => by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith)
            exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
          have hg1_zero : ∫ z : ℝ, z * gaussPdf z = 0 := by
            have := gaussian_stein_identity (H := fun _ => (1 : ℝ)) (H' := fun _ => (0 : ℝ)) (C := 1) zero_le_one
              (fun z => hasDerivAt_const z 1) continuous_const continuous_const
              (fun z => by norm_num; nlinarith [sq_nonneg z]) (fun z => by norm_num; nlinarith [sq_nonneg z])
            simpa using this
          have hsum01 : Integrable (fun z : ℝ => (M / 2 * (t ^ 2 / (4 * r)) ^ 2) * gaussPdf z +
              (M / 2 * (2 * (t ^ 2 / (4 * r)) * (t / (2 * r)))) * (z * gaussPdf z)) volume :=
            (hg0.const_mul _).add (hg1.const_mul _)
          rw [hsplit, integral_add hsum01 (hg2.const_mul (M / 2 * (t / (2 * r)) ^ 2)),
            integral_add (hg0.const_mul (M / 2 * (t ^ 2 / (4 * r)) ^ 2))
              (hg1.const_mul (M / 2 * (2 * (t ^ 2 / (4 * r)) * (t / (2 * r))))),
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_gaussPdf_eq_one, hg1_zero, integral_sq_mul_gaussPdf_eq_one]
          ring
      _ ≤ (A ^ 4 / 32 + A ^ 2 / 8) * M / r ^ 2 := by
          have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
          have ht4 : t ^ 4 ≤ A ^ 4 := by
            rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ (abs_nonneg t) ht 4
          have hrew : M / 2 * ((t ^ 2 / (4 * r)) ^ 2 + (t / (2 * r)) ^ 2) = (t ^ 4 / 32 + t ^ 2 / 8) * M / r ^ 2 := by ring
          rw [hrew]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) (sq_nonneg r)
  -- Step B: `|(u / (6 r^3)) * gaussSmooth F''' (1 + t/(2r)) m - r⁻¹ * (1/6) * ∫ gaussPdf z * F'''(t + z)| ≤ (A + 1)^3 * M / r^2`:
  have hstepB : |(u / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m -
      r⁻¹ * ((1 / 6 : ℝ) * ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z))| ≤
      ((A + 1) ^ 3 * M) / r ^ 2 := by
    have hF3_diff : Differentiable ℝ (iteratedDeriv 3 F) := hF3_cd.differentiable (by norm_num)
    have hF3_lip : ∀ x y : ℝ, |iteratedDeriv 3 F x - iteratedDeriv 3 F y| ≤ M * |x - y| := fun x y => by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := iteratedDeriv 3 F) (f' := iteratedDeriv 4 F) (s := univ) (C := M)
        (fun s _ => by
          have := (hF3_diff s).hasDerivAt
          have hd : deriv (iteratedDeriv 3 F) s = iteratedDeriv 4 F s :=
            congrFun (iteratedDeriv_succ (f := F) (n := 3)).symm s
          exact (hd ▸ this).hasDerivWithinAt)
        (fun s _ => Real.norm_eq_abs _ ▸ hF4_bd s) convex_univ (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs] using hmvt
    have hgs3_diff : |gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m -
        ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)| ≤ ((A ^ 2 / 4 + A / 2) * M) / r := by
      unfold gaussSmooth
      have hint1 : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 3 F (m + (1 + t / (2 * r)) * z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF3_diff.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hF'''_bd _) (gaussPdf_pos z).le)
      have hint2 : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 3 F (t + z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF3_diff.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hF'''_bd _) (gaussPdf_pos z).le)
      have hint_d : Integrable (fun z : ℝ => gaussPdf z * (M * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2)))) volume := by
        have hq := integrable_gaussPdf_mul_quad (f := fun z => M * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))) 0
          (M * (t ^ 2 / (4 * r) + |t| / (2 * r)) + 1) (by positivity)
          (by fun_prop : Continuous fun z : ℝ => M * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))).measurable
          (fun z => by
            rw [abs_of_nonneg (by positivity)]
            have hMt1 : 0 ≤ M * (t ^ 2 / (4 * r)) := by positivity
            have hMt2 : 0 ≤ M * (|t| / (2 * r)) := by positivity
            have h1 : M * (|t| / (2 * r)) * ((1 + z ^ 2) / 2) ≤ M * (|t| / (2 * r)) * (1 + z ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) hMt2
            nlinarith [sq_nonneg z, hMt1, h1])
        exact hq.congr (Eventually.of_forall fun z => by simp)
      rw [← integral_sub hint1 hint2]
      calc |∫ z : ℝ, (gaussPdf z * iteratedDeriv 3 F (m + (1 + t / (2 * r)) * z) - gaussPdf z * iteratedDeriv 3 F (t + z))|
          ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 3 F (m + (1 + t / (2 * r)) * z) - gaussPdf z * iteratedDeriv 3 F (t + z)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, gaussPdf z * (M * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))) := by
            refine integral_mono (hint1.sub hint2).abs hint_d fun z => ?_
            rw [← mul_sub, abs_mul, abs_of_pos (gaussPdf_pos z)]
            refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
            have h1 := hF3_lip (m + (1 + t / (2 * r)) * z) (t + z)
            have hdiff_arg : (m + (1 + t / (2 * r)) * z) - (t + z) = t ^ 2 / (4 * r) + t / (2 * r) * z := by dsimp [m]; ring
            rw [hdiff_arg] at h1
            have habs : |t ^ 2 / (4 * r) + t / (2 * r) * z| ≤ t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2) := by
              calc |t ^ 2 / (4 * r) + t / (2 * r) * z|
                  ≤ |t ^ 2 / (4 * r)| + |t / (2 * r) * z| := abs_add_le _ _
                _ = t ^ 2 / (4 * r) + |t| / (2 * r) * |z| := by
                    rw [abs_of_nonneg (by positivity), abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
                _ ≤ t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2) := by
                    nlinarith [sq_nonneg (|z| - 1), sq_abs z, show 0 ≤ |t| / (2 * r) by positivity]
            exact h1.trans (mul_le_mul_of_nonneg_left habs hM)
        _ = M * (t ^ 2 / (4 * r) + |t| / (2 * r)) := by
            have hsplit : (fun z : ℝ => gaussPdf z * (M * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2)))) =
                fun z => (M * (t ^ 2 / (4 * r) + |t| / (4 * r))) * gaussPdf z + (M * (|t| / (4 * r))) * (z ^ 2 * gaussPdf z) := by
              ext z; ring
            have hg0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
            have hg2 : Integrable (fun z : ℝ => z ^ 2 * gaussPdf z) volume := by
              have hq := integrable_gaussPdf_mul_quad (f := fun z => z ^ 2) 0 1 zero_le_one (continuous_pow 2).measurable
                (fun z => by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith)
              exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
            rw [hsplit, integral_add (hg0.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul,
              integral_gaussPdf_eq_one, integral_sq_mul_gaussPdf_eq_one]; ring
        _ ≤ ((A ^ 2 / 4 + A / 2) * M) / r := by
            have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
            have hrew : M * (t ^ 2 / (4 * r) + |t| / (2 * r)) = ((t ^ 2 / 4 + |t| / 2) * M) / r := by ring
            rw [hrew]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hr_pos.le
    have hcoeff_diff : |u / (6 * r ^ 3) - r⁻¹ * (1 / 6 : ℝ)| ≤ (A + A ^ 2 / 4) / (6 * r ^ 2) := by
      have hrew : u / (6 * r ^ 3) - r⁻¹ * (1 / 6 : ℝ) = (r * t + t ^ 2 / 4) / (6 * r ^ 3) := by
        dsimp [u]; field_simp [hr_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 6 * r ^ 3)]
      have hnum : |r * t + t ^ 2 / 4| ≤ r * (A + A ^ 2 / 4) := by
        have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
        calc |r * t + t ^ 2 / 4| ≤ |r * t| + |t ^ 2 / 4| := abs_add_le _ _
          _ = r * |t| + t ^ 2 / 4 := by rw [abs_mul, abs_of_pos hr_pos, abs_of_nonneg (show 0 ≤ t ^ 2 / 4 by positivity)]
          _ ≤ r * A + A ^ 2 / 4 := by nlinarith [hr_pos, ht, ht2]
          _ ≤ r * (A + A ^ 2 / 4) := by nlinarith [hr, sq_nonneg A]
      calc |r * t + t ^ 2 / 4| / (6 * r ^ 3) ≤ r * (A + A ^ 2 / 4) / (6 * r ^ 3) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (A + A ^ 2 / 4) / (6 * r ^ 2) := by field_simp [hr_pos.ne']
    have hI3_bd : |∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)| ≤ M := by
      have hint2 : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 3 F (t + z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF3_diff.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hF'''_bd _) (gaussPdf_pos z).le)
      calc |∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)|
          ≤ ∫ z : ℝ, |gaussPdf z * iteratedDeriv 3 F (t + z)| := abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, gaussPdf z * M := integral_mono hint2.abs
            ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M) fun z => by
              rw [abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF'''_bd _) (gaussPdf_pos z).le
        _ = M := by rw [integral_mul_const, integral_gaussPdf_eq_one, one_mul]
    have hsplit : (u / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m -
        r⁻¹ * ((1 / 6 : ℝ) * ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)) =
        (u / (6 * r ^ 3)) * (gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m -
          ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)) +
        (u / (6 * r ^ 3) - r⁻¹ * (1 / 6 : ℝ)) * (∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)) := by ring
    rw [hsplit]
    have hu_6r : u / (6 * r ^ 3) ≤ 1 / (3 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hu_le, hr_pos]
    have ht1 : |(u / (6 * r ^ 3)) * (gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m -
        ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z))| ≤ ((A ^ 2 / 4 + A / 2) * M) / (3 * r ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < u / (6 * r ^ 3))]
      calc _ ≤ (1 / (3 * r)) * (((A ^ 2 / 4 + A / 2) * M) / r) :=
            mul_le_mul hu_6r hgs3_diff (abs_nonneg _) (by positivity)
        _ = ((A ^ 2 / 4 + A / 2) * M) / (3 * r ^ 2) := by ring
    have ht2 : |(u / (6 * r ^ 3) - r⁻¹ * (1 / 6 : ℝ)) * (∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z))| ≤
        ((A + A ^ 2 / 4) * M) / (6 * r ^ 2) := by
      rw [abs_mul]
      calc _ ≤ ((A + A ^ 2 / 4) / (6 * r ^ 2)) * M := mul_le_mul hcoeff_diff hI3_bd (abs_nonneg _) (by positivity)
        _ = ((A + A ^ 2 / 4) * M) / (6 * r ^ 2) := by ring
    refine (abs_add_le _ _).trans ?_
    have hsum : ((A ^ 2 / 4 + A / 2) * M) / (3 * r ^ 2) + ((A + A ^ 2 / 4) * M) / (6 * r ^ 2) ≤
        ((A + 1) ^ 3 * M) / r ^ 2 := by
      rw [show ((A ^ 2 / 4 + A / 2) * M) / (3 * r ^ 2) + ((A + A ^ 2 / 4) * M) / (6 * r ^ 2) =
        ((A ^ 2 / 8 + A / 3) * M) / r ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A, hA]) hM) (sq_nonneg r)
    linarith
  -- Combine `h4`, `hstepA`, `hstepB`:
  have h4_bd' : (u / (24 * r ^ 4) + u ^ 2 / (36 * r ^ 6)) * M ≤ (M / 2) / r ^ 2 := by
    have h1 : u / (24 * r ^ 4) ≤ 1 / (12 * r ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hu_le, sq_nonneg r]
    have h2 : u ^ 2 / (36 * r ^ 6) ≤ 1 / (9 * r ^ 2) := by
      have hu2 : u ^ 2 ≤ 4 * r ^ 4 := by
        calc u ^ 2 ≤ (2 * r ^ 2) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
          _ = 4 * r ^ 4 := by ring
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hu2, sq_nonneg r]
    have h3 : 1 / (12 * r ^ 2) + 1 / (9 * r ^ 2) ≤ (1 / 2 : ℝ) / r ^ 2 := by
      rw [show 1 / (12 * r ^ 2) + 1 / (9 * r ^ 2) = (7 / 36 : ℝ) / r ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)
    calc (u / (24 * r ^ 4) + u ^ 2 / (36 * r ^ 6)) * M ≤ ((1 / 2 : ℝ) / r ^ 2) * M :=
          mul_le_mul_of_nonneg_right (by linarith) hM
      _ = (M / 2) / r ^ 2 := by ring
  -- Rewrite the target integral as the sum of the `stepA` integral and `r⁻¹ * (1/6) * ∫ gaussPdf * F'''`:
  have hint_A : Integrable (fun z : ℝ => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z)))) volume := by
    have hF1 : Integrable (fun z : ℝ => gaussPdf z * F (t + z)) volume :=
      (integrable_gaussPdf_mul_linear (abs_nonneg _) hM hF_diff.continuous (abs_le_of_deriv_le hM hF_diff hF'_bd) 1 t).congr
        (Eventually.of_forall fun z => by ring_nf)
    have hF2' : Integrable (fun z : ℝ => gaussPdf z * deriv F (t + z)) volume :=
      ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
        ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
          (hF'_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF'_bd _) (gaussPdf_pos z).le)
    have hF3' : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 2 F (t + z)) volume :=
      ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
        ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
          (hF2_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF''_bd _) (gaussPdf_pos z).le)
    have hrew : (fun z : ℝ => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z)))) =
        fun z => gaussPdf z * F (t + z) + (r⁻¹ * (t ^ 2 / 4)) * (gaussPdf z * deriv F (t + z)) +
          (r⁻¹ * (t / 2)) * (gaussPdf z * iteratedDeriv 2 F (t + z)) := by ext z; ring
    rw [hrew]; exact (hF1.add (hF2'.const_mul _)).add (hF3'.const_mul _)
  have hint_B : Integrable (fun z : ℝ => r⁻¹ * ((1 / 6 : ℝ) * (gaussPdf z * iteratedDeriv 3 F (t + z)))) volume := by
    exact ((((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M).mono'
      ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul (hF3_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun z => by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]; exact mul_le_mul_of_nonneg_left (hF'''_bd _) (gaussPdf_pos z).le)).const_mul _).const_mul _
  have htarget_split : ∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) +
        (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))) =
      (∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z)))) +
      r⁻¹ * ((1 / 6 : ℝ) * ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z)) := by
    have hrew : (fun z : ℝ => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) +
          (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z)))) =
        fun z => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z))) +
          r⁻¹ * ((1 / 6 : ℝ) * (gaussPdf z * iteratedDeriv 3 F (t + z))) := by ext z; ring
    rw [hrew, integral_add hint_A hint_B, integral_const_mul, integral_const_mul]
  rw [htarget_split]
  set S_P := ∑' y : ℕ, poissonPmf u y * F (((y : ℝ) - r ^ 2) / r)
  set G_0 := gaussSmooth F (1 + t / (2 * r)) m
  set G_3 := (u / (6 * r ^ 3)) * gaussSmooth (iteratedDeriv 3 F) (1 + t / (2 * r)) m
  set I_A := ∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) + (t / 2) * iteratedDeriv 2 F (t + z)))
  set I_B := r⁻¹ * ((1 / 6 : ℝ) * ∫ z : ℝ, gaussPdf z * iteratedDeriv 3 F (t + z))
  have htri : S_P - (I_A + I_B) = (S_P - G_0 - G_3) + (G_0 - I_A) + (G_3 - I_B) := by ring
  rw [htri]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hconst : (M / 2) / r ^ 2 + (A ^ 4 / 32 + A ^ 2 / 8) * M / r ^ 2 + ((A + 1) ^ 3 * M) / r ^ 2 ≤
      (4 * (A + 1) ^ 4 * M) / r ^ 2 := by
    rw [show (M / 2) / r ^ 2 + (A ^ 4 / 32 + A ^ 2 / 8) * M / r ^ 2 + ((A + 1) ^ 3 * M) / r ^ 2 =
      ((1 / 2 + A ^ 4 / 32 + A ^ 2 / 8 + (A + 1) ^ 3) * M) / r ^ 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A, pow_nonneg hA 3, pow_nonneg hA 4]) hM) (sq_nonneg r)
  linarith

/-! ## 4. Symmetric Binary Poisson–Gaussian Contrast Expansion & Theorem 5 (Part 2) Complete -/

/-- Limiting Gaussian divergence `d_a(t)` for the symmetric binary prior `B_a = (1/2)(δ_{-a} + δ_a)`. -/
noncomputable def symBinaryGaussDiv (a t : ℝ) : ℝ :=
  t ^ 2 / 2 + a ^ 2 / 2 - ∫ z : ℝ, gaussPdf z * Real.log (Real.cosh (a * (t + z)))

/-- Limiting Gaussian binary-to-ternary contrast `H_gauss(a) = d_a(0) - (1/2)(d_a(a) + d_a(-a))`. -/
noncomputable def symBinaryGaussContrast (a : ℝ) : ℝ :=
  symBinaryGaussDiv a 0 - (1 / 2 : ℝ) * (symBinaryGaussDiv a a + symBinaryGaussDiv a (-a))

/-- Standardized Poisson mixture ratio for the symmetric binary prior `B_a = (1/2)(δ_{-a} + δ_a)`. -/
noncomputable def symBinaryPoissonM (r a v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.exp (poissonStdLLR r a v) + Real.exp (poissonStdLLR r (-a) v))

/-- Output PMF of the symmetric binary Poisson prior `B_a` at reference `r`. -/
noncomputable def symBinaryPoissonQ (r a : ℝ) (y : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (poissonPmf ((r + a / 2) ^ 2) y + poissonPmf ((r - a / 2) ^ 2) y)

/-- Poisson divergence `d_{r, B_a}(t) := KL(Pois((r + t/2)^2) ‖ Q_{r, B_a})`. -/
noncomputable def symBinaryPoissonDiv (r a t : ℝ) : ℝ :=
  poissonKL ((r + t / 2) ^ 2) (symBinaryPoissonQ r a)

/-- Symmetric binary Poisson contrast `g_sym(b, a) = d_{r, B_a}(0) - (1/2)(d_{r, B_a}(a) + d_{r, B_a}(-a))`
    at `r = b + a / 2`. -/
noncomputable def symBinaryPoissonContrast (b a : ℝ) : ℝ :=
  let r := b + a / 2
  symBinaryPoissonDiv r a 0 - (1 / 2 : ℝ) * (symBinaryPoissonDiv r a a + symBinaryPoissonDiv r a (-a))

/-- First-order `O(r^{-1})` correction `K_a(t)` from Appendix D (line 763), proved odd in `t`. -/
noncomputable def symBinaryCorrection (a t : ℝ) : ℝ :=
  let F : ℝ → ℝ := fun v => t * v - t ^ 2 / 2 - Real.log (Real.cosh (a * v)) + a ^ 2 / 2
  let J : ℝ → ℝ := fun v => (t ^ 3 / 12 - t ^ 2 * v / 4) - ((a ^ 3 / 12) * Real.tanh (a * v) - a ^ 2 * v / 4)
  ∫ z : ℝ, gaussPdf z * (J (t + z) + (t ^ 2 / 4) * deriv F (t + z) +
    (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))

/-- Cubic Taylor remainder for `Real.log (1 + w)` on `|w| ≤ 1 / 2`:
    `|Real.log (1 + w) - (w - w^2 / 2 + w^3 / 3)| ≤ w^4 / 2`. -/
lemma abs_log_one_add_sub_cubic_le_bw {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3)| ≤ w ^ 4 / 2 := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s * w) - (s * w - (s * w) ^ 2 / 2 + (s * w) ^ 3 / 3)
  let g' : ℝ → ℝ := fun s => -w * (s * w) ^ 3 / (1 + s * w)
  have h1pos : ∀ s ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ 1 + s * w := fun s hs => by
    have h1 : |s * w| ≤ 1 / 2 := by rw [abs_mul, abs_of_nonneg hs.1]; nlinarith [hs.2, abs_nonneg w]
    linarith [(abs_le.mp h1).1]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => by
    have hpos : 0 < 1 + s * w := by linarith [h1pos s hs]
    have h1 : HasDerivAt (fun t => t * w) w s := hasDerivAt_mul_const w
    have hlin : HasDerivAt (fun t => 1 + t * w) w s := h1.const_add 1
    have hlog := hlin.log hpos.ne'
    have h2 : HasDerivAt (fun t => (t * w) ^ 2 / 2) (w * (s * w)) s := by
      have := ((h1.pow 2).div_const 2); refine this.congr_deriv ?_; push_cast; ring
    have h3 : HasDerivAt (fun t => (t * w) ^ 3 / 3) (w * (s * w) ^ 2) s := by
      have := ((h1.pow 3).div_const 3); refine this.congr_deriv ?_; push_cast; ring
    refine (hlog.sub ((h1.sub h2).add h3)).congr_deriv ?_
    dsimp [g']
    have hne : 1 + s * w ≠ 0 := hpos.ne'
    calc w / (1 + s * w) - (w - w * (s * w) + w * (s * w) ^ 2)
        = (w - (w - w * (s * w) + w * (s * w) ^ 2) * (1 + s * w)) / (1 + s * w) := by
          rw [sub_div, mul_div_cancel_right₀ _ hne]
      _ = -w * (s * w) ^ 3 / (1 + s * w) := by congr 1; ring
  have hg'_cont : ContinuousOn g' (Icc 0 1) := by
    refine (continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).pow 3)).div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) fun s hs => (by linarith [h1pos s hs] : 1 + s * w ≠ 0)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s hs => hderiv s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
    (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3) := by simp [g]
  rw [hg1, hg0, sub_zero] at hftc
  rw [← hftc]
  calc |∫ s in (0 : ℝ)..1, g' s|
      ≤ ∫ s in (0 : ℝ)..1, |g' s| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (2 * w ^ 4 * s ^ 3) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hg'_cont.abs.intervalIntegrable_of_Icc zero_le_one)
          ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1) fun s hs => ?_
        dsimp [g']
        have hden := h1pos s hs
        rw [abs_div, abs_mul, abs_neg, abs_pow, abs_mul, abs_of_nonneg hs.1,
          abs_of_pos (by linarith : 0 < 1 + s * w)]
        rw [div_le_iff₀ (by linarith : 0 < 1 + s * w)]
        have hw4 : |w| * (s * |w|) ^ 3 = w ^ 4 * s ^ 3 := by
          have : |w| ^ 4 = w ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          calc |w| * (s * |w|) ^ 3 = |w| ^ 4 * s ^ 3 := by ring
            _ = w ^ 4 * s ^ 3 := by rw [this]
        rw [hw4]
        have hnn : 0 ≤ w ^ 4 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg hs.1 3)
        nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * (w ^ 4 * s ^ 3) by positivity)]
    _ = w ^ 4 / 2 := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- Exact 1st-order expansion of `poissonStdLLR r t v` with global `O((1 + |v|) / r^2)` remainder. -/
lemma poissonStdLLR_expansion {A t r : ℝ} (hA : 0 ≤ A) (ht : |t| ≤ A) (hr : 2 * A + 2 ≤ r) (v : ℝ) :
    |poissonStdLLR r t v - ((t * v - t ^ 2 / 2) + r⁻¹ * (t ^ 3 / 12 - t ^ 2 * v / 4))| ≤
      (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by
  have hr_pos : 0 < r := by linarith
  set w := t / (2 * r)
  have hw : |w| ≤ 1 / 2 := by
    dsimp [w]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]; linarith
  have hcub := abs_log_one_add_sub_cubic_le_bw hw
  have hrew : poissonStdLLR r t v - ((t * v - t ^ 2 / 2) + r⁻¹ * (t ^ 3 / 12 - t ^ 2 * v / 4)) =
      2 * (r ^ 2 + r * v) * (Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3)) + t ^ 3 * v / (12 * r ^ 2) := by
    unfold poissonStdLLR; dsimp [w]; field_simp [hr_pos.ne']; ring
  rw [hrew]
  have hw4 : w ^ 4 ≤ A ^ 4 / (16 * r ^ 4) := by
    dsimp [w]; rw [div_pow, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have ht4 : t ^ 4 ≤ A ^ 4 := by
      rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 4
    exact div_le_div_of_nonneg_right ht4 (by positivity)
  have h1 : |2 * (r ^ 2 + r * v) * (Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3))| ≤ A ^ 4 * (1 + |v|) / r ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |r ^ 2 + r * v| ≤ r ^ 2 * (1 + |v|) := by
      have h := abs_add_le (r ^ 2) (r * v)
      rw [abs_of_nonneg (sq_nonneg r), abs_mul, abs_of_pos hr_pos] at h
      have hrv : r * |v| ≤ r ^ 2 * |v| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg v)
      nlinarith
    calc 2 * |r ^ 2 + r * v| * |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3)|
        ≤ 2 * (r ^ 2 * (1 + |v|)) * (A ^ 4 / (32 * r ^ 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num))
            (hcub.trans ((div_le_div_of_nonneg_right hw4 (by norm_num)).trans_eq (by ring))) (abs_nonneg _) (by positivity)
      _ = A ^ 4 * (1 + |v|) / (16 * r ^ 2) := by field_simp [hr_pos.ne']; ring
      _ ≤ A ^ 4 * (1 + |v|) / r ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg r])
  have h2 : |t ^ 3 * v / (12 * r ^ 2)| ≤ A ^ 3 * (1 + |v|) / r ^ 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 12 * r ^ 2)]
    have ht3 : |t| ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
    calc |t| ^ 3 * |v| / (12 * r ^ 2) ≤ A ^ 3 * (1 + |v|) / (12 * r ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul ht3 (by linarith) (abs_nonneg v) (pow_nonneg hA 3)) (by positivity)
      _ ≤ A ^ 3 * (1 + |v|) / r ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg r])
  refine (abs_add_le _ _).trans ?_
  have hsum : A ^ 4 * (1 + |v|) / r ^ 2 + A ^ 3 * (1 + |v|) / r ^ 2 = (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by ring
  linarith

/-- Uniform `C^6` derivative bounds for `v ↦ Real.log (Real.cosh (a * v))` on `ℝ`. -/
lemma log_cosh_contDiff_bounds (a : ℝ) :
    ContDiff ℝ 6 (fun v : ℝ => Real.log (Real.cosh (a * v))) ∧
    ∀ j, 1 ≤ j → j ≤ 6 → ∀ v : ℝ,
      |iteratedDeriv j (fun x : ℝ => Real.log (Real.cosh (a * x))) v| ≤ 256 * (|a| + 1) ^ 6 := by
  -- First compute `iteratedDeriv j (fun x => Real.log (Real.cosh x))` explicitly for `j = 1..6` in terms of `tanh x`!
  have hcosh_pos : ∀ x : ℝ, 0 < Real.cosh x := Real.cosh_pos
  have htanh_bd : ∀ x : ℝ, |Real.tanh x| ≤ 1 := fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (hcosh_pos x), div_le_one (hcosh_pos x)]
    have hsq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_pos (hcosh_pos x)] at habs
  have hd_tanh : ∀ x : ℝ, HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := fun x => by
    have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t := by ext t; exact Real.tanh_eq_sinh_div_cosh t
    rw [heq]
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (hcosh_pos x).ne'
    refine h.congr_deriv ?_
    have hsq := Real.cosh_sq_sub_sinh_sq x
    field_simp [(hcosh_pos x).ne']
  have hd_logcosh : ∀ x : ℝ, HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.tanh x) x := fun x => by
    have h := (Real.hasDerivAt_cosh x).log (hcosh_pos x).ne'
    refine h.congr_deriv ?_; rw [Real.tanh_eq_sinh_div_cosh]
  -- Explicit derivatives of `g_a(x) := log (cosh (a * x))`:
  let T : ℝ → ℝ := fun x => Real.tanh (a * x)
  have hdT : ∀ x : ℝ, HasDerivAt T (a * (1 - T x ^ 2)) x := fun x => by
    have h := (hd_tanh (a * x)).comp x (by simpa using (hasDerivAt_id x).const_mul a)
    exact h.congr_deriv (by dsimp [T]; ring)
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t => Real.log (Real.cosh (a * t))) (a * T x) x := fun x => by
    have h := (hd_logcosh (a * x)).comp x (by simpa using (hasDerivAt_id x).const_mul a)
    exact h.congr_deriv (by dsimp [T]; ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t => a * T t) (a ^ 2 * (1 - T x ^ 2)) x := fun x =>
    ((hdT x).const_mul a).congr_deriv (by ring)
  have hd3 : ∀ x : ℝ, HasDerivAt (fun t => a ^ 2 * (1 - T t ^ 2))
      (a ^ 3 * (-2 * T x * (1 - T x ^ 2))) x := fun x => by
    have h := (((hdT x).pow 2).const_sub 1).const_mul (a ^ 2)
    exact h.congr_deriv (by ring)
  have hd4 : ∀ x : ℝ, HasDerivAt (fun t => a ^ 3 * (-2 * T t * (1 - T t ^ 2)))
      (a ^ 4 * ((1 - T x ^ 2) * (-2 + 6 * T x ^ 2))) x := fun x => by
    have h1 : HasDerivAt (fun t => -2 * T t + 2 * T t ^ 3)
        ((-2 + 6 * T x ^ 2) * (a * (1 - T x ^ 2))) x := by
      have ha := (hdT x).const_mul (-2)
      have hb := ((hdT x).pow 3).const_mul 2
      exact (ha.add hb).congr_deriv (by ring)
    have heq : (fun t => a ^ 3 * (-2 * T t * (1 - T t ^ 2))) = fun t => a ^ 3 * (-2 * T t + 2 * T t ^ 3) := by ext t; ring
    rw [heq]; exact (h1.const_mul (a ^ 3)).congr_deriv (by ring)
  have hd5 : ∀ x : ℝ, HasDerivAt (fun t => a ^ 4 * ((1 - T t ^ 2) * (-2 + 6 * T t ^ 2)))
      (a ^ 5 * ((1 - T x ^ 2) * (16 * T x - 24 * T x ^ 3))) x := fun x => by
    have h1 : HasDerivAt (fun t => -2 + 8 * T t ^ 2 - 6 * T t ^ 4)
        ((16 * T x - 24 * T x ^ 3) * (a * (1 - T x ^ 2))) x := by
      have ha := (((hdT x).pow 2).const_mul 8).const_add (-2)
      have hb := ((hdT x).pow 4).const_mul 6
      exact (ha.sub hb).congr_deriv (by ring)
    have heq : (fun t => a ^ 4 * ((1 - T t ^ 2) * (-2 + 6 * T t ^ 2))) = fun t => a ^ 4 * (-2 + 8 * T t ^ 2 - 6 * T t ^ 4) := by ext t; ring
    rw [heq]; exact (h1.const_mul (a ^ 4)).congr_deriv (by ring)
  have hd6 : ∀ x : ℝ, HasDerivAt (fun t => a ^ 5 * ((1 - T t ^ 2) * (16 * T t - 24 * T t ^ 3)))
      (a ^ 6 * ((1 - T x ^ 2) * (16 - 120 * T x ^ 2 + 120 * T x ^ 4))) x := fun x => by
    have h1 : HasDerivAt (fun t => 16 * T t - 40 * T t ^ 3 + 24 * T t ^ 5)
        ((16 - 120 * T x ^ 2 + 120 * T x ^ 4) * (a * (1 - T x ^ 2))) x := by
      have ha := (hdT x).const_mul 16
      have hb := ((hdT x).pow 3).const_mul 40
      have hc := ((hdT x).pow 5).const_mul 24
      exact ((ha.sub hb).add hc).congr_deriv (by ring)
    have heq : (fun t => a ^ 5 * ((1 - T t ^ 2) * (16 * T t - 24 * T t ^ 3))) =
        fun t => a ^ 5 * (16 * T t - 40 * T t ^ 3 + 24 * T t ^ 5) := by ext t; ring
    rw [heq]; exact (h1.const_mul (a ^ 5)).congr_deriv (by ring)
  have hT_cont : Continuous T := (Real.continuous_sinh.div Real.continuous_cosh fun x => (hcosh_pos x).ne').congr
    (fun x => (Real.tanh_eq_sinh_div_cosh x).symm) |>.comp (continuous_const.mul continuous_id)
  -- `ContDiff ℝ 6` by chaining `contDiff_succ_iff_deriv` 6 times:
  have hcd5 : ContDiff ℝ 1 (fun t => a ^ 5 * ((1 - T t ^ 2) * (16 * T t - 24 * T t ^ 3))) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hd6 x).differentiableAt,
      (by fun_prop : Continuous fun x => a ^ 6 * ((1 - T x ^ 2) * (16 - 120 * T x ^ 2 + 120 * T x ^ 4))).congr
        fun x => (hd6 x).deriv.symm⟩
  have hcd4 : ContDiff ℝ 2 (fun t => a ^ 4 * ((1 - T t ^ 2) * (-2 + 6 * T t ^ 2))) := by
    have heq : deriv (fun t => a ^ 4 * ((1 - T t ^ 2) * (-2 + 6 * T t ^ 2))) =
        fun t => a ^ 5 * ((1 - T t ^ 2) * (16 * T t - 24 * T t ^ 3)) := funext fun x => (hd5 x).deriv
    exact contDiff_succ_iff_deriv (n := (1 : ℕ)).mpr ⟨fun x => (hd5 x).differentiableAt, by simp, heq ▸ hcd5⟩
  have hcd3 : ContDiff ℝ 3 (fun t => a ^ 3 * (-2 * T t * (1 - T t ^ 2))) := by
    have heq : deriv (fun t => a ^ 3 * (-2 * T t * (1 - T t ^ 2))) =
        fun t => a ^ 4 * ((1 - T t ^ 2) * (-2 + 6 * T t ^ 2)) := funext fun x => (hd4 x).deriv
    exact contDiff_succ_iff_deriv (n := (2 : ℕ)).mpr ⟨fun x => (hd4 x).differentiableAt, by simp, heq ▸ hcd4⟩
  have hcd2 : ContDiff ℝ 4 (fun t => a ^ 2 * (1 - T t ^ 2)) := by
    have heq : deriv (fun t => a ^ 2 * (1 - T t ^ 2)) =
        fun t => a ^ 3 * (-2 * T t * (1 - T t ^ 2)) := funext fun x => (hd3 x).deriv
    exact contDiff_succ_iff_deriv (n := (3 : ℕ)).mpr ⟨fun x => (hd3 x).differentiableAt, by simp, heq ▸ hcd3⟩
  have hcd1 : ContDiff ℝ 5 (fun t => a * T t) := by
    have heq : deriv (fun t => a * T t) = fun t => a ^ 2 * (1 - T t ^ 2) := funext fun x => (hd2 x).deriv
    exact contDiff_succ_iff_deriv (n := (4 : ℕ)).mpr ⟨fun x => (hd2 x).differentiableAt, by simp, heq ▸ hcd2⟩
  have hcd0 : ContDiff ℝ 6 (fun t => Real.log (Real.cosh (a * t))) := by
    have heq : deriv (fun t => Real.log (Real.cosh (a * t))) = fun t => a * T t := funext fun x => (hd1 x).deriv
    exact contDiff_succ_iff_deriv (n := (5 : ℕ)).mpr ⟨fun x => (hd1 x).differentiableAt, by simp, heq ▸ hcd1⟩
  -- Compute exact `iteratedDeriv j` for `j = 1..6` and bound each by `256 * (|a| + 1)^6`:
  have hi1 : iteratedDeriv 1 (fun x => Real.log (Real.cosh (a * x))) = fun x => a * T x := by
    ext x; rw [iteratedDeriv_one]; exact (hd1 x).deriv
  have hi2 : iteratedDeriv 2 (fun x => Real.log (Real.cosh (a * x))) = fun x => a ^ 2 * (1 - T x ^ 2) := by
    ext x; rw [iteratedDeriv_succ, hi1]; exact (hd2 x).deriv
  have hi3 : iteratedDeriv 3 (fun x => Real.log (Real.cosh (a * x))) = fun x => a ^ 3 * (-2 * T x * (1 - T x ^ 2)) := by
    ext x; rw [iteratedDeriv_succ, hi2]; exact (hd3 x).deriv
  have hi4 : iteratedDeriv 4 (fun x => Real.log (Real.cosh (a * x))) = fun x => a ^ 4 * ((1 - T x ^ 2) * (-2 + 6 * T x ^ 2)) := by
    ext x; rw [iteratedDeriv_succ, hi3]; exact (hd4 x).deriv
  have hi5 : iteratedDeriv 5 (fun x => Real.log (Real.cosh (a * x))) = fun x => a ^ 5 * ((1 - T x ^ 2) * (16 * T x - 24 * T x ^ 3)) := by
    ext x; rw [iteratedDeriv_succ, hi4]; exact (hd5 x).deriv
  have hi6 : iteratedDeriv 6 (fun x => Real.log (Real.cosh (a * x))) = fun x => a ^ 6 * ((1 - T x ^ 2) * (16 - 120 * T x ^ 2 + 120 * T x ^ 4)) := by
    ext x; rw [iteratedDeriv_succ, hi5]; exact (hd6 x).deriv
  refine ⟨hcd0, fun j hj1 hj6 v => ?_⟩
  have hTv : |T v| ≤ 1 := htanh_bd (a * v)
  have hTv2 : T v ^ 2 ≤ 1 := by rw [← sq_abs (T v)]; nlinarith [abs_nonneg (T v)]
  have h1T : 0 ≤ 1 - T v ^ 2 ∧ 1 - T v ^ 2 ≤ 1 := ⟨by linarith, by linarith [sq_nonneg (T v)]⟩
  have ha_pow : ∀ k ≤ 6, |a| ^ k ≤ (|a| + 1) ^ 6 := fun k hk =>
    (pow_le_pow_left₀ (abs_nonneg a) (by linarith) k).trans (pow_le_pow_right₀ (by linarith [abs_nonneg a]) hk)
  have h_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases h_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hi1]; dsimp only; rw [abs_mul]; nlinarith [ha_pow 1 (by norm_num), abs_nonneg a, hTv]
  · rw [hi2]; dsimp only; rw [abs_mul, abs_pow, abs_of_nonneg h1T.1]; nlinarith [ha_pow 2 (by norm_num), pow_nonneg (abs_nonneg a) 2, h1T.2]
  · rw [hi3]; dsimp only; rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h1T.1]
    have h1 : 2 * |T v| * (1 - T v ^ 2) ≤ 2 := by nlinarith [hTv, h1T.1, h1T.2, abs_nonneg (T v)]
    have h2 := mul_le_mul (ha_pow 3 (by norm_num)) h1 (by positivity) (by positivity)
    linarith [h2, pow_nonneg (show 0 ≤ |a| + 1 by positivity) 6]
  · rw [hi4]; dsimp only; rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg h1T.1]
    have hpoly : |-2 + 6 * T v ^ 2| ≤ 8 := abs_le.mpr ⟨by linarith [sq_nonneg (T v)], by linarith⟩
    have h1 : (1 - T v ^ 2) * |-2 + 6 * T v ^ 2| ≤ 8 := by nlinarith [hpoly, h1T.1, h1T.2, abs_nonneg (-2 + 6 * T v ^ 2)]
    have h2 := mul_le_mul (ha_pow 4 (by norm_num)) h1 (by positivity) (by positivity)
    linarith [h2, pow_nonneg (show 0 ≤ |a| + 1 by positivity) 6]
  · rw [hi5]; dsimp only; rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg h1T.1]
    have hTv3 : |T v ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hTv
    have hpoly : |16 * T v - 24 * T v ^ 3| ≤ 40 := by
      calc |16 * T v - 24 * T v ^ 3| ≤ |16 * T v| + |24 * T v ^ 3| := abs_sub _ _
        _ = 16 * |T v| + 24 * |T v ^ 3| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        _ ≤ 40 := by linarith
    have h1 : (1 - T v ^ 2) * |16 * T v - 24 * T v ^ 3| ≤ 40 := by nlinarith [hpoly, h1T.1, h1T.2, abs_nonneg (16 * T v - 24 * T v ^ 3)]
    have h2 := mul_le_mul (ha_pow 5 (by norm_num)) h1 (by positivity) (by positivity)
    linarith [h2, pow_nonneg (show 0 ≤ |a| + 1 by positivity) 6]
  · rw [hi6]; dsimp only; rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg h1T.1]
    have hTv4 : T v ^ 4 ≤ 1 := by rw [show T v ^ 4 = (T v ^ 2) ^ 2 by ring]; nlinarith [sq_nonneg (T v)]
    have hpoly : |16 - 120 * T v ^ 2 + 120 * T v ^ 4| ≤ 256 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (T v)], by nlinarith [sq_nonneg (T v)]⟩
    have h1 : (1 - T v ^ 2) * |16 - 120 * T v ^ 2 + 120 * T v ^ 4| ≤ 256 := by
      nlinarith [hpoly, h1T.1, h1T.2, abs_nonneg (16 - 120 * T v ^ 2 + 120 * T v ^ 4)]
    have h2 := mul_le_mul (ha_pow 6 le_rfl) h1 (by positivity) (by positivity)
    linarith

/-- **Oddness of the First-Order Correction `K_a(-t) = -K_a(t)` (Appendix D, line 763):** -/
theorem symBinaryCorrection_odd (a t : ℝ) :
    symBinaryCorrection a (-t) = -symBinaryCorrection a t := by
  unfold symBinaryCorrection
  -- Change of variable `z ↦ -z` in `∫ z, gaussPdf z * (...)`!
  conv_lhs => rw [← MeasureTheory.integral_neg_eq_self]
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have hg_even : gaussPdf (-z) = gaussPdf z := by unfold gaussPdf; congr 2; ring
  rw [hg_even]
  -- Let `L(v) := log (cosh (a * v))`, which is even: `L(-v) = L(v)`, so `L'(-v) = -L'(v)`, `L''(-v) = L''(v)`, `L'''(-v) = -L'''(v)`!
  let L : ℝ → ℝ := fun v => Real.log (Real.cosh (a * v))
  have hL_even : ∀ v, L (-v) = L v := fun v => by dsimp [L]; rw [mul_neg, Real.cosh_neg]
  have hL_cd : ContDiff ℝ 6 L := (log_cosh_contDiff_bounds a).1
  have hL1_cd : ContDiff ℝ 5 (deriv L) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) L from hL_cd)).2.2
  have hL2_cd : ContDiff ℝ 4 (iteratedDeriv 2 L) := by
    have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) _ from hL1_cd)).2.2
    have heq : iteratedDeriv 2 L = deriv (deriv L) := by ext x; simp [iteratedDeriv_succ]
    rwa [heq]
  have hL1_odd : ∀ v, deriv L (-v) = -deriv L v := fun v => by
    have h1 : HasDerivAt (fun x => L (-x)) (-deriv L (-v)) v := by
      have := (hL_cd.differentiable (by norm_num) (-v)).hasDerivAt.comp v (hasDerivAt_neg v)
      exact this.congr_deriv (by ring)
    have h2 : (fun x => L (-x)) = L := funext hL_even
    rw [h2] at h1
    linarith [h1.deriv]
  have hL2_even : ∀ v, iteratedDeriv 2 L (-v) = iteratedDeriv 2 L v := fun v => by
    have h1 : HasDerivAt (fun x => deriv L (-x)) (-iteratedDeriv 2 L (-v)) v := by
      have hd := (hL1_cd.differentiable (by norm_num) (-v)).hasDerivAt.comp v (hasDerivAt_neg v)
      have h2eq : deriv (deriv L) (-v) = iteratedDeriv 2 L (-v) := by simp [iteratedDeriv_succ]
      rw [h2eq] at hd
      exact hd.congr_deriv (by ring)
    have h2 : (fun x => deriv L (-x)) = fun x => -deriv L x := funext hL1_odd
    rw [h2] at h1
    have h3 : HasDerivAt (fun x => -deriv L x) (-iteratedDeriv 2 L v) v := by
      have := (hL1_cd.differentiable (by norm_num) v).hasDerivAt.neg
      have h2eq : deriv (deriv L) v = iteratedDeriv 2 L v := by simp [iteratedDeriv_succ]
      rwa [h2eq] at this
    linarith [h1.unique h3]
  have hL3_odd : ∀ v, iteratedDeriv 3 L (-v) = -iteratedDeriv 3 L v := fun v => by
    have h1 : HasDerivAt (fun x => iteratedDeriv 2 L (-x)) (-iteratedDeriv 3 L (-v)) v := by
      have hd := (hL2_cd.differentiable (by norm_num) (-v)).hasDerivAt.comp v (hasDerivAt_neg v)
      rw [← iteratedDeriv_succ] at hd
      exact hd.congr_deriv (by ring)
    have h2 : (fun x => iteratedDeriv 2 L (-x)) = iteratedDeriv 2 L := funext hL2_even
    rw [h2] at h1
    have h3 : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L v) v := by
      have := (hL2_cd.differentiable (by norm_num) v).hasDerivAt
      rwa [← iteratedDeriv_succ] at this
    linarith [h1.unique h3]
  -- Derivatives of `F_t(v) = t * v - t^2/2 - L(v) + a^2/2` and `F_{-t}(v)`:
  have hFd1 : ∀ s v, deriv (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) v = s - deriv L v := fun s v => by
    have h1 : HasDerivAt (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) (s - deriv L v) v := by
      have ha : HasDerivAt (fun x => s * x - s ^ 2 / 2) s v := by
        simpa using ((hasDerivAt_id v).const_mul s).sub_const (s ^ 2 / 2)
      exact ((ha.sub (hL_cd.differentiable (by norm_num) v).hasDerivAt).add_const (a ^ 2 / 2))
    exact h1.deriv
  have hFd2 : ∀ s v, iteratedDeriv 2 (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) v = -iteratedDeriv 2 L v := fun s v => by
    have h2eq : iteratedDeriv 2 (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) v =
        deriv (deriv (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2)) v := by simp [iteratedDeriv_succ]
    rw [h2eq]
    have heq : deriv (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) = fun x => s - deriv L x := funext (hFd1 s)
    rw [heq]
    have h1 : HasDerivAt (fun x => s - deriv L x) (-iteratedDeriv 2 L v) v := by
      have := (hL1_cd.differentiable (by norm_num) v).hasDerivAt.const_sub s
      have h2L : deriv (deriv L) v = iteratedDeriv 2 L v := by simp [iteratedDeriv_succ]
      rwa [h2L] at this
    exact h1.deriv
  have hFd3 : ∀ s v, iteratedDeriv 3 (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) v = -iteratedDeriv 3 L v := fun s v => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 2 (fun x => s * x - s ^ 2 / 2 - L x + a ^ 2 / 2) = fun x => -iteratedDeriv 2 L x := funext (hFd2 s)
    rw [heq]
    have h1 : HasDerivAt (fun x => -iteratedDeriv 2 L x) (-iteratedDeriv 3 L v) v := by
      have := (hL2_cd.differentiable (by norm_num) v).hasDerivAt.neg
      rwa [← iteratedDeriv_succ] at this
    exact h1.deriv
  have htanh_odd : Real.tanh (a * (-t + -z)) = -Real.tanh (a * (t + z)) := by
    rw [show a * (-t + -z) = -(a * (t + z)) by ring, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_neg, Real.cosh_neg, neg_div]
  rw [hFd1 (-t) (-t + -z), hFd2 (-t) (-t + -z), hFd3 (-t) (-t + -z),
    hFd1 t (t + z), hFd2 t (t + z), hFd3 t (t + z),
    show -t + -z = -(t + z) by ring, hL1_odd (t + z), hL2_even (t + z), hL3_odd (t + z)]
  rw [show -t + -z = -(t + z) by ring] at htanh_odd
  rw [htanh_odd]; ring

set_option maxHeartbeats 2400000 in
/-- **Symmetric Binary Poisson Divergence 1st-Order Expansion (`d_{r, B_a}(t) = d_a(t) + r⁻¹ K_a(t) + O(r^{-2})`):** -/
theorem poisson_binary_divergence_expansion {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a t r : ℝ}, 0 ≤ a → a ≤ A → |t| ≤ A → 2 * A + 2 ≤ r →
      |symBinaryPoissonDiv r a t - (symBinaryGaussDiv a t + r⁻¹ * symBinaryCorrection a t)| ≤ C / r ^ 2 := by
  -- Explicit constant `C(A)` depending only on `A`:
  set M_F : ℝ := 256 * (A + 1) ^ 6 + A + 1
  set C_rem : ℝ := 4 * (A ^ 4 + A ^ 3) + (A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 2
  set C_J : ℝ := (A + 1) ^ 4 * (256 * (A + 1) ^ 6 + A ^ 2 + 1)
  set C_tot : ℝ := 4 * (A + 1) ^ 4 * M_F + C_rem * (1 + 4 * (A + 1) ^ 2 + 4) + (A + 1) ^ 2 * C_J
  refine ⟨C_tot, by positivity, fun {a t r} ha0 haA ht hr => ?_⟩
  have hr_pos : 0 < r := by linarith
  have hrt_pos : 0 < r + t / 2 := by linarith [(abs_le.mp ht).1]
  have hra_p : 0 < r + a / 2 := by linarith
  have hra_m : 0 < r - a / 2 := by linarith
  set u : ℝ := (r + t / 2) ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hrt_pos
  -- Step 1: Exact ratio representation `symBinaryPoissonDiv r a t = ∑' y, poissonPmf u y * (poissonStdLLR r t v_y - log (symBinaryPoissonM r a v_y))`!
  have hrat_pmf : ∀ s : ℝ, 0 < r + s / 2 → ∀ y : ℕ,
      poissonPmf ((r + s / 2) ^ 2) y = poissonPmf (r ^ 2) y * Real.exp (poissonStdLLR r s (((y : ℝ) - r ^ 2) / r)) := by
    intro s hrs y
    have h1s_pos : 0 < 1 + s / (2 * r) := by
      have : 1 + s / (2 * r) = (r + s / 2) / r := by field_simp [hr_pos.ne']
      rw [this]; exact div_pos hrs hr_pos
    unfold poissonPmf poissonStdLLR
    have hy_eq : r ^ 2 + r * (((y : ℝ) - r ^ 2) / r) = (y : ℝ) := by field_simp [hr_pos.ne']; ring
    rw [hy_eq]
    have hexp_split : Real.exp (2 * (y : ℝ) * Real.log (1 + s / (2 * r)) - r * s - s ^ 2 / 4) =
        Real.exp (2 * (y : ℝ) * Real.log (1 + s / (2 * r))) * Real.exp (-(r * s + s ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hexp_pow : Real.exp (2 * (y : ℝ) * Real.log (1 + s / (2 * r))) = ((1 + s / (2 * r)) ^ 2) ^ y := by
      rw [show 2 * (y : ℝ) * Real.log (1 + s / (2 * r)) = (y : ℕ) * (2 * Real.log (1 + s / (2 * r))) by ring,
        Real.exp_nat_mul, show (2 : ℝ) * Real.log (1 + s / (2 * r)) = ((2 : ℕ) : ℝ) * Real.log (1 + s / (2 * r)) by norm_num,
        Real.exp_nat_mul, Real.exp_log h1s_pos]
    rw [hexp_pow]
    have hu_fac : (r + s / 2) ^ 2 = r ^ 2 * (1 + s / (2 * r)) ^ 2 := by field_simp [hr_pos.ne']
    rw [hu_fac, mul_pow]
    have hexp_u : Real.exp (-(r ^ 2 * (1 + s / (2 * r)) ^ 2)) =
        Real.exp (-(r ^ 2)) * Real.exp (-(r * s + s ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hr_pos.ne']; ring
    rw [hexp_u]; ring
  have hQ_eq : ∀ y : ℕ, symBinaryPoissonQ r a y = poissonPmf (r ^ 2) y * symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r) := fun y => by
    unfold symBinaryPoissonQ symBinaryPoissonM
    rw [hrat_pmf a hra_p y, show r - a / 2 = r + (-a) / 2 by ring, hrat_pmf (-a) (by linarith) y]; ring
  have hQ_pos : ∀ y : ℕ, 0 < symBinaryPoissonQ r a y := fun y => by
    unfold symBinaryPoissonQ
    have h1 := poissonPmf_pos (sq_pos_of_pos hra_p) y
    have h2 := poissonPmf_pos (sq_pos_of_pos hra_m) y
    linarith
  have hM_pos : ∀ v : ℝ, 0 < symBinaryPoissonM r a v := fun v => by
    unfold symBinaryPoissonM; positivity
  have hQ_hasSum : HasSum (symBinaryPoissonQ r a) 1 := by
    unfold symBinaryPoissonQ
    have h := ((poissonPmf_hasSum_one (sq_nonneg (r + a / 2))).add
      (poissonPmf_hasSum_one (sq_nonneg (r - a / 2)))).mul_left (1 / 2 : ℝ)
    have h1 : (1 / 2 : ℝ) * (1 + 1) = 1 := by norm_num
    rw [h1] at h; exact h
  -- Step 2: Global pointwise `O((1 + v^2) / r^2)` bound on `(poissonStdLLR r t v - log (symBinaryPoissonM r a v)) - (F(v) + r⁻¹ J(v))`!
  let F : ℝ → ℝ := fun v => t * v - t ^ 2 / 2 - Real.log (Real.cosh (a * v)) + a ^ 2 / 2
  let J : ℝ → ℝ := fun v => (t ^ 3 / 12 - t ^ 2 * v / 4) - ((a ^ 3 / 12) * Real.tanh (a * v) - a ^ 2 * v / 4)
  have hpt_rem : ∀ v : ℝ, |(poissonStdLLR r t v - Real.log (symBinaryPoissonM r a v)) - (F v + r⁻¹ * J v)| ≤
      C_rem * (1 + v ^ 2) / r ^ 2 := by
    intro v
    have hllr_t := poissonStdLLR_expansion hA ht hr v
    have hllr_ap := poissonStdLLR_expansion hA (by rwa [abs_of_nonneg ha0]) hr v
    have hllr_am := poissonStdLLR_expansion hA (by rw [abs_neg, abs_of_nonneg ha0]; exact haA) hr v
    -- Rewrite `symBinaryPoissonM r a v = (exp(-a^2/2) * cosh(a v)) * ((1 - p) exp(δ_m) + p exp(δ_p))`:
    set δ_p := poissonStdLLR r a v - (a * v - a ^ 2 / 2)
    set δ_m := poissonStdLLR r (-a) v - (-a * v - a ^ 2 / 2)
    set p := Real.exp (a * v) / (Real.exp (a * v) + Real.exp (-(a * v)))
    have hden_pos : 0 < Real.exp (a * v) + Real.exp (-(a * v)) := by positivity
    have hp0 : 0 ≤ p := div_nonneg (Real.exp_pos _).le hden_pos.le
    have hp1 : p ≤ 1 := (div_le_one hden_pos).mpr (by linarith [Real.exp_pos (-(a * v))])
    have h1mp : 1 - p = Real.exp (-(a * v)) / (Real.exp (a * v) + Real.exp (-(a * v))) := by
      dsimp [p]; field_simp [hden_pos.ne']; ring
    have hp_tanh : p - (1 - p) = Real.tanh (a * v) := by
      rw [h1mp, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      dsimp [p]; field_simp [hden_pos.ne']
    have hM_fac : symBinaryPoissonM r a v =
        (Real.exp (-(a ^ 2) / 2) * Real.cosh (a * v)) * ((1 - p) * Real.exp δ_m + p * Real.exp δ_p) := by
      unfold symBinaryPoissonM; rw [Real.cosh_eq, h1mp]; dsimp [p, δ_p, δ_m]
      have he1 : Real.exp (-(a ^ 2) / 2) * Real.exp (a * v) * Real.exp (poissonStdLLR r a v - (a * v - a ^ 2 / 2)) =
          Real.exp (poissonStdLLR r a v) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(a ^ 2) / 2) * Real.exp (-(a * v)) * Real.exp (poissonStdLLR r (-a) v - (-a * v - a ^ 2 / 2)) =
          Real.exp (poissonStdLLR r (-a) v) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hne := hden_pos.ne'
      calc (1 / 2 : ℝ) * (Real.exp (poissonStdLLR r a v) + Real.exp (poissonStdLLR r (-a) v))
          = (1 / 2 : ℝ) * (Real.exp (-(a ^ 2) / 2) * Real.exp (a * v) * Real.exp (poissonStdLLR r a v - (a * v - a ^ 2 / 2)) +
              Real.exp (-(a ^ 2) / 2) * Real.exp (-(a * v)) * Real.exp (poissonStdLLR r (-a) v - (-a * v - a ^ 2 / 2))) := by
            rw [he1, he2]
        _ = (Real.exp (-(a ^ 2) / 2) * ((Real.exp (a * v) + Real.exp (-(a * v))) / 2)) *
              (Real.exp (-(a * v)) / (Real.exp (a * v) + Real.exp (-(a * v))) *
                Real.exp (poissonStdLLR r (-a) v - (-a * v - a ^ 2 / 2)) +
              Real.exp (a * v) / (Real.exp (a * v) + Real.exp (-(a * v))) *
                Real.exp (poissonStdLLR r a v - (a * v - a ^ 2 / 2))) := by
            field_simp [hne]; ring
    have hlogM : Real.log (symBinaryPoissonM r a v) =
        Real.log (Real.cosh (a * v)) - a ^ 2 / 2 + Real.log ((1 - p) * Real.exp δ_m + p * Real.exp δ_p) := by
      rw [hM_fac, Real.log_mul (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
        (by
          have h1 : 0 < (1 - p) * Real.exp δ_m + p * Real.exp δ_p := by
            have : 0 < p * Real.exp δ_p := mul_pos (div_pos (Real.exp_pos _) hden_pos) (Real.exp_pos _)
            linarith [mul_nonneg (show 0 ≤ 1 - p by linarith) (Real.exp_pos δ_m).le]
          exact h1.ne'),
        Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]; ring
    have hpop := popoviciu_log_two_point_exp hp0 hp1 δ_m δ_p
    -- Bound `|δ_p - δ_m|`:
    have hδp_bd : |δ_p - r⁻¹ * (a ^ 3 / 12 - a ^ 2 * v / 4)| ≤ (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by
      dsimp [δ_p]; simpa [sub_sub] using hllr_ap
    have hδm_bd : |δ_m - r⁻¹ * (-a ^ 3 / 12 - a ^ 2 * v / 4)| ≤ (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by
      dsimp [δ_m]
      have hrew : poissonStdLLR r (-a) v - (-a * v - a ^ 2 / 2) - r⁻¹ * (-a ^ 3 / 12 - a ^ 2 * v / 4) =
          poissonStdLLR r (-a) v - ((-a * v - (-a) ^ 2 / 2) + r⁻¹ * ((-a) ^ 3 / 12 - (-a) ^ 2 * v / 4)) := by ring
      rw [hrew]; exact hllr_am
    have hδ_diff : |δ_m - δ_p| ≤ (A ^ 4 + A ^ 3 + A ^ 3 / 6) * (1 + |v|) / r := by
      have hrew : δ_m - δ_p = (δ_m - r⁻¹ * (-a ^ 3 / 12 - a ^ 2 * v / 4)) -
          (δ_p - r⁻¹ * (a ^ 3 / 12 - a ^ 2 * v / 4)) - r⁻¹ * (a ^ 3 / 6) := by ring
      rw [hrew]
      have ha3 : a ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ ha0 haA 3
      have h1 : |r⁻¹ * (a ^ 3 / 6)| ≤ (A ^ 3 / 6) * (1 + |v|) / r := by
        rw [abs_mul, abs_inv, abs_of_pos hr_pos, abs_of_nonneg (by positivity : 0 ≤ a ^ 3 / 6), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg v, pow_nonneg hA 3]) hr_pos.le
      have h2 : (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 ≤ ((A ^ 4 + A ^ 3) / 2) * (1 + |v|) / r := by
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        have hpos : 0 ≤ (A ^ 4 + A ^ 3) * (1 + |v|) := by positivity
        have hr2 : 2 * r ≤ r ^ 2 := by nlinarith [hr, hA]
        nlinarith [mul_le_mul_of_nonneg_left hr2 hpos]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      have hsum : ((A ^ 4 + A ^ 3) / 2) * (1 + |v|) / r + ((A ^ 4 + A ^ 3) / 2) * (1 + |v|) / r +
          (A ^ 3 / 6) * (1 + |v|) / r = (A ^ 4 + A ^ 3 + A ^ 3 / 6) * (1 + |v|) / r := by ring
      linarith
    have hsq_diff : (δ_m - δ_p) ^ 2 / 8 ≤ ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 2) * (1 + v ^ 2) / r ^ 2 := by
      have h1 : (δ_m - δ_p) ^ 2 ≤ ((A ^ 4 + A ^ 3 + A ^ 3 / 6) * (1 + |v|) / r) ^ 2 := by
        rw [← sq_abs (δ_m - δ_p)]
        exact pow_le_pow_left₀ (abs_nonneg _) hδ_diff 2
      have h2 : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
      calc (δ_m - δ_p) ^ 2 / 8
          ≤ ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 * (1 + |v|) ^ 2 / r ^ 2) / 8 := by
            refine div_le_div_of_nonneg_right (h1.trans_eq (by ring)) (by norm_num)
        _ ≤ ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 * (2 * (1 + v ^ 2)) / r ^ 2) / 8 := by
            gcongr
        _ = ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 4) * (1 + v ^ 2) / r ^ 2 := by ring
        _ ≤ ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 2) * (1 + v ^ 2) / r ^ 2 := by
            exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (A ^ 4 + A ^ 3 + A ^ 3 / 6), sq_nonneg v]) (sq_nonneg r)
    have hconv_err : |((1 - p) * δ_m + p * δ_p) - r⁻¹ * ((a ^ 3 / 12) * Real.tanh (a * v) - a ^ 2 * v / 4)| ≤
        (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by
      have hrew : ((1 - p) * δ_m + p * δ_p) - r⁻¹ * ((a ^ 3 / 12) * Real.tanh (a * v) - a ^ 2 * v / 4) =
          (1 - p) * (δ_m - r⁻¹ * (-a ^ 3 / 12 - a ^ 2 * v / 4)) + p * (δ_p - r⁻¹ * (a ^ 3 / 12 - a ^ 2 * v / 4)) := by
        rw [← hp_tanh]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p), abs_of_nonneg hp0]
      nlinarith [hδm_bd, hδp_bd, hp0, hp1]
    -- Combine `hllr_t`, `hlogM`, `hpop`, `hconv_err`!
    rw [hlogM]; dsimp [F, J]
    have hrew_tot : (poissonStdLLR r t v - (Real.log (Real.cosh (a * v)) - a ^ 2 / 2 +
          Real.log ((1 - p) * Real.exp δ_m + p * Real.exp δ_p))) -
        ((t * v - t ^ 2 / 2 - Real.log (Real.cosh (a * v)) + a ^ 2 / 2) +
          r⁻¹ * (t ^ 3 / 12 - t ^ 2 * v / 4 - (a ^ 3 / 12 * Real.tanh (a * v) - a ^ 2 * v / 4))) =
        (poissonStdLLR r t v - ((t * v - t ^ 2 / 2) + r⁻¹ * (t ^ 3 / 12 - t ^ 2 * v / 4))) -
        (((1 - p) * δ_m + p * δ_p) - r⁻¹ * ((a ^ 3 / 12) * Real.tanh (a * v) - a ^ 2 * v / 4)) -
        (Real.log ((1 - p) * Real.exp δ_m + p * Real.exp δ_p) - ((1 - p) * δ_m + p * δ_p)) := by ring
    rw [hrew_tot]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have hpop_abs : |Real.log ((1 - p) * Real.exp δ_m + p * Real.exp δ_p) - ((1 - p) * δ_m + p * δ_p)| ≤
        ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 2) * (1 + v ^ 2) / r ^ 2 := by
      rw [abs_of_nonneg hpop.1]; exact hpop.2.trans hsq_diff
    have h1v : 1 + |v| ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
    have hlin_bd : 2 * ((A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2) ≤ 4 * (A ^ 4 + A ^ 3) * (1 + v ^ 2) / r ^ 2 := by
      have hrew : 2 * ((A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2) = (A ^ 4 + A ^ 3) * (2 * (1 + |v|)) / r ^ 2 := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by nlinarith [h1v, show 0 ≤ A ^ 4 + A ^ 3 by positivity]) (sq_nonneg r)
    have hsum : 4 * (A ^ 4 + A ^ 3) * (1 + v ^ 2) / r ^ 2 +
        ((A ^ 4 + A ^ 3 + A ^ 3 / 6) ^ 2 / 2) * (1 + v ^ 2) / r ^ 2 = C_rem * (1 + v ^ 2) / r ^ 2 := by
      dsimp [C_rem]; ring
    linarith
  -- Step 3: Poisson expectation of `F(v_y)` via `poisson_gaussian_third_order_expansion`!
  have ⟨hLC_cd, hLC_bd⟩ := log_cosh_contDiff_bounds a
  have hF_cd : ContDiff ℝ 6 F := by
    dsimp [F]
    exact (((contDiff_const.mul contDiff_id).sub contDiff_const).sub hLC_cd).add contDiff_const
  have hF_bd : ∀ j, 1 ≤ j → j ≤ 6 → ∀ x : ℝ, |iteratedDeriv j F x| ≤ M_F := by
    intro j hj1 hj6 x
    have hFd1 : deriv F = fun v => t - deriv (fun y => Real.log (Real.cosh (a * y))) v := by
      ext v; dsimp [F]
      have h1 : HasDerivAt (fun y => t * y - t ^ 2 / 2) t v := by
        simpa using ((hasDerivAt_id v).const_mul t).sub_const (t ^ 2 / 2)
      exact ((h1.sub (hLC_cd.differentiable (by norm_num) v).hasDerivAt).add_const _).deriv
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [iteratedDeriv_one, hFd1]
      have h1 := hLC_bd 1 le_rfl (by norm_num) x
      rw [iteratedDeriv_one] at h1
      have ha_le : (|a| + 1) ^ 6 ≤ (A + 1) ^ 6 := by
        rw [abs_of_nonneg ha0]; exact pow_le_pow_left₀ (by linarith) (by linarith) 6
      exact (abs_sub _ _).trans (by dsimp [M_F]; linarith)
    · have hj_eq : iteratedDeriv j F x = -iteratedDeriv j (fun y => Real.log (Real.cosh (a * y))) x := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        -- `iteratedDeriv (k + 2) F = iteratedDeriv (k + 1) (deriv F) = iteratedDeriv k (deriv (deriv F))`!
        have hF2 : deriv (deriv F) = fun v => -deriv (deriv (fun y => Real.log (Real.cosh (a * y)))) v := by
          rw [hFd1]; ext v
          have hLC1 : ContDiff ℝ 5 (deriv (fun y => Real.log (Real.cosh (a * y)))) :=
            (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) _ from hLC_cd)).2.2
          exact ((hLC1.differentiable (by norm_num) v).hasDerivAt.const_sub t).deriv
        have hiter_neg : ∀ (m : ℕ) (f : ℝ → ℝ), iteratedDeriv m (fun v => -f v) = fun v => -iteratedDeriv m f v := by
          intro m f; induction m with
          | zero => simp [iteratedDeriv_zero]
          | succ m ih =>
            ext v; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
            have hneg : (fun x => -iteratedDeriv m f x) = fun x => (-1 : ℝ) * iteratedDeriv m f x := by ext x; ring
            rw [hneg, deriv_const_mul_field]; ring
        rw [show k + 1 + 1 = (k + 1) + 1 by ring, iteratedDeriv_succ', iteratedDeriv_succ', hF2, hiter_neg]
        rw [show iteratedDeriv (k + 1 + 1) (fun y => Real.log (Real.cosh (a * y))) x =
          iteratedDeriv k (deriv (deriv (fun y => Real.log (Real.cosh (a * y))))) x by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']]
      rw [hj_eq, abs_neg]
      have h1 := hLC_bd j hj1 hj6 x
      have ha_le : (|a| + 1) ^ 6 ≤ (A + 1) ^ 6 := by
        rw [abs_of_nonneg ha0]; exact pow_le_pow_left₀ (by linarith) (by linarith) 6
      dsimp [M_F]; linarith
  have hF_exp := poisson_gaussian_third_order_expansion (M := M_F) (A := A) (t := t) (r := r)
    (by positivity) hA hF_cd hF_bd ht hr
  -- Step 4: Poisson expectation of `r⁻¹ * J(v_y)` via `stein_poisson_interp_core` + 1st-order Taylor!
  have hLC1_cd : ContDiff ℝ 5 (deriv (fun v : ℝ => Real.log (Real.cosh (a * v)))) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) _ from hLC_cd)).2.2
  have hLC2_cd : ContDiff ℝ 4 (iteratedDeriv 2 (fun v : ℝ => Real.log (Real.cosh (a * v)))) := by
    have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) _ from hLC1_cd)).2.2
    have heq : iteratedDeriv 2 (fun v : ℝ => Real.log (Real.cosh (a * v))) =
        deriv (deriv (fun v : ℝ => Real.log (Real.cosh (a * v)))) := by ext v; simp [iteratedDeriv_succ]
    rwa [heq]
  have hLC3_cd : ContDiff ℝ 3 (iteratedDeriv 3 (fun v : ℝ => Real.log (Real.cosh (a * v)))) := by
    have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((3 : ℕ) + 1) _ from hLC2_cd)).2.2
    have heq : iteratedDeriv 3 (fun v : ℝ => Real.log (Real.cosh (a * v))) =
        deriv (iteratedDeriv 2 (fun v : ℝ => Real.log (Real.cosh (a * v)))) := by rw [iteratedDeriv_succ]
    rwa [heq]
  have hJ_cd : ContDiff ℝ 3 J := by
    dsimp [J]
    have htanh_cd : ContDiff ℝ 3 (fun v : ℝ => Real.tanh (a * v)) := by
      have heq : deriv (fun v : ℝ => Real.log (Real.cosh (a * v))) = fun v => a * Real.tanh (a * v) := by
        ext v
        have h : HasDerivAt (fun x => Real.log (Real.cosh (a * x))) (a * Real.tanh (a * v)) v := by
          have h1 := ((Real.hasDerivAt_cosh (a * v)).log (Real.cosh_pos _).ne').comp v ((hasDerivAt_id v).const_mul a)
          exact h1.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; ring)
        exact h.deriv
      -- For `a = 0`, `tanh(0) = 0` is constant; for `a ≠ 0`, divide by `a`!
      by_cases ha_eq : a = 0
      · subst ha_eq; simp [contDiff_const]
      · have h2 : (fun v : ℝ => Real.tanh (a * v)) = fun v => a⁻¹ * deriv (fun y => Real.log (Real.cosh (a * y))) v := by
          ext v; rw [heq]; field_simp [ha_eq]
        rw [h2]; exact (contDiff_const.mul hLC1_cd).of_le (by norm_num)
    exact ((contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const 4)).sub
      ((contDiff_const.mul htanh_cd).sub ((contDiff_const.mul contDiff_id).div_const 4)))
  have hJ_bd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ x : ℝ, |iteratedDeriv j J x| ≤ C_J := by
    intro j hj1 hj3 x
    -- `J(v) = (t^3/12) + ((a^2 - t^2)/4) * v - (a^3/12) * tanh(a v)`, and `a * tanh(a v) = deriv (log cosh (a v))`:
    have hJ_eq : J = fun v => t ^ 3 / 12 + ((a ^ 2 - t ^ 2) / 4) * v -
        (a ^ 2 / 12) * deriv (fun y => Real.log (Real.cosh (a * y))) v := by
      ext v; dsimp [J]
      have hd : deriv (fun y => Real.log (Real.cosh (a * y))) v = a * Real.tanh (a * v) := by
        have h : HasDerivAt (fun x => Real.log (Real.cosh (a * x))) (a * Real.tanh (a * v)) v := by
          have h1 := ((Real.hasDerivAt_cosh (a * v)).log (Real.cosh_pos _).ne').comp v ((hasDerivAt_id v).const_mul a)
          exact h1.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; ring)
        exact h.deriv
      rw [hd]; ring
    have ha_le : (|a| + 1) ^ 6 ≤ (A + 1) ^ 6 := by
      rw [abs_of_nonneg ha0]; exact pow_le_pow_left₀ (by linarith) (by linarith) 6
    have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    have ha2 : a ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha0 haA 2
    have hA1 : (1 : ℝ) ≤ (A + 1) ^ 4 := one_le_pow₀ (by linarith)
    have hA2 : A ^ 2 ≤ (A + 1) ^ 4 := by
      calc A ^ 2 ≤ (A + 1) ^ 2 := pow_le_pow_left₀ hA (by linarith) 2
        _ ≤ (A + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hJd1 : deriv J = fun v => (a ^ 2 - t ^ 2) / 4 - (a ^ 2 / 12) * iteratedDeriv 2 (fun y => Real.log (Real.cosh (a * y))) v := by
      rw [hJ_eq]; ext v
      have h1 : HasDerivAt (fun y => t ^ 3 / 12 + ((a ^ 2 - t ^ 2) / 4) * y) ((a ^ 2 - t ^ 2) / 4) v := by
        simpa using ((hasDerivAt_id v).const_mul ((a ^ 2 - t ^ 2) / 4)).const_add (t ^ 3 / 12)
      have h2 := (hLC1_cd.differentiable (by norm_num) v).hasDerivAt.const_mul (a ^ 2 / 12)
      have h2eq : deriv (deriv (fun y => Real.log (Real.cosh (a * y)))) v =
          iteratedDeriv 2 (fun y => Real.log (Real.cosh (a * y))) v := by simp [iteratedDeriv_succ]
      rw [h2eq] at h2
      exact (h1.sub h2).deriv
    have h_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h_cases with rfl | rfl | rfl
    · rw [iteratedDeriv_one, hJd1]
      have h1 := hLC_bd 2 (by norm_num) (by norm_num) x
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 12)]
      have hdiff_at : |(a ^ 2 - t ^ 2) / 4| ≤ A ^ 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have habs := abs_sub (a ^ 2) (t ^ 2)
        rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg t)] at habs
        linarith [habs, ha2, ht2, sq_nonneg A]
      have h2 : (a ^ 2 / 12) * |iteratedDeriv 2 (fun y => Real.log (Real.cosh (a * y))) x| ≤
          A ^ 2 * (256 * (A + 1) ^ 6) := by
        calc _ ≤ (A ^ 2 / 12) * (256 * (A + 1) ^ 6) :=
              mul_le_mul (by linarith) (h1.trans (by linarith)) (abs_nonneg _) (by positivity)
          _ ≤ A ^ 2 * (256 * (A + 1) ^ 6) := by nlinarith [sq_nonneg A, pow_nonneg (show 0 ≤ A + 1 by linarith) 6]
      dsimp [C_J]
      have h3 : A ^ 2 * (256 * (A + 1) ^ 6) ≤ (A + 1) ^ 4 * (256 * (A + 1) ^ 6) :=
        mul_le_mul_of_nonneg_right hA2 (by positivity)
      have h4 : A ^ 2 ≤ (A + 1) ^ 4 * (A ^ 2 + 1) := by nlinarith [hA1, sq_nonneg A]
      nlinarith
    · have hJd2 : iteratedDeriv 2 J x = -(a ^ 2 / 12) * iteratedDeriv 3 (fun y => Real.log (Real.cosh (a * y))) x := by
        have h2eq : iteratedDeriv 2 J x = deriv (deriv J) x := by simp [iteratedDeriv_succ]
        rw [h2eq, hJd1]
        have h2 := ((hLC2_cd.differentiable (by norm_num) x).hasDerivAt.const_mul (a ^ 2 / 12)).const_sub ((a ^ 2 - t ^ 2) / 4)
        rw [← iteratedDeriv_succ] at h2
        simpa [neg_mul] using h2.deriv
      rw [hJd2, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 12)]
      have h1 := hLC_bd 3 (by norm_num) (by norm_num) x
      dsimp [C_J]
      have h2 : (a ^ 2 / 12) * |iteratedDeriv 3 (fun y => Real.log (Real.cosh (a * y))) x| ≤ A ^ 2 * (256 * (A + 1) ^ 6) := by
        calc _ ≤ (A ^ 2 / 12) * (256 * (A + 1) ^ 6) := mul_le_mul (by linarith) (h1.trans (by linarith)) (abs_nonneg _) (by positivity)
          _ ≤ A ^ 2 * (256 * (A + 1) ^ 6) := by nlinarith [sq_nonneg A, pow_nonneg (show 0 ≤ A + 1 by linarith) 6]
      have h3 : A ^ 2 * (256 * (A + 1) ^ 6) ≤ (A + 1) ^ 4 * (256 * (A + 1) ^ 6) :=
        mul_le_mul_of_nonneg_right hA2 (by positivity)
      have h4 : (0 : ℝ) ≤ (A + 1) ^ 4 * (A ^ 2 + 1) := by positivity
      nlinarith
    · have hJd3 : iteratedDeriv 3 J x = -(a ^ 2 / 12) * iteratedDeriv 4 (fun y => Real.log (Real.cosh (a * y))) x := by
        rw [iteratedDeriv_succ]
        have hJd2_fun : iteratedDeriv 2 J = fun v => -(a ^ 2 / 12) * iteratedDeriv 3 (fun y => Real.log (Real.cosh (a * y))) v := by
          ext v
          have h2eq : iteratedDeriv 2 J v = deriv (deriv J) v := by simp [iteratedDeriv_succ]
          rw [h2eq, hJd1]
          have h2 := ((hLC2_cd.differentiable (by norm_num) v).hasDerivAt.const_mul (a ^ 2 / 12)).const_sub ((a ^ 2 - t ^ 2) / 4)
          rw [← iteratedDeriv_succ] at h2
          simpa [neg_mul] using h2.deriv
        rw [hJd2_fun]
        have h3 := (hLC3_cd.differentiable (by norm_num) x).hasDerivAt.const_mul (-(a ^ 2 / 12))
        rw [← iteratedDeriv_succ] at h3
        exact h3.deriv
      rw [hJd3, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 12)]
      have h1 := hLC_bd 4 (by norm_num) (by norm_num) x
      dsimp [C_J]
      have h2 : (a ^ 2 / 12) * |iteratedDeriv 4 (fun y => Real.log (Real.cosh (a * y))) x| ≤ A ^ 2 * (256 * (A + 1) ^ 6) := by
        calc _ ≤ (A ^ 2 / 12) * (256 * (A + 1) ^ 6) := mul_le_mul (by linarith) (h1.trans (by linarith)) (abs_nonneg _) (by positivity)
          _ ≤ A ^ 2 * (256 * (A + 1) ^ 6) := by nlinarith [sq_nonneg A, pow_nonneg (show 0 ≤ A + 1 by linarith) 6]
      have h3 : A ^ 2 * (256 * (A + 1) ^ 6) ≤ (A + 1) ^ 4 * (256 * (A + 1) ^ 6) :=
        mul_le_mul_of_nonneg_right hA2 (by positivity)
      have h4 : (0 : ℝ) ≤ (A + 1) ^ 4 * (A ^ 2 + 1) := by positivity
      nlinarith
  set m : ℝ := t + t ^ 2 / (4 * r)
  have harg_eq : ∀ y : ℕ, m + ((y : ℝ) - u) / r = ((y : ℝ) - r ^ 2) / r := fun y => by
    dsimp [m, u]; field_simp [hr_pos.ne']; ring
  have hsq_u : Real.sqrt u / r = 1 + t / (2 * r) := by
    dsimp [u]; rw [Real.sqrt_sq hrt_pos.le]; field_simp [hr_pos.ne']
  have hJ_interp := (stein_poisson_interp_core (F := J) (M := C_J) (by positivity) hJ_cd hJ_bd hu_pos hr_pos m).2.2 1 ⟨zero_le_one, le_rfl⟩
  have hψJ0 : poissonGaussInterp J u r m 0 = gaussSmooth J (1 + t / (2 * r)) m := by
    unfold poissonGaussInterp
    rw [zero_mul, sub_zero, one_mul, hsq_u, tsum_eq_single 0 (fun y hy => by
      unfold poissonPmf; rw [zero_pow hy, mul_zero, zero_div, zero_mul])]
    unfold poissonPmf; simp
  have hψJ1 : poissonGaussInterp J u r m 1 = ∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r) := by
    unfold poissonGaussInterp
    simp only [one_mul, sub_self, zero_mul, Real.sqrt_zero, zero_div]
    congr 1; ext y; rw [harg_eq y]; congr 1
    unfold gaussSmooth; simp only [zero_mul, add_zero, integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  rw [hψJ1, hψJ0, one_mul] at hJ_interp
  -- Also `|gaussSmooth J (1 + t/(2r)) m - ∫ z, gaussPdf z * J (t + z)| ≤ ((A^2/4 + A/2) * C_J) / r` (Lipschitz!):
  have hJ_lip : ∀ x y : ℝ, |J x - J y| ≤ C_J * |x - y| := fun x y => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := J) (f' := deriv J) (s := univ) (C := C_J)
      (fun s _ => (hJ_cd.differentiable (by norm_num) s).hasDerivAt.hasDerivWithinAt)
      (fun s _ => by rw [Real.norm_eq_abs]; simpa [iteratedDeriv_one] using hJ_bd 1 le_rfl (by norm_num) s)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hmvt
  have hJ_gs_diff : |gaussSmooth J (1 + t / (2 * r)) m - ∫ z : ℝ, gaussPdf z * J (t + z)| ≤
      ((A ^ 2 / 4 + A / 2) * C_J) / r := by
    unfold gaussSmooth
    have hJ_lin : ∀ x, |J x| ≤ |J 0| + C_J * |x| :=
      abs_le_of_deriv_le (by positivity) (hJ_cd.differentiable (by norm_num))
        (fun x => by simpa [iteratedDeriv_one] using hJ_bd 1 le_rfl (by norm_num) x)
    have hint1 : Integrable (fun z : ℝ => gaussPdf z * J (m + (1 + t / (2 * r)) * z)) volume :=
      integrable_gaussPdf_mul_linear (abs_nonneg _) (by positivity) hJ_cd.continuous hJ_lin (1 + t / (2 * r)) m
    have hint2 : Integrable (fun z : ℝ => gaussPdf z * J (t + z)) volume :=
      (integrable_gaussPdf_mul_linear (abs_nonneg _) (by positivity) hJ_cd.continuous hJ_lin 1 t).congr
        (Eventually.of_forall fun z => by ring_nf)
    have hint_d : Integrable (fun z : ℝ => gaussPdf z * (C_J * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2)))) volume := by
      have hq := integrable_gaussPdf_mul_quad (f := fun z => C_J * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))) 0
        (C_J * (t ^ 2 / (4 * r) + |t| / (2 * r)) + 1) (by positivity)
        (by fun_prop : Continuous fun z : ℝ => C_J * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))).measurable
        (fun z => by
          rw [abs_of_nonneg (by positivity)]
          have hCt1 : 0 ≤ C_J * (t ^ 2 / (4 * r)) := by positivity
          have hCt2 : 0 ≤ C_J * (|t| / (2 * r)) := by positivity
          have h1 : C_J * (|t| / (2 * r)) * ((1 + z ^ 2) / 2) ≤ C_J * (|t| / (2 * r)) * (1 + z ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg z]) hCt2
          nlinarith [sq_nonneg z, hCt1, h1])
      exact hq.congr (Eventually.of_forall fun z => by simp)
    rw [← integral_sub hint1 hint2]
    calc |∫ z : ℝ, (gaussPdf z * J (m + (1 + t / (2 * r)) * z) - gaussPdf z * J (t + z))|
        ≤ ∫ z : ℝ, |gaussPdf z * J (m + (1 + t / (2 * r)) * z) - gaussPdf z * J (t + z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, gaussPdf z * (C_J * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2))) := by
          refine integral_mono (hint1.sub hint2).abs hint_d fun z => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (gaussPdf_pos z)]
          refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos z).le
          have h1 := hJ_lip (m + (1 + t / (2 * r)) * z) (t + z)
          have hdiff_arg : (m + (1 + t / (2 * r)) * z) - (t + z) = t ^ 2 / (4 * r) + t / (2 * r) * z := by dsimp [m]; ring
          rw [hdiff_arg] at h1
          have habs : |t ^ 2 / (4 * r) + t / (2 * r) * z| ≤ t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2) := by
            calc |t ^ 2 / (4 * r) + t / (2 * r) * z|
                ≤ |t ^ 2 / (4 * r)| + |t / (2 * r) * z| := abs_add_le _ _
              _ = t ^ 2 / (4 * r) + |t| / (2 * r) * |z| := by
                  rw [abs_of_nonneg (by positivity), abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
              _ ≤ t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2) := by
                  nlinarith [sq_nonneg (|z| - 1), sq_abs z, show 0 ≤ |t| / (2 * r) by positivity]
          exact h1.trans (mul_le_mul_of_nonneg_left habs (by positivity))
      _ = C_J * (t ^ 2 / (4 * r) + |t| / (2 * r)) := by
          have hsplit : (fun z : ℝ => gaussPdf z * (C_J * (t ^ 2 / (4 * r) + |t| / (2 * r) * ((1 + z ^ 2) / 2)))) =
              fun z => (C_J * (t ^ 2 / (4 * r) + |t| / (4 * r))) * gaussPdf z + (C_J * (|t| / (4 * r))) * (z ^ 2 * gaussPdf z) := by
            ext z; ring
          have hg0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
          have hg2 : Integrable (fun z : ℝ => z ^ 2 * gaussPdf z) volume := by
            have hq := integrable_gaussPdf_mul_quad (f := fun z => z ^ 2) 0 1 zero_le_one (continuous_pow 2).measurable
              (fun z => by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith)
            exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
          rw [hsplit, integral_add (hg0.const_mul _) (hg2.const_mul _), integral_const_mul, integral_const_mul,
            integral_gaussPdf_eq_one, integral_sq_mul_gaussPdf_eq_one]; ring
      _ ≤ ((A ^ 2 / 4 + A / 2) * C_J) / r := by
          have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
          have hrew : C_J * (t ^ 2 / (4 * r) + |t| / (2 * r)) = ((t ^ 2 / 4 + |t| / 2) * C_J) / r := by ring
          rw [hrew]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hr_pos.le
  -- Step 5: Second moment of `v_y = (y - r^2) / r` under `Pois(u)`:
  -- `∑' y, poissonPmf u y * (1 + v_y^2) = 1 + (u + (u - r^2)^2) / r^2 ≤ 1 + 2 * (A + 1)^2 + 4`!
  have hu_le : u ≤ 2 * r ^ 2 := by
    dsimp [u]
    have h1 : r + t / 2 ≤ (5 / 4 : ℝ) * r := by linarith [(abs_le.mp ht).2]
    calc (r + t / 2) ^ 2 ≤ ((5 / 4 : ℝ) * r) ^ 2 := pow_le_pow_left₀ hrt_pos.le h1 2
      _ ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
  have hsum_y1 := poissonPmf_hasSum_mean hu_pos.le
  have hsum_y2 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * ((y : ℝ) - 1))) (u ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    have h01 : ∑ i ∈ Finset.range 2, poissonPmf u i * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, sub_zero]
    have h := (poissonPmf_hasSum_one hu_pos.le).mul_right (u ^ 2)
    rw [one_mul] at h
    refine h.congr_fun fun y => ?_
    unfold poissonPmf
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    push_cast
    have hne1 : ((y : ℝ) + 2) ≠ 0 := by positivity
    have hne2 : ((y : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
    field_simp [hne1, hne2, hne3]; ring
  have hsum_v2 : HasSum (fun y : ℕ => poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2))
      (1 + (u + (u - r ^ 2) ^ 2) / r ^ 2) := by
    have h1 := poissonPmf_hasSum_one hu_pos.le
    have h2 := hsum_y1
    have h3 := hsum_y2
    have hcomb := ((h1.mul_right (1 + r ^ 2)).add (h2.mul_right ((1 - 2 * r ^ 2) / r ^ 2))).add (h3.mul_right (1 / r ^ 2))
    have hval : 1 * (1 + r ^ 2) + u * ((1 - 2 * r ^ 2) / r ^ 2) + u ^ 2 * (1 / r ^ 2) =
        1 + (u + (u - r ^ 2) ^ 2) / r ^ 2 := by field_simp [hr_pos.ne']; ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun y => ?_; field_simp [hr_pos.ne']; ring
  have hmom_le : 1 + (u + (u - r ^ 2) ^ 2) / r ^ 2 ≤ 1 + 4 * (A + 1) ^ 2 + 4 := by
    have hu_diff : |u - r ^ 2| ≤ (2 * A + 1) * r := by
      dsimp [u]
      have hrew : (r + t / 2) ^ 2 - r ^ 2 = r * t + t ^ 2 / 4 := by ring
      rw [hrew]
      have ht2 : t ^ 2 ≤ A ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      calc |r * t + t ^ 2 / 4| ≤ |r * t| + |t ^ 2 / 4| := abs_add_le _ _
        _ = r * |t| + t ^ 2 / 4 := by rw [abs_mul, abs_of_pos hr_pos, abs_of_nonneg (show 0 ≤ t ^ 2 / 4 by positivity)]
        _ ≤ r * A + A ^ 2 / 4 := by nlinarith [hr_pos, ht, ht2]
        _ ≤ (2 * A + 1) * r := by nlinarith [hr, sq_nonneg A, hA]
    have hu_diff2 : (u - r ^ 2) ^ 2 ≤ (2 * A + 1) ^ 2 * r ^ 2 := by
      rw [← sq_abs (u - r ^ 2)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hu_diff 2).trans_eq (by ring)
    have hdiv : (u + (u - r ^ 2) ^ 2) / r ^ 2 ≤ 2 + (2 * A + 1) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; linarith
    have h2A : (2 * A + 1) ^ 2 ≤ 4 * (A + 1) ^ 2 := by nlinarith [hA]
    linarith
  -- Step 6: Evaluate `symBinaryPoissonDiv r a t = ∑' y, poissonPmf u y * (poissonStdLLR r t v_y - log (symBinaryPoissonM r a v_y))`!
  have hF_lin : ∀ v, |F v| ≤ |F 0| + M_F * |v| :=
    abs_le_of_deriv_le (by positivity) (hF_cd.differentiable (by norm_num))
      (fun v => by simpa [iteratedDeriv_one] using hF_bd 1 le_rfl (by norm_num) v)
  have hJ_lin : ∀ v, |J v| ≤ |J 0| + C_J * |v| :=
    abs_le_of_deriv_le (by positivity) (hJ_cd.differentiable (by norm_num))
      (fun v => by simpa [iteratedDeriv_one] using hJ_bd 1 le_rfl (by norm_num) v)
  have hsum_F : Summable (fun y : ℕ => poissonPmf u y * F (((y : ℝ) - r ^ 2) / r)) := by
    refine Summable.of_norm_bounded (hsum_v2.summable.mul_left (|F 0| + M_F)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
    have h1 := hF_lin (((y : ℝ) - r ^ 2) / r)
    have h2 : |((y : ℝ) - r ^ 2) / r| ≤ 1 + (((y : ℝ) - r ^ 2) / r) ^ 2 := by
      nlinarith [sq_nonneg (|((y : ℝ) - r ^ 2) / r| - 1), sq_abs (((y : ℝ) - r ^ 2) / r)]
    have h3 : |F 0| + M_F * |((y : ℝ) - r ^ 2) / r| ≤ (|F 0| + M_F) * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2) := by
      nlinarith [abs_nonneg (F 0), show 0 ≤ M_F by positivity, sq_nonneg (((y : ℝ) - r ^ 2) / r)]
    calc poissonPmf u y * |F (((y : ℝ) - r ^ 2) / r)|
        ≤ poissonPmf u y * ((|F 0| + M_F) * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (poissonPmf_nonneg hu_pos.le y)
      _ = (|F 0| + M_F) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) := by ring
  have hsum_J : Summable (fun y : ℕ => poissonPmf u y * J (((y : ℝ) - r ^ 2) / r)) := by
    refine Summable.of_norm_bounded (hsum_v2.summable.mul_left (|J 0| + C_J)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
    have h1 := hJ_lin (((y : ℝ) - r ^ 2) / r)
    have h2 : |((y : ℝ) - r ^ 2) / r| ≤ 1 + (((y : ℝ) - r ^ 2) / r) ^ 2 := by
      nlinarith [sq_nonneg (|((y : ℝ) - r ^ 2) / r| - 1), sq_abs (((y : ℝ) - r ^ 2) / r)]
    have h3 : |J 0| + C_J * |((y : ℝ) - r ^ 2) / r| ≤ (|J 0| + C_J) * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2) := by
      nlinarith [abs_nonneg (J 0), show 0 ≤ C_J by positivity, sq_nonneg (((y : ℝ) - r ^ 2) / r)]
    calc poissonPmf u y * |J (((y : ℝ) - r ^ 2) / r)|
        ≤ poissonPmf u y * ((|J 0| + C_J) * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (poissonPmf_nonneg hu_pos.le y)
      _ = (|J 0| + C_J) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) := by ring
  have hsum_rem : Summable (fun y : ℕ => poissonPmf u y *
      ((poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) -
        (F (((y : ℝ) - r ^ 2) / r) + r⁻¹ * J (((y : ℝ) - r ^ 2) / r)))) := by
    refine Summable.of_norm_bounded (hsum_v2.summable.mul_left (C_rem / r ^ 2)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
    calc poissonPmf u y * |_| ≤ poissonPmf u y * (C_rem * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2) / r ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt_rem _) (poissonPmf_nonneg hu_pos.le y)
      _ = (C_rem / r ^ 2) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) := by ring
  have hsum_kl : Summable (fun y : ℕ => poissonPmf u y *
      (poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r)))) := by
    refine (hsum_rem.add (hsum_F.add (hsum_J.mul_left r⁻¹))).congr fun y => by ring
  have hdiv_eq : symBinaryPoissonDiv r a t =
      ∑' y : ℕ, poissonPmf u y *
        (poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) := by
    unfold symBinaryPoissonDiv poissonKL
    have hlog_eq : ∀ y : ℕ, Real.log (poissonPmf u y / symBinaryPoissonQ r a y) =
        poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r)) := fun y => by
      rw [hQ_eq y, hrat_pmf t hrt_pos y,
        mul_div_mul_left _ _ (poissonPmf_pos (sq_pos_of_pos hr_pos) y).ne',
        Real.log_div (Real.exp_pos _).ne' (hM_pos _).ne', Real.log_exp]
    have hrel : HasSum (fun y : ℕ => relativeTerm (poissonPmf u y) (symBinaryPoissonQ r a y))
        ((∑' y : ℕ, poissonPmf u y * (poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) -
          Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r)))) - 1 + 1) := by
      refine ((hsum_kl.hasSum.sub (poissonPmf_hasSum_one hu_pos.le)).add hQ_hasSum).congr_fun fun y => ?_
      unfold relativeTerm
      rw [← hlog_eq y, Real.log_div (poissonPmf_pos hu_pos y).ne' (hQ_pos y).ne']
    rw [sub_add_cancel] at hrel; exact hrel.tsum_eq
  -- Step 7: Combine all three pieces (`hF_exp`, `hJ_interp + hJ_gs_diff`, `hpt_rem + hmom_le`)!
  -- First note `symBinaryGaussDiv a t + r⁻¹ * symBinaryCorrection a t = ∫ z, gaussPdf z * (F(t+z) + r⁻¹ (t^2/4 F' + t/2 F'' + 1/6 F''')(t+z)) + r⁻¹ * ∫ z, gaussPdf z * J(t+z)`:
  have hgauss_F_eq : ∫ z : ℝ, gaussPdf z * F (t + z) = symBinaryGaussDiv a t := by
    unfold symBinaryGaussDiv; dsimp [F]
    have hint_lc : Integrable (fun z : ℝ => gaussPdf z * Real.log (Real.cosh (a * (t + z)))) volume := by
      have hlc_lin : ∀ v, |Real.log (Real.cosh (a * v))| ≤ |Real.log (Real.cosh (a * 0))| + (256 * (|a| + 1) ^ 6) * |v| :=
        abs_le_of_deriv_le (by positivity) (hLC_cd.differentiable (by norm_num))
          (fun v => by simpa [iteratedDeriv_one] using hLC_bd 1 le_rfl (by norm_num) v)
      exact (integrable_gaussPdf_mul_linear (abs_nonneg _) (by positivity) hLC_cd.continuous hlc_lin 1 t).congr
        (Eventually.of_forall fun z => by ring_nf)
    have hg0 : Integrable gaussPdf volume := by simpa using integrable_gaussPdf_shift 0
    have hg1 : Integrable (fun z : ℝ => z * gaussPdf z) volume := by
      have hq := integrable_gaussPdf_mul_quad (f := fun z => z) 0 1 zero_le_one continuous_id.measurable
        (fun z => by nlinarith [sq_nonneg (|z| - 1), sq_abs z])
      exact hq.congr (Eventually.of_forall fun z => by simp [mul_comm])
    have hsplit : (fun z : ℝ => gaussPdf z * (t * (t + z) - t ^ 2 / 2 - Real.log (Real.cosh (a * (t + z))) + a ^ 2 / 2)) =
        fun z => (t ^ 2 / 2 + a ^ 2 / 2) * gaussPdf z + t * (z * gaussPdf z) - gaussPdf z * Real.log (Real.cosh (a * (t + z))) := by
      ext z; ring
    have hg1_zero : ∫ z : ℝ, z * gaussPdf z = 0 := by
      have := gaussian_stein_identity (H := fun _ => (1 : ℝ)) (H' := fun _ => (0 : ℝ)) (C := 1) zero_le_one
        (fun z => hasDerivAt_const z 1) continuous_const continuous_const
        (fun z => by norm_num; nlinarith [sq_nonneg z]) (fun z => by norm_num; nlinarith [sq_nonneg z])
      simpa using this
    have hsum01 : Integrable (fun z : ℝ => (t ^ 2 / 2 + a ^ 2 / 2) * gaussPdf z + t * (z * gaussPdf z)) volume :=
      (hg0.const_mul (t ^ 2 / 2 + a ^ 2 / 2)).add (hg1.const_mul t)
    rw [hsplit, integral_sub hsum01 hint_lc,
      integral_add (hg0.const_mul (t ^ 2 / 2 + a ^ 2 / 2)) (hg1.const_mul t),
      integral_const_mul, integral_const_mul, integral_gaussPdf_eq_one, hg1_zero]; ring
  have htarget_eq : symBinaryGaussDiv a t + r⁻¹ * symBinaryCorrection a t =
      (∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) +
        (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z)))) +
      r⁻¹ * ∫ z : ℝ, gaussPdf z * J (t + z) := by
    rw [← hgauss_F_eq]; unfold symBinaryCorrection
    have hint_F : Integrable (fun z : ℝ => gaussPdf z * F (t + z)) volume :=
      (integrable_gaussPdf_mul_linear (abs_nonneg _) (by positivity) hF_cd.continuous hF_lin 1 t).congr
        (Eventually.of_forall fun z => by ring_nf)
    have hint_J : Integrable (fun z : ℝ => gaussPdf z * J (t + z)) volume :=
      (integrable_gaussPdf_mul_linear (abs_nonneg _) (by positivity) hJ_cd.continuous hJ_lin 1 t).congr
        (Eventually.of_forall fun z => by ring_nf)
    have hint_d : Integrable (fun z : ℝ => gaussPdf z * ((t ^ 2 / 4) * deriv F (t + z) +
        (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))) volume := by
      have hF1_cd : ContDiff ℝ 5 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) F from hF_cd)).2.2
      have hF2_cd : ContDiff ℝ 4 (iteratedDeriv 2 F) := by
        have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) _ from hF1_cd)).2.2
        have heq : iteratedDeriv 2 F = deriv (deriv F) := by ext x; simp [iteratedDeriv_succ]
        rwa [heq]
      have hF3_cd : ContDiff ℝ 3 (iteratedDeriv 3 F) := by
        have h := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((3 : ℕ) + 1) _ from hF2_cd)).2.2
        have heq : iteratedDeriv 3 F = deriv (iteratedDeriv 2 F) := by rw [iteratedDeriv_succ]
        rwa [heq]
      have h1 : Integrable (fun z : ℝ => gaussPdf z * deriv F (t + z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M_F).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF1_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (by simpa [iteratedDeriv_one] using hF_bd 1 le_rfl (by norm_num) (t + z)) (gaussPdf_pos z).le)
      have h2 : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 2 F (t + z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M_F).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF2_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hF_bd 2 (by norm_num) (by norm_num) (t + z)) (gaussPdf_pos z).le)
      have h3 : Integrable (fun z : ℝ => gaussPdf z * iteratedDeriv 3 F (t + z)) volume :=
        ((by simpa using integrable_gaussPdf_shift 0 : Integrable gaussPdf volume).mul_const M_F).mono'
          ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul
            (hF3_cd.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos z)]
            exact mul_le_mul_of_nonneg_left (hF_bd 3 (by norm_num) (by norm_num) (t + z)) (gaussPdf_pos z).le)
      have hrew : (fun z : ℝ => gaussPdf z * ((t ^ 2 / 4) * deriv F (t + z) +
            (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))) =
          fun z => (t ^ 2 / 4) * (gaussPdf z * deriv F (t + z)) + (t / 2) * (gaussPdf z * iteratedDeriv 2 F (t + z)) +
            (1 / 6 : ℝ) * (gaussPdf z * iteratedDeriv 3 F (t + z)) := by ext z; ring
      rw [hrew]; exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
    have hL : (fun z : ℝ => gaussPdf z * (J (t + z) + (t ^ 2 / 4) * deriv F (t + z) +
          (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))) =
        fun z => gaussPdf z * J (t + z) + gaussPdf z * ((t ^ 2 / 4) * deriv F (t + z) +
          (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z)) := by ext z; ring
    have hR : (fun z : ℝ => gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) +
          (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z)))) =
        fun z => gaussPdf z * F (t + z) + r⁻¹ * (gaussPdf z * ((t ^ 2 / 4) * deriv F (t + z) +
          (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z))) := by ext z; ring
    dsimp only; rw [hL, hR, integral_add hint_J hint_d, integral_add hint_F (hint_d.const_mul r⁻¹), integral_const_mul]; ring
  rw [hdiv_eq, htarget_eq]
  have hsplit_kl : (∑' y : ℕ, poissonPmf u y *
        (poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r)))) =
      (∑' y : ℕ, poissonPmf u y * F (((y : ℝ) - r ^ 2) / r)) +
      r⁻¹ * (∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r)) +
      (∑' y : ℕ, poissonPmf u y *
        ((poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) -
          (F (((y : ℝ) - r ^ 2) / r) + r⁻¹ * J (((y : ℝ) - r ^ 2) / r)))) := by
    rw [← tsum_mul_left, ← Summable.tsum_add hsum_F (hsum_J.mul_left r⁻¹),
      ← Summable.tsum_add (hsum_F.add (hsum_J.mul_left r⁻¹)) hsum_rem]
    congr 1; ext y; ring
  rw [hsplit_kl]
  have hrem_tsum_bd : |∑' y : ℕ, poissonPmf u y *
        ((poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) -
          (F (((y : ℝ) - r ^ 2) / r) + r⁻¹ * J (((y : ℝ) - r ^ 2) / r)))| ≤
      C_rem * (1 + 4 * (A + 1) ^ 2 + 4) / r ^ 2 := by
    have hdom : Summable (fun y : ℕ => (C_rem / r ^ 2) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2))) :=
      hsum_v2.summable.mul_left _
    have hle := Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum_rem.norm
    refine hle.trans ?_
    have htsum_dom : ∑' y : ℕ, (C_rem / r ^ 2) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) =
        (C_rem / r ^ 2) * (1 + (u + (u - r ^ 2) ^ 2) / r ^ 2) := by
      rw [tsum_mul_left, hsum_v2.tsum_eq]
    have hstep : ∑' y : ℕ, ‖poissonPmf u y *
        ((poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) -
          (F (((y : ℝ) - r ^ 2) / r) + r⁻¹ * J (((y : ℝ) - r ^ 2) / r)))‖ ≤
        (C_rem / r ^ 2) * (1 + (u + (u - r ^ 2) ^ 2) / r ^ 2) := by
      rw [← htsum_dom]
      exact hsum_rem.norm.tsum_le_tsum (fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu_pos.le y)]
        calc poissonPmf u y * |_| ≤ poissonPmf u y * (C_rem * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2) / r ^ 2) :=
              mul_le_mul_of_nonneg_left (hpt_rem _) (poissonPmf_nonneg hu_pos.le y)
          _ = (C_rem / r ^ 2) * (poissonPmf u y * (1 + (((y : ℝ) - r ^ 2) / r) ^ 2)) := by ring) hdom
    calc _ ≤ (C_rem / r ^ 2) * (1 + 4 * (A + 1) ^ 2 + 4) :=
          hstep.trans (mul_le_mul_of_nonneg_left hmom_le (by positivity))
      _ = C_rem * (1 + 4 * (A + 1) ^ 2 + 4) / r ^ 2 := by ring
  have hJ_tot_bd : |r⁻¹ * ((∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r)) -
      ∫ z : ℝ, gaussPdf z * J (t + z))| ≤ ((A + 1) ^ 2 * C_J) / r ^ 2 := by
    rw [abs_mul, abs_inv, abs_of_pos hr_pos]
    have htri := abs_sub_le (∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r))
      (gaussSmooth J (1 + t / (2 * r)) m) (∫ z : ℝ, gaussPdf z * J (t + z))
    have hu_6r : u * C_J / (6 * r ^ 3) ≤ C_J / (3 * r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : u * C_J * (3 * r) ≤ (2 * r ^ 2) * C_J * (3 * r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu_le (by positivity)) (by positivity)
      linarith
    have h1 : |∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r) - ∫ z : ℝ, gaussPdf z * J (t + z)| ≤
        ((A + 1) ^ 2 * C_J) / r := by
      have hsum : C_J / (3 * r) + ((A ^ 2 / 4 + A / 2) * C_J) / r = ((1 / 3 + A ^ 2 / 4 + A / 2) * C_J) / r := by ring
      have hle : ((1 / 3 + A ^ 2 / 4 + A / 2) * C_J) / r ≤ ((A + 1) ^ 2 * C_J) / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A, hA]) (by positivity)) hr_pos.le
      linarith
    calc r⁻¹ * |∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r) - ∫ z : ℝ, gaussPdf z * J (t + z)|
        ≤ r⁻¹ * (((A + 1) ^ 2 * C_J) / r) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
      _ = ((A + 1) ^ 2 * C_J) / r ^ 2 := by ring
  -- Combine `hF_exp`, `hJ_tot_bd`, and `hrem_tsum_bd`!
  set S_F := ∑' y : ℕ, poissonPmf u y * F (((y : ℝ) - r ^ 2) / r)
  set S_J := ∑' y : ℕ, poissonPmf u y * J (((y : ℝ) - r ^ 2) / r)
  set S_R := ∑' y : ℕ, poissonPmf u y *
    ((poissonStdLLR r t (((y : ℝ) - r ^ 2) / r) - Real.log (symBinaryPoissonM r a (((y : ℝ) - r ^ 2) / r))) -
      (F (((y : ℝ) - r ^ 2) / r) + r⁻¹ * J (((y : ℝ) - r ^ 2) / r)))
  set I_F := ∫ z : ℝ, gaussPdf z * (F (t + z) + r⁻¹ * ((t ^ 2 / 4) * deriv F (t + z) +
    (t / 2) * iteratedDeriv 2 F (t + z) + (1 / 6 : ℝ) * iteratedDeriv 3 F (t + z)))
  set I_J := ∫ z : ℝ, gaussPdf z * J (t + z)
  have hrew_end : (S_F + r⁻¹ * S_J + S_R) - (I_F + r⁻¹ * I_J) =
      (S_F - I_F) + r⁻¹ * (S_J - I_J) + S_R := by ring
  rw [hrew_end]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hsum_C : (4 * (A + 1) ^ 4 * M_F) / r ^ 2 + ((A + 1) ^ 2 * C_J) / r ^ 2 +
      C_rem * (1 + 4 * (A + 1) ^ 2 + 4) / r ^ 2 = C_tot / r ^ 2 := by
    dsimp [C_tot]; ring
  linarith

/-- **Symmetric Binary Poisson Contrast `O(b^{-2})` Approximation (Appendix D, line 763):**
    For every `A ≥ 0`, there exists `C ≥ 0` such that for all `a ∈ [0, A]` and `b ≥ 2 * A + 2`:
    `|symBinaryPoissonContrast b a - symBinaryGaussContrast a| ≤ C / b^2`. -/
theorem poisson_binary_contrast_O_inv_sq {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, 0 ≤ a → a ≤ A → 2 * A + 2 ≤ b →
      |symBinaryPoissonContrast b a - symBinaryGaussContrast a| ≤ C / b ^ 2 := by
  obtain ⟨C₀, hC₀, hexp⟩ := poisson_binary_divergence_expansion hA
  refine ⟨2 * C₀, by linarith, fun {a b} ha0 haA hb => ?_⟩
  set r := b + a / 2
  have hr : 2 * A + 2 ≤ r := by dsimp [r]; linarith
  have hb_pos : 0 < b := by linarith
  have hr_ge_b : b ≤ r := by dsimp [r]; linarith
  have h0 := hexp ha0 haA (by rw [abs_zero]; exact hA) hr
  have hp := hexp ha0 haA (by rwa [abs_of_nonneg ha0]) hr
  have hm := hexp ha0 haA (by rw [abs_neg, abs_of_nonneg ha0]; exact haA) hr
  -- The `O(r^{-1})` term cancels IDENTICALLY by `symBinaryCorrection_odd`!
  have hcancel : symBinaryCorrection a 0 - (1 / 2 : ℝ) * (symBinaryCorrection a a + symBinaryCorrection a (-a)) = 0 :=
    (theorem7_odd_contrast_cancellation (symBinaryCorrection_odd a) a).2
  unfold symBinaryPoissonContrast symBinaryGaussContrast
  dsimp only
  have hrew : (symBinaryPoissonDiv r a 0 - (1 / 2 : ℝ) * (symBinaryPoissonDiv r a a + symBinaryPoissonDiv r a (-a))) -
      (symBinaryGaussDiv a 0 - (1 / 2 : ℝ) * (symBinaryGaussDiv a a + symBinaryGaussDiv a (-a))) =
      (symBinaryPoissonDiv r a 0 - (symBinaryGaussDiv a 0 + r⁻¹ * symBinaryCorrection a 0)) -
      (1 / 2 : ℝ) * (symBinaryPoissonDiv r a a - (symBinaryGaussDiv a a + r⁻¹ * symBinaryCorrection a a)) -
      (1 / 2 : ℝ) * (symBinaryPoissonDiv r a (-a) - (symBinaryGaussDiv a (-a) + r⁻¹ * symBinaryCorrection a (-a))) := by
    have h0' : r⁻¹ * (symBinaryCorrection a 0 - (1 / 2 : ℝ) * (symBinaryCorrection a a + symBinaryCorrection a (-a))) = 0 := by
      rw [hcancel, mul_zero]
    linarith
  rw [hrew]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hr_sq : C₀ / r ^ 2 ≤ C₀ / b ^ 2 :=
    div_le_div_of_nonneg_left hC₀ (sq_pos_of_pos hb_pos) (pow_le_pow_left₀ hb_pos.le hr_ge_b 2)
  linarith [h0, hp, hm, hr_sq, show 2 * C₀ / b ^ 2 = C₀ / b ^ 2 + (1 / 2 : ℝ) * (C₀ / b ^ 2) + (1 / 2 : ℝ) * (C₀ / b ^ 2) by ring]

/-- **Theorem 5 (Part 2 — Complete, Discharging the `O(b^{-2})` Expansion Hypothesis):**
    Let `a_* > 0` be the simple root of the Gaussian binary-to-ternary contrast `symBinaryGaussContrast`
    with `deriv symBinaryGaussContrast x ≥ c_0 > 0` on `[a_* - δ, a_* + δ]` (`0 ≤ a_* - δ`).
    For any optimized binary Poisson contrast `g_b` satisfying `|g_b(a) - symBinaryPoissonContrast b a| ≤ C_pert / b^2`
    (reflecting the `O(b^{-1})` stationary shift `(p_b(a), t_b(a)) = (1/2 + O(b^{-1}), O(b^{-1}))`),
    there exists `C ≥ 0` (independent of `b`) such that for all `b ≥ 2 * (a_* + δ) + 2` and every root
    `a_b ∈ [a_* - δ, a_* + δ]` of `g_b`:
    1. `|a_b - a_*| ≤ (C / c_0) / b^2`, and
    2. `|(2 * a_b * b + a_b^2) - (2 * a_* * b + a_*^2)| ≤ C' / b` (eq. (35) of the paper). -/
theorem theorem5_part2_complete
    {a_star δ c_0 C_pert : ℝ} (ha_star : 0 < a_star) (hδ : 0 ≤ δ) (hlo : 0 ≤ a_star - δ)
    (hc0 : 0 < c_0) (hCpert : 0 ≤ C_pert)
    (hH_cont : ContinuousOn symBinaryGaussContrast (Icc (a_star - δ) (a_star + δ)))
    (hH_deriv : ∀ x ∈ Ioo (a_star - δ) (a_star + δ),
      HasDerivAt symBinaryGaussContrast (deriv symBinaryGaussContrast x) x ∧ c_0 ≤ deriv symBinaryGaussContrast x)
    (hH_zero : symBinaryGaussContrast a_star = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b a_b : ℝ} {g_b : ℝ → ℝ},
        2 * (a_star + δ) + 2 ≤ b →
        a_b ∈ Icc (a_star - δ) (a_star + δ) →
        g_b a_b = 0 →
        |g_b a_b - symBinaryPoissonContrast b a_b| ≤ C_pert / b ^ 2 →
        |a_b - a_star| ≤ (C / c_0) / b ^ 2 ∧
        |(2 * a_b * b + a_b ^ 2) - (2 * a_star * b + a_star ^ 2)| ≤
          (2 * (C / c_0) + 2 * a_star * (C / c_0) + (C / c_0) ^ 2) / b := by
  obtain ⟨C_sym, hCsym, hsym⟩ := poisson_binary_contrast_O_inv_sq (A := a_star + δ) (by linarith)
  refine ⟨C_sym + C_pert, by linarith, fun {b a_b g_b} hb hab_mem hgb0 hpert => ?_⟩
  have hsym_ab := hsym (by linarith [hab_mem.1]) hab_mem.2 hb
  have hexp : |g_b a_b - (symBinaryGaussContrast a_b + b⁻¹ *
      (symBinaryCorrection a_b 0 - (1 / 2 : ℝ) * (symBinaryCorrection a_b a_b + symBinaryCorrection a_b (-a_b))))| ≤
      (C_sym + C_pert) / b ^ 2 := by
    have hcancel := (theorem7_odd_contrast_cancellation (symBinaryCorrection_odd a_b) a_b).2
    rw [hcancel, mul_zero, add_zero]
    have htri := abs_sub_le (g_b a_b) (symBinaryPoissonContrast b a_b) (symBinaryGaussContrast a_b)
    have hsum : C_pert / b ^ 2 + C_sym / b ^ 2 = (C_sym + C_pert) / b ^ 2 := by ring
    linarith
  exact theorem5_threshold_expansion_full (by linarith) ha_star hc0 (by linarith)
    hH_cont hH_deriv hH_zero symBinaryCorrection_odd hab_mem hgb0 hexp

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
