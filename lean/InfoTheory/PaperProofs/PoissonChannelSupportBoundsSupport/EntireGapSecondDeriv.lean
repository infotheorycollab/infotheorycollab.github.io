/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep3
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBoundParseval
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkAssembly

/-!
# Entire Second-Derivative Gap Function `G(z) = 1 - z ∑ p_z(y) Δ²(log Q_A)(y)`

Constructs the entire function `G(z) = 1 - z ∑' y, e^{-z} (z^y / y!) a_y` where
`a_y = log Q_A(y + 2) - 2 log Q_A(y + 1) + log Q_A(y)` for any `ShamaiOptimizer lam₀ A`,
and proves:
1. `G(0) = 1`,
2. `G` is entire (`Differentiable ℂ G`),
3. Growth bound `‖G(z)‖ ≤ M(U) * exp(‖z‖ - z.re)` on `‖z‖ ≤ U`,
4. Real-axis identity: for `u > 0`, `(G u).re = u * deriv (deriv (fun t => poissonKL t opt.optQ)) u`,
   connecting atoms of `P_A` to zeros of `G` via `rolle_second_deriv_zeros_lower_bound`.

This simultaneously discharges the low-intensity cap in Theorem 7(3) (`GapDepthFull.lean`)
and the displaced-disk zero count in Theorem 6 (`LinearUpperBoundFull.lean`).
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset Complex
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Second forward difference of `y ↦ log(y! * Q_A(y))`:
    `a_y = log((y + 2)/(y + 1)) + log Q_A(y + 2) - 2 log Q_A(y + 1) + log Q_A(y)`. -/
noncomputable def logOptQSecondDiff {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : ℝ :=
  Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
    Real.log (opt.optQ (y + 2)) - 2 * Real.log (opt.optQ (y + 1)) + Real.log (opt.optQ y)

/-- Entire second-derivative gap function `G(z) = 1 - z ∑' y, complexPoissonPmf z y * a_y`. -/
noncomputable def entireGapSecondDeriv {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (z : ℂ) : ℂ :=
  1 - z * ∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)

lemma entireGapSecondDeriv_zero {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) :
    entireGapSecondDeriv opt 0 = 1 := by
  simp [entireGapSecondDeriv]

/-- Clean direct quadratic bound on `|Real.log (opt.optQ y)|` using `opt.endpoints.2`. -/
lemma abs_log_optQ_quad_bound {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, |Real.log (opt.optQ y)| ≤ C * (1 + (y : ℝ)) ^ 2 := by
  obtain ⟨iA, hiA⟩ := opt.endpoints.2
  have hwA : 0 < opt.w.pmf iA := opt.w_pos iA
  have hB : 0 < A + lam₀ := add_pos_of_pos_of_nonneg hA hlam
  have hle1 : ∀ y : ℕ, opt.optQ y ≤ 1 := fun y => by
    unfold ShamaiOptimizer.optQ outputPmf
    calc ∑ i : Fin opt.k, opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y
        ≤ ∑ i : Fin opt.k, opt.w.pmf i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (poissonPmf_le_one (add_nonneg (opt.pts_mem i).1 hlam) y) (opt.w.nonneg i)
      _ = 1 := by simp [opt.w.sum_one]
  have hge : ∀ y : ℕ, opt.w.pmf iA * poissonPmf (A + lam₀) y ≤ opt.optQ y := fun y => by
    unfold ShamaiOptimizer.optQ outputPmf
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y := fun i _ =>
      mul_nonneg (opt.w.nonneg i) (poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam) y)
    have h1 := Finset.single_le_sum hnn (Finset.mem_univ iA)
    rwa [hiA] at h1
  set C : ℝ := max 1 (|Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y => ?_⟩
  have hpos_y := opt.optQ_pos hlam hA y
  rw [abs_of_nonpos (Real.log_nonpos hpos_y.le (hle1 y))]
  have hlog_ge : Real.log (opt.w.pmf iA * poissonPmf (A + lam₀) y) ≤ Real.log (opt.optQ y) :=
    Real.log_le_log (mul_pos hwA (poissonPmf_pos hB y)) (hge y)
  have hfac_le : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := by
    have hnat : y.factorial ≤ (max 1 y) ^ y :=
      (Nat.factorial_le_pow y).trans (Nat.pow_le_pow_left (le_max_right 1 y) y)
    have h1 : (y.factorial : ℝ) ≤ (max 1 (y : ℝ)) ^ y := by exact_mod_cast hnat
    have h2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) * Real.log (max 1 (y : ℝ)) := by
      calc Real.log (y.factorial : ℝ)
          ≤ Real.log ((max 1 (y : ℝ)) ^ y) := Real.log_le_log (by positivity) h1
        _ = (y : ℝ) * Real.log (max 1 (y : ℝ)) := Real.log_pow _ _
    have h3 : Real.log (max 1 (y : ℝ)) ≤ (y : ℝ) := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
        rw [max_eq_right hy1]
        linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) y]
  have hlog_p : Real.log (opt.w.pmf iA * poissonPmf (A + lam₀) y) =
      Real.log (opt.w.pmf iA) - (A + lam₀) + (y : ℝ) * Real.log (A + lam₀) - Real.log (y.factorial : ℝ) := by
    unfold poissonPmf
    rw [Real.log_mul hwA.ne' (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hB y).ne',
      Real.log_exp, Real.log_pow]
    ring
  have hneg_le : -Real.log (opt.optQ y) ≤
      |Real.log (opt.w.pmf iA)| + (A + lam₀) + (y : ℝ) * |Real.log (A + lam₀)| + (y : ℝ) ^ 2 := by
    have h1 : -Real.log (opt.w.pmf iA) ≤ |Real.log (opt.w.pmf iA)| := neg_le_abs _
    have h2 : -(y : ℝ) * Real.log (A + lam₀) ≤ (y : ℝ) * |Real.log (A + lam₀)| := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (A + lam₀))) (Nat.cast_nonneg (α := ℝ) y)
      linarith
    linarith
  have hC1 : |Real.log (opt.w.pmf iA)| + (A + lam₀) ≤ C := by
    have : |Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1 ≤ C := le_max_right _ _
    linarith [abs_nonneg (Real.log (A + lam₀))]
  have hC2 : |Real.log (A + lam₀)| ≤ C := by
    have : |Real.log (opt.w.pmf iA)| + (A + lam₀) + |Real.log (A + lam₀)| + 1 ≤ C := le_max_right _ _
    linarith [abs_nonneg (Real.log (opt.w.pmf iA)), hB]
  have hC3 : 1 ≤ C := le_max_left _ _
  nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ)]

/-- Growth bound and analyticity of `entireGapSecondDeriv opt`:
    for any `lam₀ ≥ 0`, `A > 0`, and `opt : ShamaiOptimizer lam₀ A`:
    1. `entireGapSecondDeriv opt` is entire (`Differentiable ℂ`),
    2. For every `U ≥ 1`, there exists `M > 0` such that `‖entireGapSecondDeriv opt z‖ ≤ M * exp(‖z‖ - z.re)`
       for all `z : ℂ` with `‖z‖ ≤ U`. -/
theorem entireGapSecondDeriv_differentiable_and_growth {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    Differentiable ℂ (entireGapSecondDeriv opt) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖entireGapSecondDeriv opt z‖ ≤
        (1 + C * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) * Real.exp (‖z‖ - z.re) := by
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := abs_log_optQ_quad_bound hlam hA opt
  have hlog_step : ∀ y : ℕ, |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))| ≤ 1 := by
    intro y
    have hge1 : (1 : ℝ) ≤ ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; push_cast; linarith
    rw [abs_of_nonneg (Real.log_nonneg hge1)]
    have hle := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hge1)
    have hsub : ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) - 1 = 1 / ((y + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have hdiv : 1 / ((y + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    linarith
  set C₁ : ℝ := 20 * C₀ + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have ha_bd : ∀ y : ℕ, |logOptQSecondDiff opt y| ≤ C₁ * (1 + (y : ℝ)) ^ 2 := by
    intro y
    unfold logOptQSecondDiff
    have h0 := hlog_step y
    have h1 := hC₀_bd (y + 2)
    have h2 := hC₀_bd (y + 1)
    have h3 := hC₀_bd y
    have htri : |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
          Real.log (opt.optQ (y + 2)) - 2 * Real.log (opt.optQ (y + 1)) + Real.log (opt.optQ y)| ≤
        |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))| +
        |Real.log (opt.optQ (y + 2))| + 2 * |Real.log (opt.optQ (y + 1))| + |Real.log (opt.optQ y)| := by
      have ha := abs_add_le (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
        Real.log (opt.optQ (y + 2)) - 2 * Real.log (opt.optQ (y + 1))) (Real.log (opt.optQ y))
      have hb := abs_sub (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
        Real.log (opt.optQ (y + 2))) (2 * Real.log (opt.optQ (y + 1)))
      have hc := abs_add_le (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))) (Real.log (opt.optQ (y + 2)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
      linarith
    push_cast at h1 h2
    have hsq0 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hsq1 : (1 + ((y : ℝ) + 2)) ^ 2 ≤ 9 * (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hsq2 : (1 + ((y : ℝ) + 1)) ^ 2 ≤ 4 * (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    dsimp [C₁]
    nlinarith [sq_nonneg (1 + (y : ℝ))]
  -- Helper: `∑' y, (r^y / y!) * (1 + y)^2 = exp(r) * (1 + 3 r + r^2)` for `r ≥ 0`!
  have hsum_r : ∀ r : ℝ, 0 ≤ r →
      HasSum (fun y : ℕ => (r ^ y / (y.factorial : ℝ)) * (C₁ * (1 + (y : ℝ)) ^ 2))
        (C₁ * Real.exp r * (1 + 3 * r + r ^ 2)) := by
    intro r hr
    have h0 := poissonPmf_hasSum_one hr
    have h1 := poissonPmf_hasSum_mean hr
    have h2_shift : HasSum (fun y : ℕ => poissonPmf r y * ((y : ℝ) * ((y : ℝ) - 1))) (r ^ 2) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_mul, sub_self, mul_zero, add_zero, sub_zero]
      have h := h0.mul_left (r ^ 2); rw [mul_one] at h
      refine h.congr_fun fun k => ?_
      unfold poissonPmf
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have htot := ((h0.add (h1.mul_left 2)).add (h2_shift.add h1)).mul_left (C₁ * Real.exp r)
    have hval : C₁ * Real.exp r * (1 + 2 * r + (r ^ 2 + r)) = C₁ * Real.exp r * (1 + 3 * r + r ^ 2) := by ring
    rw [hval] at htot
    refine htot.congr_fun fun y => ?_
    symm
    unfold poissonPmf
    have hexp : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc C₁ * Real.exp r * (Real.exp (-r) * r ^ y / ↑y.factorial +
            2 * (Real.exp (-r) * r ^ y / ↑y.factorial * ↑y) +
            (Real.exp (-r) * r ^ y / ↑y.factorial * (↑y * (↑y - 1)) +
              Real.exp (-r) * r ^ y / ↑y.factorial * ↑y))
        = (Real.exp r * Real.exp (-r)) * (r ^ y / ↑y.factorial) * (C₁ * (1 + ↑y) ^ 2) := by ring
      _ = r ^ y / ↑y.factorial * (C₁ * (1 + ↑y) ^ 2) := by rw [hexp, one_mul]
  constructor
  · -- Entire via Weierstrass M-test (`DifferentiableOn` on every ball `Metric.ball 0 R`):
    intro z₀
    set R : ℝ := ‖z₀‖ + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hdiff_on : DifferentiableOn ℂ
        (fun z : ℂ => ∑' y : ℕ, z ^ y / (y.factorial : ℂ) * (logOptQSecondDiff opt y : ℂ))
        (Metric.ball 0 R) := by
      have hM_sum := (hsum_r R hR_pos.le).summable
      have hdiff_term : ∀ y : ℕ, DifferentiableOn ℂ
          (fun z : ℂ => z ^ y / (y.factorial : ℂ) * (logOptQSecondDiff opt y : ℂ)) (Metric.ball 0 R) := fun y =>
        (((differentiable_pow y).div_const _).mul_const _).differentiableOn
      have hbd : ∀ (y : ℕ) (z : ℂ), z ∈ Metric.ball 0 R →
          ‖z ^ y / (y.factorial : ℂ) * (logOptQSecondDiff opt y : ℂ)‖ ≤
            (R ^ y / (y.factorial : ℝ)) * (C₁ * (1 + (y : ℝ)) ^ 2) := by
        intro y z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz.le y) (by positivity))
          (ha_bd y) (abs_nonneg _) (by positivity)
      exact differentiableOn_tsum_of_summable_norm hM_sum hdiff_term Metric.isOpen_ball hbd
    have hdiff_at : DifferentiableAt ℂ
        (fun z : ℂ => ∑' y : ℕ, z ^ y / (y.factorial : ℂ) * (logOptQSecondDiff opt y : ℂ)) z₀ :=
      hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith))
    have hG_eq : entireGapSecondDeriv opt = fun z : ℂ =>
        1 - z * Complex.exp (-z) * ∑' y : ℕ, z ^ y / (y.factorial : ℂ) * (logOptQSecondDiff opt y : ℂ) := by
      ext z; unfold entireGapSecondDeriv complexPoissonPmf
      congr 1; rw [mul_assoc]; congr 1; rw [← tsum_mul_left]
      exact tsum_congr fun y => by ring
    rw [hG_eq]
    exact (differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_id.mul (Complex.differentiable_exp.comp differentiable_neg).differentiableAt).mul hdiff_at)
  · refine ⟨C₁, hC₁_pos, fun z => ?_⟩
    have hsum_z := hsum_r ‖z‖ (norm_nonneg z)
    have hnorm_sum : Summable (fun y : ℕ => ‖complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖) := by
      refine Summable.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => ?_) (hsum_z.summable.mul_left (Real.exp (-z.re)))
      unfold complexPoissonPmf
      rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ha_bd y) (by positivity)) (Real.exp_pos _).le
    have htsum_le : ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ ≤
        C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re) := by
      calc ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖
          ≤ ∑' y : ℕ, ‖complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' y : ℕ, Real.exp (-z.re) * ((‖z‖ ^ y / (y.factorial : ℝ)) * (C₁ * (1 + (y : ℝ)) ^ 2)) :=
            hnorm_sum.tsum_le_tsum (fun y => by
              unfold complexPoissonPmf
              rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
                Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (ha_bd y) (by positivity)) (Real.exp_pos _).le)
              (hsum_z.summable.mul_left (Real.exp (-z.re)))
        _ = Real.exp (-z.re) * (C₁ * Real.exp ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) := by
            rw [tsum_mul_left, hsum_z.tsum_eq]
        _ = C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re) := by
            rw [show Real.exp (‖z‖ - z.re) = Real.exp (-z.re) * Real.exp ‖z‖ by
              rw [← Real.exp_add]; congr 1; ring]; ring
    have hexp_ge1 : 1 ≤ Real.exp (‖z‖ - z.re) :=
      Real.one_le_exp (sub_nonneg.mpr (Complex.re_le_norm z))
    unfold entireGapSecondDeriv
    calc ‖1 - z * ∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖z * ∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ := by rw [norm_one, norm_mul]
      _ ≤ Real.exp (‖z‖ - z.re) + ‖z‖ * (C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re)) :=
          add_le_add hexp_ge1 (mul_le_mul_of_nonneg_left htsum_le (norm_nonneg z))
      _ = (1 + C₁ * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) * Real.exp (‖z‖ - z.re) := by ring

/-! ## Real-Axis Derivative Identity and Rolle Bridge -/

/-- Differentiation of Poisson expectation `u ↦ ∑' y, poissonPmf u y * b y` for quadratically
    bounded sequences `b : ℕ → ℝ`. -/
lemma hasDerivAt_poissonExpectation_quad {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y : ℕ, |b y| ≤ C * (1 + (y : ℝ)) ^ 2) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => ∑' y : ℕ, poissonPmf t y * b y)
      (∑' y : ℕ, poissonPmf u y * (b (y + 1) - b y)) u := by
  -- Use `hasDerivAt_tsum` on `s = Ioo 0 (u + 1)` with uniform majorant!
  have hs_mem : Ioo (0 : ℝ) (u + 1) ∈ nhds u := Ioo_mem_nhds hu (by linarith)
  set R : ℝ := u + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hterm_deriv : ∀ (y : ℕ) (t : ℝ), t ∈ Ioo 0 R →
      HasDerivAt (fun s : ℝ => poissonPmf s y * b y)
        (((if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) - poissonPmf t y) * b y) t := by
    intro y t _
    unfold poissonPmf
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    have h2 : HasDerivAt (fun s : ℝ => s ^ y) ((y : ℝ) * t ^ (y - 1)) t := by
      simpa using hasDerivAt_pow y t
    have hprod := ((h1.mul h2).div_const (y.factorial : ℝ)).mul_const (b y)
    refine hprod.congr_deriv ?_
    rcases y with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
  have hsum_R : Summable (fun y : ℕ => (R ^ y / (y.factorial : ℝ)) * (1 + (y : ℝ)) ^ 2) := by
    have h := (poissonPmf_quad_hasSum hR_pos.le).summable
    refine (h.mul_left (Real.exp R)).congr fun y => ?_
    unfold poissonPmf
    have hexp : Real.exp R * Real.exp (-R) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp R * (Real.exp (-R) * R ^ y / ↑y.factorial * (1 + ↑y) ^ 2)
        = (Real.exp R * Real.exp (-R)) * (R ^ y / ↑y.factorial * (1 + ↑y) ^ 2) := by ring
      _ = R ^ y / ↑y.factorial * (1 + ↑y) ^ 2 := by rw [hexp, one_mul]
  let g : ℕ → ℝ := fun y =>
    (R ^ y / (y.factorial : ℝ) + (if y = 0 then 0 else R ^ (y - 1) / ((y - 1).factorial : ℝ))) *
      (C * (1 + (y : ℝ)) ^ 2)
  have hg_sum : Summable g := by
    have h1 : Summable (fun y : ℕ => (R ^ y / (y.factorial : ℝ)) * (C * (1 + (y : ℝ)) ^ 2)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_R.mul_left C
    have h2 : Summable (fun y : ℕ => (if y = 0 then (0 : ℝ) else R ^ (y - 1) / ((y - 1).factorial : ℝ)) *
        (C * (1 + (y : ℝ)) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hsum_R.mul_left (4 * C))
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hsq : (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + (m : ℝ)) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hC)
        (show 0 ≤ R ^ m / (m.factorial : ℝ) by positivity)
      linarith
    exact (h1.add h2).congr fun y => by dsimp [g]; ring
  have hbound : ∀ (y : ℕ) (t : ℝ), t ∈ Ioo 0 R →
      ‖((if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) - poissonPmf t y) * b y‖ ≤ g y := by
    intro y t ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) - poissonPmf t y| ≤
        (if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) + poissonPmf t y := by
      have hnn1 : 0 ≤ (if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) := by
        split_ifs <;> [exact le_rfl; exact poissonPmf_nonneg ht.1.le _]
      have hnn2 : 0 ≤ poissonPmf t y := poissonPmf_nonneg ht.1.le y
      rw [abs_le]; constructor <;> linarith
    have hp_le : ∀ k : ℕ, poissonPmf t k ≤ R ^ k / (k.factorial : ℝ) := fun k => by
      unfold poissonPmf
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hpow : t ^ k ≤ R ^ k := pow_le_pow_left₀ ht.1.le ht.2.le k
      exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg ht.1.le k, Real.exp_pos (-t)]) (by positivity)
    have h2 : (if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) + poissonPmf t y ≤
        R ^ y / (y.factorial : ℝ) + (if y = 0 then 0 else R ^ (y - 1) / ((y - 1).factorial : ℝ)) := by
      have hy := hp_le y
      split_ifs
      · linarith
      · linarith [hp_le (y - 1)]
    exact mul_le_mul (h1.trans h2) (hb y) (abs_nonneg _) (by positivity)
  have hsum_u : Summable (fun y : ℕ => poissonPmf u y * b y) := by
    refine Summable.of_norm_bounded (g := fun y => C * (poissonPmf u y * (1 + (y : ℝ)) ^ 2))
      ((poissonPmf_quad_hasSum hu.le).summable.mul_left C) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu.le y)]
    have h := mul_le_mul_of_nonneg_left (hb y) (poissonPmf_nonneg hu.le y)
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected (g := fun y t => poissonPmf t y * b y)
    (g' := fun y t => ((if y = 0 then (0 : ℝ) else poissonPmf t (y - 1)) - poissonPmf t y) * b y)
    hg_sum isOpen_Ioo isPreconnected_Ioo hterm_deriv hbound (y₀ := u) ⟨hu, by dsimp [R]; linarith⟩ hsum_u
    ⟨hu, by dsimp [R]; linarith⟩
  refine hderiv.congr_deriv ?_
  have hs1 : Summable (fun y : ℕ => (if y = 0 then (0 : ℝ) else poissonPmf u (y - 1)) * b y) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine Summable.of_norm_bounded (g := fun m => 4 * C * (poissonPmf u m * (1 + (m : ℝ)) ^ 2))
      ((poissonPmf_quad_hasSum hu.le).summable.mul_left (4 * C)) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu.le m)]
    have hsq : (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + (m : ℝ)) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h := mul_le_mul_of_nonneg_left ((hb (m + 1)).trans (mul_le_mul_of_nonneg_left hsq hC))
      (poissonPmf_nonneg hu.le m)
    linarith
  have hs_shift : ∑' y : ℕ, (if y = 0 then (0 : ℝ) else poissonPmf u (y - 1)) * b y =
      ∑' m : ℕ, poissonPmf u m * b (m + 1) := by
    rw [hs1.tsum_eq_zero_add]; simp
  calc ∑' y : ℕ, ((if y = 0 then (0 : ℝ) else poissonPmf u (y - 1)) - poissonPmf u y) * b y
      = (∑' y : ℕ, (if y = 0 then (0 : ℝ) else poissonPmf u (y - 1)) * b y) -
          (∑' y : ℕ, poissonPmf u y * b y) := by
        simp_rw [sub_mul]; exact hs1.tsum_sub hsum_u
    _ = (∑' m : ℕ, poissonPmf u m * b (m + 1)) - (∑' y : ℕ, poissonPmf u y * b y) := by rw [hs_shift]
    _ = ∑' y : ℕ, poissonPmf u y * (b (y + 1) - b y) := by
        have hs1' : Summable (fun m : ℕ => poissonPmf u m * b (m + 1)) := by
          refine Summable.of_norm_bounded (g := fun m => 4 * C * (poissonPmf u m * (1 + (m : ℝ)) ^ 2))
            ((poissonPmf_quad_hasSum hu.le).summable.mul_left (4 * C)) fun m => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hu.le m)]
          have hsq : (1 + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + (m : ℝ)) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h := mul_le_mul_of_nonneg_left ((hb (m + 1)).trans (mul_le_mul_of_nonneg_left hsq hC))
            (poissonPmf_nonneg hu.le m)
          linarith
        rw [← hs1'.tsum_sub hsum_u]; exact tsum_congr fun y => by ring

/-- Real-axis second-derivative identity: for `u > 0`,
    `(entireGapSecondDeriv opt (u : ℂ)).re = u * deriv (deriv (fun t => poissonKL t opt.optQ)) u`,
    and `t ↦ poissonKL t opt.optQ` is twice differentiable on `(0, ∞)` with continuous derivatives. -/
theorem entireGapSecondDeriv_real_eq {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) :
    (∀ u : ℝ, 0 < u →
      DifferentiableAt ℝ (fun t => poissonKL t opt.optQ) u ∧
      DifferentiableAt ℝ (deriv (fun t => poissonKL t opt.optQ)) u ∧
      (entireGapSecondDeriv opt (u : ℂ)).re = u * deriv (deriv (fun t => poissonKL t opt.optQ)) u) := by
  obtain ⟨C₀, hC₀_pos, hC₀_bd⟩ := abs_log_optQ_quad_bound hlam hA opt
  let b : ℕ → ℝ := fun y => -Real.log (y.factorial : ℝ) - Real.log (opt.optQ y)
  have hb_bd : ∀ y : ℕ, |b y| ≤ (C₀ + 1) * (1 + (y : ℝ)) ^ 2 := by
    intro y; dsimp [b]
    have hfac_nn : 0 ≤ Real.log (y.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos y)
    have hfac_le : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hnat : y.factorial ≤ (max 1 y) ^ y :=
        (Nat.factorial_le_pow y).trans (Nat.pow_le_pow_left (le_max_right 1 y) y)
      have h1 : (y.factorial : ℝ) ≤ (max 1 (y : ℝ)) ^ y := by exact_mod_cast hnat
      have h2 : Real.log (y.factorial : ℝ) ≤ (y : ℝ) * Real.log (max 1 (y : ℝ)) := by
        calc Real.log (y.factorial : ℝ) ≤ Real.log ((max 1 (y : ℝ)) ^ y) := Real.log_le_log (by positivity) h1
          _ = (y : ℝ) * Real.log (max 1 (y : ℝ)) := Real.log_pow _ _
      have h3 : Real.log (max 1 (y : ℝ)) ≤ (y : ℝ) := by
        rcases eq_or_ne y 0 with rfl | hy
        · simp
        · have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy
          rw [max_eq_right hy1]; linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have htri : |-Real.log (y.factorial : ℝ) - Real.log (opt.optQ y)| ≤
        Real.log (y.factorial : ℝ) + |Real.log (opt.optQ y)| := by
      have := abs_sub (-Real.log (y.factorial : ℝ)) (Real.log (opt.optQ y))
      rw [abs_neg, abs_of_nonneg hfac_nn] at this; exact this
    have := hC₀_bd y
    nlinarith [Nat.cast_nonneg (α := ℝ) y, sq_nonneg (y : ℝ)]
  let b₁ : ℕ → ℝ := fun y => b (y + 1) - b y
  have hb₁_bd : ∀ y : ℕ, |b₁ y| ≤ 5 * (C₀ + 1) * (1 + (y : ℝ)) ^ 2 := by
    intro y; dsimp [b₁]
    have h1 := hb_bd (y + 1); have h2 := hb_bd y
    have hsq : (1 + ((y + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + (y : ℝ)) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have htri := abs_sub (b (y + 1)) (b y)
    nlinarith [sq_nonneg (1 + (y : ℝ))]
  have hKL_eq : ∀ t : ℝ, 0 < t →
      poissonKL t opt.optQ = t * Real.log t - t + ∑' y : ℕ, poissonPmf t y * b y := by
    intro t ht
    unfold poissonKL countableRelativeEntropy
    have hpt : ∀ y : ℕ,
        relativeTerm (poissonPmf t y) (opt.optQ y) =
        poissonPmf t y * (y : ℝ) * Real.log t - poissonPmf t y * t + poissonPmf t y * b y +
          (opt.optQ y - poissonPmf t y) := by
      intro y
      have hp_pos : 0 < poissonPmf t y := poissonPmf_pos ht y
      have hq_pos : 0 < opt.optQ y := opt.optQ_pos hlam hA y
      unfold relativeTerm
      have hlogp : Real.log (poissonPmf t y) = -t + (y : ℝ) * Real.log t - Real.log (y.factorial : ℝ) := by
        unfold poissonPmf
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (Real.exp_pos _).ne' (pow_pos ht y).ne',
          Real.log_exp, Real.log_pow]
      rw [hlogp]; dsimp [b]; ring
    simp_rw [hpt]
    have hs1 : Summable (fun y : ℕ => poissonPmf t y * (y : ℝ) * Real.log t) :=
      (poissonPmf_hasSum_mean ht.le).summable.mul_right (Real.log t)
    have hs2 : Summable (fun y : ℕ => poissonPmf t y * t) :=
      (poissonPmf_hasSum_one ht.le).summable.mul_right t
    have hs3 : Summable (fun y : ℕ => poissonPmf t y * b y) := by
      refine Summable.of_norm_bounded (g := fun y => (C₀ + 1) * (poissonPmf t y * (1 + (y : ℝ)) ^ 2))
        ((poissonPmf_quad_hasSum ht.le).summable.mul_left (C₀ + 1)) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg ht.le y)]
      have h := mul_le_mul_of_nonneg_left (hb_bd y) (poissonPmf_nonneg ht.le y); linarith
    have hsQ : HasSum opt.optQ 1 := by
      have hsum_i : ∀ i : Fin opt.k, HasSum (fun y : ℕ => opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y) (opt.w.pmf i) :=
        fun i => by simpa [mul_one] using (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam)).mul_left (opt.w.pmf i)
      have htot := hasSum_sum (s := Finset.univ) fun i _ => hsum_i i
      rw [opt.w.sum_one] at htot; exact htot
    have hs4 : Summable (fun y : ℕ => opt.optQ y - poissonPmf t y) :=
      hsQ.summable.sub (poissonPmf_hasSum_one ht.le).summable
    have htsum4 : ∑' y : ℕ, (opt.optQ y - poissonPmf t y) = 0 := by
      rw [hsQ.summable.tsum_sub (poissonPmf_hasSum_one ht.le).summable, hsQ.tsum_eq,
        (poissonPmf_hasSum_one ht.le).tsum_eq, sub_self]
    rw [((hs1.sub hs2).add hs3).tsum_add hs4, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2,
      tsum_mul_right, tsum_mul_right,
      (poissonPmf_hasSum_mean ht.le).tsum_eq, (poissonPmf_hasSum_one ht.le).tsum_eq, one_mul, htsum4, add_zero]
  have hd1 : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun t => poissonKL t opt.optQ)
        (Real.log u + ∑' y : ℕ, poissonPmf u y * b₁ y) u := by
    intro u hu
    have hlog : HasDerivAt (fun t : ℝ => t * Real.log t - t) (Real.log u) u := by
      have h1 := (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu.ne')
      have h2 := h1.sub (hasDerivAt_id' u)
      refine h2.congr_deriv ?_; field_simp [hu.ne']; ring
    have hE := hasDerivAt_poissonExpectation_quad (by positivity) hb_bd hu
    have hsum := hlog.add hE
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact hKL_eq t ht
  have hd2 : ∀ u : ℝ, 0 < u →
      HasDerivAt (deriv (fun t => poissonKL t opt.optQ))
        (u⁻¹ + ∑' y : ℕ, poissonPmf u y * (b₁ (y + 1) - b₁ y)) u := by
    intro u hu
    have h1 := (Real.hasDerivAt_log hu.ne').add (hasDerivAt_poissonExpectation_quad (by positivity) hb₁_bd hu)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with t ht
    exact (hd1 t ht).deriv
  intro u hu
  refine ⟨(hd1 u hu).differentiableAt, (hd2 u hu).differentiableAt, ?_⟩
  rw [(hd2 u hu).deriv]
  have hb2_eq : ∀ y : ℕ, b₁ (y + 1) - b₁ y = -logOptQSecondDiff opt y := by
    intro y; dsimp [b₁, b]; unfold logOptQSecondDiff
    have hfac1 : Real.log (((y + 1).factorial : ℝ)) = Real.log ((y + 1 : ℕ) : ℝ) + Real.log (y.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hfac2 : Real.log (((y + 2).factorial : ℝ)) =
        Real.log ((y + 2 : ℕ) : ℝ) + Real.log ((y + 1 : ℕ) : ℝ) + Real.log (y.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hfac1]; ring
    rw [Real.log_div (by positivity) (by positivity), hfac2, hfac1]; ring
  simp_rw [hb2_eq, mul_neg, tsum_neg]
  -- Now compare with `(entireGapSecondDeriv opt (u : ℂ)).re`!
  have hreal_tsum : (∑' y : ℕ, complexPoissonPmf (u : ℂ) y * (logOptQSecondDiff opt y : ℂ)) =
      ((∑' y : ℕ, poissonPmf u y * logOptQSecondDiff opt y : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext y
    unfold complexPoissonPmf poissonPmf
    push_cast; rfl
  unfold entireGapSecondDeriv
  rw [hreal_tsum]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  field_simp [hu.ne']; ring

/-- **Rolle Bridge for `ShamaiOptimizer`:**
    For any `0 < a ≤ b` with `[a, b] ⊆ [λ₀, A + λ₀]`, the set `S` of support atoms of `opt`
    lying in `[a, b]` (in total intensity `u = pts i + lam₀`) yields a finite set `Z ⊆ (a, b)`
    of zeros of `entireGapSecondDeriv opt` with `2 * S.card - 4 ≤ Z.card`. -/
theorem rolle_zeros_of_shamaiOptimizer {lam₀ A a b : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (ha : 0 < a) (hab : a ≤ b) (hal : lam₀ ≤ a) (hbB : b ≤ A + lam₀)
    (opt : ShamaiOptimizer lam₀ A) :
    let S : Finset ℝ := (Finset.univ.image (fun i : Fin opt.k => opt.pts i + lam₀)).filter
      (fun u => a ≤ u ∧ u ≤ b)
    ∃ Z : Finset ℝ, (∀ z ∈ Z, z ∈ Ioo a b) ∧ (∀ z ∈ Z, entireGapSecondDeriv opt (z : ℂ) = 0) ∧
      2 * S.card - 4 ≤ Z.card := by
  intro S
  let f : ℝ → ℝ := fun t => poissonKL t opt.optQ - dtpcCapNats lam₀ A A
  have hsmooth := entireGapSecondDeriv_real_eq hlam hA opt
  have hf_diff_pos : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    (hsmooth t ht).1.sub (differentiableAt_const _)
  have hf'_eq : ∀ t : ℝ, 0 < t → deriv f t = deriv (fun s => poissonKL s opt.optQ) t := fun t ht => by
    dsimp [f]; exact deriv_sub_const _
  have hf'_diff_pos : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t := fun t ht => by
    have h1 := (hsmooth t ht).2.1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hf'_eq s hs
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht =>
    (hf_diff_pos t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hf_diff_pos t (lt_trans ha ht.1)).differentiableWithinAt
  have hf'_cont : ContinuousOn (deriv f) (Icc a b) := fun t ht =>
    (hf'_diff_pos t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  have hf'_diff : DifferentiableOn ℝ (deriv f) (Ioo a b) := fun t ht =>
    (hf'_diff_pos t (lt_trans ha ht.1)).differentiableWithinAt
  have hf_nonpos : ∀ t ∈ Icc a b, f t ≤ 0 := fun t ht => by
    dsimp [f]; unfold ShamaiOptimizer.optQ
    have hx0 : 0 ≤ t - lam₀ := by linarith [ht.1]
    have hxA : t - lam₀ ≤ A := by linarith [ht.2]
    have hk := opt.kkt_le (t - lam₀) hx0 hxA
    rw [sub_add_cancel] at hk; linarith
  have hS_sub : ∀ u ∈ S, u ∈ Icc a b := fun u hu => (Finset.mem_filter.mp hu).2
  have hS_zero : ∀ u ∈ S, f u = 0 := fun u hu => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
    dsimp [f]; unfold ShamaiOptimizer.optQ; linarith [opt.kkt_eq i]
  obtain ⟨Z, hZ_mem, hZ_zero, hZ_card⟩ :=
    rolle_second_deriv_zeros_lower_bound hf_cont hf_diff hf'_cont hf'_diff hf_nonpos hS_sub hS_zero
  refine ⟨Z, hZ_mem, fun z hz => ?_, hZ_card⟩
  have hz_pos : 0 < z := lt_trans ha (hZ_mem z hz).1
  have hre : (entireGapSecondDeriv opt (z : ℂ)).re = 0 := by
    rw [(hsmooth z hz_pos).2.2]
    have hderiv_eq : deriv (deriv (fun s => poissonKL s opt.optQ)) z = deriv (deriv f) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hz_pos] with s hs
      exact (hf'_eq s hs).symm
    rw [hderiv_eq, hZ_zero z hz, mul_zero]
  have him : (entireGapSecondDeriv opt (z : ℂ)).im = 0 := by
    have hreal_tsum : (∑' y : ℕ, complexPoissonPmf (z : ℂ) y * (logOptQSecondDiff opt y : ℂ)) =
        ((∑' y : ℕ, poissonPmf z y * logOptQSecondDiff opt y : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext y; unfold complexPoissonPmf poissonPmf
      push_cast; rfl
    unfold entireGapSecondDeriv
    rw [hreal_tsum]
    simp
  exact Complex.ext hre him

/-- Polynomial-in-`B` quadratic bound on `|Real.log (opt.optQ y)|`, with constant depending ONLY
    on `lam₀` (independent of `opt` and `A ≥ 1`). -/
lemma abs_log_optQ_poly_bound {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ K_lam : ℝ, 0 < K_lam ∧ ∀ {A : ℝ} (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A) (y : ℕ),
      |Real.log (opt.optQ y)| ≤ (K_lam + (A + lam₀)) * (1 + (y : ℝ)) ^ 2 := by
  obtain ⟨K, hK_pos, hK_bd⟩ := rescaledLogRatio_quad_bound hlam
  -- First: `y * digammaWeight y ≥ digammaWeight 1` for all `y ≥ 1` via `digammaWeight_succ_diff_le`!
  have hmul_mono : ∀ y : ℕ, 1 ≤ y → digammaWeight 1 ≤ (y : ℝ) * digammaWeight y := by
    intro y hy
    induction y with
    | zero => omega
    | succ m ih =>
      rcases m.eq_zero_or_pos with rfl | hm
      · simp
      · have ih' := ih hm
        have hdiff := digammaWeight_succ_diff_le hm
        have h1 : digammaWeight m - digammaWeight m / ((m : ℝ) + 1) ≤ digammaWeight (m + 1) := by
          have := (abs_le.mp hdiff).1; push_cast at this ⊢; linarith
        have hm1 : 0 < (m : ℝ) + 1 := by positivity
        have h2 : (m : ℝ) * digammaWeight m ≤ ((m + 1 : ℕ) : ℝ) * digammaWeight (m + 1) := by
          have hmul := mul_le_mul_of_nonneg_left h1 hm1.le
          have heq : ((m : ℝ) + 1) * (digammaWeight m - digammaWeight m / ((m : ℝ) + 1)) =
              (m : ℝ) * digammaWeight m := by field_simp; ring
          push_cast; linarith
        exact ih'.trans h2
  set C_q : ℝ := |Real.log (digammaWeight 1)| + 1
  have hlogq_bd : ∀ y : ℕ, |Real.log (digammaWeight y)| ≤ C_q * (1 + (y : ℝ)) ^ 2 := by
    intro y
    rcases y.eq_zero_or_pos with rfl | hy
    · have h0 : digammaWeight 0 = Real.exp (-1) := rfl
      rw [h0, Real.log_exp, abs_neg, abs_one]
      simp only [Nat.cast_zero, add_zero, one_pow, mul_one]
      dsimp [C_q]; linarith [abs_nonneg (Real.log (digammaWeight 1))]
    · have hq_pos : 0 < digammaWeight y := digammaWeight_pos y
      have hq_le1 : digammaWeight y ≤ 1 :=
        (digammaWeight_le_poissonPmf_diag hy).trans (poissonPmf_le_one (Nat.cast_nonneg y) y)
      rw [abs_of_nonpos (Real.log_nonpos hq_pos.le hq_le1)]
      have hge : digammaWeight 1 / (y : ℝ) ≤ digammaWeight y := by
        rw [div_le_iff₀ (by exact_mod_cast hy)]; linarith [hmul_mono y hy]
      have hlog_ge : Real.log (digammaWeight 1) - Real.log (y : ℝ) ≤ Real.log (digammaWeight y) := by
        rw [← Real.log_div (digammaWeight_pos 1).ne' (by positivity)]
        exact Real.log_le_log (div_pos (digammaWeight_pos 1) (by exact_mod_cast hy)) hge
      have hlogy : Real.log (y : ℝ) ≤ (y : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (y : ℝ) by exact_mod_cast hy)]
      have hneg1 : -Real.log (digammaWeight 1) ≤ |Real.log (digammaWeight 1)| := neg_le_abs _
      have h1y : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
      have hy2 : (y : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
      dsimp [C_q]; nlinarith [abs_nonneg (Real.log (digammaWeight 1))]
  refine ⟨K + C_q + 3, by dsimp [C_q]; positivity, fun {A} hA opt y => ?_⟩
  have hA_pos : 0 < A := by linarith
  -- Bound `0 ≤ dtpcCapNats lam₀ A A ≤ 2 + A + lam₀` via `opt.kkt_eq` and `frozenMI_le_bound`:
  have hCA_nn : 0 ≤ dtpcCapNats lam₀ A A := by
    obtain ⟨i0, _⟩ := opt.endpoints.1
    rw [← opt.kkt_eq i0]
    unfold poissonKL countableRelativeEntropy
    exact tsum_nonneg fun y => relativeTerm_nonneg (poissonPmf_nonneg (add_nonneg (opt.pts_mem i0).1 hlam) y)
      (opt.optQ_pos hlam hA_pos y)
  have hCA_le : dtpcCapNats lam₀ A A ≤ 2 + (A + lam₀) := by
    rw [← opt.achieves]
    unfold dtpcMINats
    have hsh : dtpcDiscreteMI lam₀ opt.k opt.pts opt.w =
        dtpcDiscreteMI 0 opt.k (fun i => opt.pts i + lam₀) opt.w := by
      unfold dtpcDiscreteMI; simp [poissonTrans]
    rw [hsh]
    have hbd := frozenMI_le_bound (A := A + lam₀) (fun i => opt.pts i + lam₀) opt.w
      (fun i => ⟨add_nonneg (opt.pts_mem i).1 hlam, by linarith [(opt.pts_mem i).2]⟩)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hbd hlog2.le
    have hcancel : Real.log 2 * ((2 + Real.log 2 * (A + lam₀)) / Real.log 2) =
        2 + Real.log 2 * (A + lam₀) := by field_simp [hlog2.ne']
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [add_nonneg hA_pos.le hlam]
  -- `Real.log (opt.optQ y) = opt.logRatio y - dtpcCapNats lam₀ A A + Real.log (digammaWeight y)`
  have hlog_eq : Real.log (opt.optQ y) =
      opt.logRatio y - dtpcCapNats lam₀ A A + Real.log (digammaWeight y) := by
    unfold ShamaiOptimizer.logRatio ShamaiOptimizer.rescaledQ
    rw [Real.log_div (mul_pos (Real.exp_pos _) (opt.optQ_pos hlam hA_pos y)).ne' (digammaWeight_pos y).ne',
      Real.log_mul (Real.exp_pos _).ne' (opt.optQ_pos hlam hA_pos y).ne', Real.log_exp]
    ring
  rw [hlog_eq]
  have htri : |opt.logRatio y - dtpcCapNats lam₀ A A + Real.log (digammaWeight y)| ≤
      |opt.logRatio y| + |dtpcCapNats lam₀ A A| + |Real.log (digammaWeight y)| := by
    have h1 := abs_add_le (opt.logRatio y - dtpcCapNats lam₀ A A) (Real.log (digammaWeight y))
    have h2 := abs_sub (opt.logRatio y) (dtpcCapNats lam₀ A A)
    linarith
  have h1 := hK_bd hA opt y
  have h2 := hlogq_bd y
  rw [abs_of_nonneg hCA_nn] at htri
  have hsq : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
  nlinarith [sq_nonneg (1 + (y : ℝ))]

/-- **Uniform polynomial-in-`B` growth bound for `entireGapSecondDeriv opt`:**
    For every `lam₀ ≥ 0`, there exists `C_lam > 0` such that for every `A ≥ 1` and every
    `opt : ShamaiOptimizer lam₀ A`,
    `‖entireGapSecondDeriv opt z‖ ≤ (1 + C_lam * (1 + A + lam₀) * ‖z‖ * (1 + 3‖z‖ + ‖z‖^2)) * exp(‖z‖ - z.re)`. -/
theorem entireGapSecondDeriv_poly_growth {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ C_lam : ℝ, 0 < C_lam ∧ ∀ {A : ℝ} (hA : 1 ≤ A) (opt : ShamaiOptimizer lam₀ A) (z : ℂ),
      ‖entireGapSecondDeriv opt z‖ ≤
        (1 + C_lam * (1 + (A + lam₀)) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) * Real.exp (‖z‖ - z.re) := by
  obtain ⟨K_lam, hK_pos, hK_bd⟩ := abs_log_optQ_poly_bound hlam
  refine ⟨20 * (K_lam + 1) + 1, by positivity, fun {A} hA opt z => ?_⟩
  set C₁ : ℝ := (20 * (K_lam + 1) + 1) * (1 + (A + lam₀))
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have ha_bd : ∀ y : ℕ, |logOptQSecondDiff opt y| ≤ C₁ * (1 + (y : ℝ)) ^ 2 := by
    intro y; unfold logOptQSecondDiff
    have hlog_step : |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))| ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]; push_cast; linarith
      rw [abs_of_nonneg (Real.log_nonneg hge1)]
      have hle := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hge1)
      have hsub : ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) - 1 = 1 / ((y + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have hdiv : 1 / ((y + 1 : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; push_cast; linarith
      linarith
    have h1 := hK_bd hA opt (y + 2)
    have h2 := hK_bd hA opt (y + 1)
    have h3 := hK_bd hA opt y
    have htri : |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
          Real.log (opt.optQ (y + 2)) - 2 * Real.log (opt.optQ (y + 1)) + Real.log (opt.optQ y)| ≤
        |Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))| +
        |Real.log (opt.optQ (y + 2))| + 2 * |Real.log (opt.optQ (y + 1))| + |Real.log (opt.optQ y)| := by
      have ha := abs_add_le (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
        Real.log (opt.optQ (y + 2)) - 2 * Real.log (opt.optQ (y + 1))) (Real.log (opt.optQ y))
      have hb := abs_sub (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ)) +
        Real.log (opt.optQ (y + 2))) (2 * Real.log (opt.optQ (y + 1)))
      have hc := abs_add_le (Real.log (((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ))) (Real.log (opt.optQ (y + 2)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb; linarith
    push_cast at h1 h2
    have hsq0 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hsq1 : (1 + ((y : ℝ) + 2)) ^ 2 ≤ 9 * (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hsq2 : (1 + ((y : ℝ) + 1)) ^ 2 ≤ 4 * (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hKB : K_lam + (A + lam₀) ≤ (K_lam + 1) * (1 + (A + lam₀)) := by nlinarith
    dsimp [C₁]; nlinarith [sq_nonneg (1 + (y : ℝ))]
  have hsum_z : HasSum (fun y : ℕ => (‖z‖ ^ y / (y.factorial : ℝ)) * (C₁ * (1 + (y : ℝ)) ^ 2))
      (C₁ * Real.exp ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) := by
    have h0 := poissonPmf_hasSum_one (norm_nonneg z)
    have h1 := poissonPmf_hasSum_mean (norm_nonneg z)
    have h2_shift : HasSum (fun y : ℕ => poissonPmf ‖z‖ y * ((y : ℝ) * ((y : ℝ) - 1))) (‖z‖ ^ 2) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_mul, sub_self, mul_zero, add_zero, sub_zero]
      have h := h0.mul_left (‖z‖ ^ 2); rw [mul_one] at h
      refine h.congr_fun fun k => ?_
      unfold poissonPmf
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have htot := ((h0.add (h1.mul_left 2)).add (h2_shift.add h1)).mul_left (C₁ * Real.exp ‖z‖)
    have hval : C₁ * Real.exp ‖z‖ * (1 + 2 * ‖z‖ + (‖z‖ ^ 2 + ‖z‖)) = C₁ * Real.exp ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) := by ring
    rw [hval] at htot
    refine htot.congr_fun fun y => ?_
    symm
    unfold poissonPmf
    have hexp : Real.exp ‖z‖ * Real.exp (-‖z‖) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc C₁ * Real.exp ‖z‖ * (Real.exp (-‖z‖) * ‖z‖ ^ y / ↑y.factorial +
            2 * (Real.exp (-‖z‖) * ‖z‖ ^ y / ↑y.factorial * ↑y) +
            (Real.exp (-‖z‖) * ‖z‖ ^ y / ↑y.factorial * (↑y * (↑y - 1)) +
              Real.exp (-‖z‖) * ‖z‖ ^ y / ↑y.factorial * ↑y))
        = (Real.exp ‖z‖ * Real.exp (-‖z‖)) * (‖z‖ ^ y / ↑y.factorial) * (C₁ * (1 + ↑y) ^ 2) := by ring
      _ = ‖z‖ ^ y / ↑y.factorial * (C₁ * (1 + ↑y) ^ 2) := by rw [hexp, one_mul]
  have hnorm_sum : Summable (fun y : ℕ => ‖complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => ?_) (hsum_z.summable.mul_left (Real.exp (-z.re)))
    unfold complexPoissonPmf
    rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha_bd y) (by positivity)) (Real.exp_pos _).le
  have htsum_le : ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ ≤
      C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re) := by
    calc ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖
        ≤ ∑' y : ℕ, ‖complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' y : ℕ, Real.exp (-z.re) * ((‖z‖ ^ y / (y.factorial : ℝ)) * (C₁ * (1 + (y : ℝ)) ^ 2)) :=
          hnorm_sum.tsum_le_tsum (fun y => by
            unfold complexPoissonPmf
            rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
              Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha_bd y) (by positivity)) (Real.exp_pos _).le)
            (hsum_z.summable.mul_left (Real.exp (-z.re)))
      _ = Real.exp (-z.re) * (C₁ * Real.exp ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) := by
          rw [tsum_mul_left, hsum_z.tsum_eq]
      _ = C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re) := by
          rw [show Real.exp (‖z‖ - z.re) = Real.exp (-z.re) * Real.exp ‖z‖ by
            rw [← Real.exp_add]; congr 1; ring]; ring
  have hexp_ge1 : 1 ≤ Real.exp (‖z‖ - z.re) := Real.one_le_exp (sub_nonneg.mpr (Complex.re_le_norm z))
  unfold entireGapSecondDeriv
  calc ‖1 - z * ∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖
      ≤ ‖(1 : ℂ)‖ + ‖z * ∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ := norm_sub_le _ _
    _ = 1 + ‖z‖ * ‖∑' y : ℕ, complexPoissonPmf z y * (logOptQSecondDiff opt y : ℂ)‖ := by rw [norm_one, norm_mul]
    _ ≤ Real.exp (‖z‖ - z.re) + ‖z‖ * (C₁ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (‖z‖ - z.re)) :=
        add_le_add hexp_ge1 (mul_le_mul_of_nonneg_left htsum_le (norm_nonneg z))
    _ = (1 + (20 * (K_lam + 1) + 1) * (1 + (A + lam₀)) * ‖z‖ * (1 + 3 * ‖z‖ + ‖z‖ ^ 2)) * Real.exp (‖z‖ - z.re) := by
        dsimp [C₁]; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
