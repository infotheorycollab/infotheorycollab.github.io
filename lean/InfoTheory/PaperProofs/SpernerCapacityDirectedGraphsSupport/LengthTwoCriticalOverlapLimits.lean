import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalDisjointMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialCandidates

/-! Convert the quantitative overlap bounds into the critical-window limits. -/

noncomputable section

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem order_power_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

/-- The pair bound in a bounded neighborhood gives uniform decay in the
shrinking window, where the involution mean grows subpolynomially. -/
theorem eventually_lengthTwo_critical_b2_of_overlap_bound {C : ℝ} (hC : 0 < C)
    (hBound : ∀ᶠ n : ℕ in atTop,
      let m := lengthTwoUpperOrder n
      lengthTwoB2 n m ≤ C * (lengthTwoMu n m ^ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) +
        lengthTwoMu n m * (n : ℝ) ^ (-(1 / 2 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoB2 n m < δ := by
  have hDecay := (order_power_tendsto_zero (a := 1 / 40) (by norm_num)).eventually_lt_const
    (show 0 < δ / (2 * C) by positivity)
  filter_upwards [hBound, hDecay, eventually_lengthTwo_critical_eq_upper, eventually_ge_atTop (1 : ℕ),
    eventually_lengthTwoMu_le_rpow_of_window (ε := 1 / 80) (by norm_num)] with n hBound hDecay hEq hn hMu m hw
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hMu0 : 0 ≤ lengthTwoMu n m := by unfold lengthTwoMu; positivity
  have hMu' := hMu m hw
  have hSq : lengthTwoMu n m ^ 2 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    calc
      _ ≤ ((n : ℝ) ^ (1 / 80 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hMu0 hMu' _
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h₁ : lengthTwoMu n m ^ 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 40 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hSq (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn0]
    congr 1
    norm_num
  have h₂ : lengthTwoMu n m * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 40 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hMu' (by positivity)).trans ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h := hEq m hw
  subst m
  exact (hBound.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le)).trans_lt (by
    have h := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hDecay
    nlinarith only [h])

/-- The non-involutive count vanishes uniformly in the shrinking window
once its two mean contributions have the printed bounds. -/
theorem eventually_lengthTwo_critical_nonInvolutive_of_overlap_bound {C : ℝ} (hC : 0 < C)
    (hBound : ∀ᶠ n : ℕ in atTop,
      let m := lengthTwoUpperOrder n
      lengthTwoNonInvolutiveSum n m ≤ C * (lengthTwoNu n m + lengthTwoMu n m * (n : ℝ) ^ (-(1 / 4 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      lengthTwoNonInvolutiveSum n m < δ := by
  have hDecay := (order_power_tendsto_zero (a := 1 / 8) (by norm_num)).eventually_lt_const
    (show 0 < δ / (2 * C) by positivity)
  filter_upwards [hBound, hDecay, eventually_lengthTwo_critical_eq_upper, eventually_ge_atTop (1 : ℕ),
    eventually_lengthTwoNu_le_inv_of_window, eventually_lengthTwoMu_le_rpow_of_window (ε := 1 / 8) (by norm_num)]
    with n hBound hDecay hEq hn hNu hMu m hw
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have h₁ : lengthTwoNu n m ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    refine (hNu m hw).trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h₂ : lengthTwoMu n m * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (hMu m hw) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn0]
    congr 1
    norm_num
  have h := hEq m hw
  subst m
  exact (hBound.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le)).trans_lt (by
    have h := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hDecay
    nlinarith only [h])

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
