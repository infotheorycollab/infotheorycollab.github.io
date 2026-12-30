import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoEndpointMeans
import Mathlib.Algebra.Order.Floor.Semiring

/-! The means at the rounded concentration endpoints. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

def lengthTwoLowerOrder (n : ℕ) : ℕ := ⌊lengthTwoXn n - lengthTwoEtaN n⌋₊

def lengthTwoUpperExcludedOrder (n : ℕ) : ℕ := ⌊lengthTwoXn n + lengthTwoEtaN n⌋₊ + 1

theorem eventually_lengthTwo_endpoint_orders :
    ∀ᶠ n : ℕ in atTop,
      |(lengthTwoLowerOrder n : ℝ) - lengthTwoXn n| ≤ 2 ∧
      |(lengthTwoUpperExcludedOrder n : ℝ) - lengthTwoXn n| ≤ 2 ∧
      lengthTwoEtaN n ≤ lengthTwoXn n - (lengthTwoLowerOrder n : ℝ) ∧
      lengthTwoXn n - (lengthTwoUpperExcludedOrder n : ℝ) ≤ -lengthTwoEtaN n := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop 1,
    tendsto_lengthTwoEtaN_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_lengthTwoXn_div_log.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4))]
    with n hL1 hEta1 hCenter
  have hL0 : 0 < log2 (n : ℝ) := by linarith
  have hX := (lt_div_iff₀ hL0).mp hCenter
  have hEta0 : 0 ≤ lengthTwoEtaN n := by
    unfold lengthTwoEtaN
    positivity
  have hLo := Nat.floor_le (show 0 ≤ lengthTwoXn n - lengthTwoEtaN n by linarith)
  have hLo' := Nat.lt_floor_add_one (lengthTwoXn n - lengthTwoEtaN n)
  have hHi := Nat.floor_le (show 0 ≤ lengthTwoXn n + lengthTwoEtaN n by linarith)
  have hHi' := Nat.lt_floor_add_one (lengthTwoXn n + lengthTwoEtaN n)
  simp only [lengthTwoLowerOrder, lengthTwoUpperExcludedOrder, Nat.cast_add, Nat.cast_one]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

private theorem lengthTwo_windowScale_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a * (lengthTwoEtaN n * log2 (n : ℝ))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [eventually_lengthTwo_window_dominates 0 (B / a)] with n h
  simp only [zero_mul, zero_add] at h
  simpa only [mul_comm] using (div_le_iff₀ ha).mp h

private theorem eventually_lengthTwo_mainTerm_scale {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ lengthTwoEtaN n ∧ 3 * log2 (n : ℝ) ≤ (m n : ℝ) := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_gt_atTop 0,
    (lengthTwoCenteredOrder_tendsto hm).eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4))]
    with n hL0 hOrder
  exact ⟨by unfold lengthTwoEtaN; positivity, ((lt_div_iff₀ hL0).mp hOrder).le⟩

/-- The mean of reversing involutions diverges at the lower rounded order. -/
theorem lengthTwoMu_lowerOrder_tendsto :
    Tendsto (fun n : ℕ => lengthTwoMu n (lengthTwoLowerOrder n)) atTop atTop := by
  let m := lengthTwoLowerOrder
  have hm := eventually_lengthTwo_endpoint_orders.mono fun _ h => h.1
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 < Real.log 2 / 4 := by positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (lengthTwoMu n (m n))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (lengthTwo_windowScale_tendsto (show 0 < Real.log 2 / 2 by positivity))
    filter_upwards [eventually_lengthTwo_mainTerm_scale hm, eventually_lengthTwo_endpoint_orders,
      eventually_lengthTwo_centered_mean_errors hm ha] with n hSize hEnds hErr
    have hmGap : lengthTwoEtaN n ≤ lengthTwoXn n - (m n : ℝ) := hEnds.2.2.1
    have hMul : Real.log 2 * ((m n : ℝ) / 4 * lengthTwoEtaN n) ≤
        Real.log 2 * ((m n : ℝ) / 4 * (lengthTwoXn n - m n)) := by gcongr
    have hScale := mul_le_mul_of_nonneg_left hSize.2 (mul_nonneg hLn2.le hSize.1)
    nlinarith only [hMul, hScale, (abs_le.mp hErr.1).1]
  apply (Real.tendsto_exp_atTop.comp hLog).congr'
  filter_upwards [eventually_lengthTwoCenteredOrder_size hm] with n hn
  have hn1 := hn.2
  have hLe : m n ≤ n := by change lengthTwoLowerOrder n ≤ n; omega
  have hf : 0 < ((n.descFactorial (m n) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hLe
  exact Real.exp_log (by unfold lengthTwoMu; positivity)

/-- At the first upper excluded order both exact means vanish. -/
theorem lengthTwo_means_upperExcludedOrder_tendsto :
    Tendsto (fun n : ℕ => lengthTwoMu n (lengthTwoUpperExcludedOrder n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => lengthTwoNu n (lengthTwoUpperExcludedOrder n)) atTop (𝓝 0) := by
  let m := lengthTwoUpperExcludedOrder
  have hm := eventually_lengthTwo_endpoint_orders.mono fun _ h => h.2.1
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : 0 < Real.log 2 / 4 := by positivity
  have hLogs : ∀ᶠ n : ℕ in atTop,
      Real.log (lengthTwoMu n (m n)) ≤ -(Real.log 2 / 2 * (lengthTwoEtaN n * log2 (n : ℝ))) ∧
      Real.log (lengthTwoNu n (m n)) ≤ -(Real.log 2 / 2 * (lengthTwoEtaN n * log2 (n : ℝ))) := by
    filter_upwards [eventually_lengthTwo_mainTerm_scale hm, eventually_lengthTwo_endpoint_orders,
      eventually_lengthTwo_centered_mean_errors hm ha] with n hSize hEnds hErr
    have hGap : lengthTwoXn n - (m n : ℝ) ≤ -lengthTwoEtaN n := hEnds.2.2.2
    have hGapNu : lengthTwoXn n - 1 - (m n : ℝ) ≤ -lengthTwoEtaN n := by linarith
    have hMuMain : Real.log 2 * ((m n : ℝ) / 4 * (lengthTwoXn n - m n)) ≤
        Real.log 2 * ((m n : ℝ) / 4 * (-lengthTwoEtaN n)) := by gcongr
    have hNuMain : Real.log 2 * ((m n : ℝ) / 2 * (lengthTwoXn n - 1 - m n)) ≤
        Real.log 2 * ((m n : ℝ) / 2 * (-lengthTwoEtaN n)) := by gcongr
    have hc := mul_le_mul_of_nonneg_left hSize.2 (mul_nonneg hLn2.le hSize.1)
    have hz : 0 ≤ lengthTwoEtaN n * log2 (n : ℝ) := by
      by_cases hL : 0 ≤ log2 (n : ℝ)
      · exact mul_nonneg hSize.1 hL
      · unfold lengthTwoEtaN
        rw [div_mul_cancel₀ _ (ne_of_lt (lt_of_not_ge hL))]
        positivity
    have hp := mul_nonneg hLn2.le hz
    exact ⟨by nlinarith only [(abs_le.mp hErr.1).2, hMuMain, hc],
      by nlinarith only [(abs_le.mp hErr.2).2, hNuMain, hc, hp]⟩
  have hAtBot := tendsto_neg_atTop_atBot.comp
    (lengthTwo_windowScale_tendsto (show 0 < Real.log 2 / 2 by positivity))
  have hMu : Tendsto (fun n : ℕ => Real.log (lengthTwoMu n (m n))) atTop atBot :=
    tendsto_atBot_mono' _ (hLogs.mono fun _ h => h.1) hAtBot
  have hNu : Tendsto (fun n : ℕ => Real.log (lengthTwoNu n (m n))) atTop atBot :=
    tendsto_atBot_mono' _ (hLogs.mono fun _ h => h.2) hAtBot
  constructor
  · apply (Real.tendsto_exp_atBot.comp hMu).congr'
    filter_upwards [eventually_lengthTwoCenteredOrder_size hm] with n hn
    have hn1 := hn.2
    have hLe : m n ≤ n := by change lengthTwoUpperExcludedOrder n ≤ n; omega
    have hf : 0 < ((n.descFactorial (m n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hLe
    exact Real.exp_log (by unfold lengthTwoMu; positivity)
  · apply (Real.tendsto_exp_atBot.comp hNu).congr'
    filter_upwards [eventually_lengthTwoCenteredOrder_size hm] with n hn
    have hn1 := hn.2
    have hLe : 2 * m n ≤ n := by change 2 * lengthTwoUpperExcludedOrder n ≤ n; omega
    have hf : 0 < ((n.descFactorial (2 * m n) : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hLe
    exact Real.exp_log (by unfold lengthTwoNu; positivity)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
