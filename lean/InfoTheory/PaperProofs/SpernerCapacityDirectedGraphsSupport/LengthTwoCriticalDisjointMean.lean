import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoConcentrationAssembly
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoEndpointMeans

/-! The disjoint-pair mean has already fallen below a reciprocal power
when the involution mean is in its critical window. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem eventually_lengthTwo_upperOrder_centered :
    ∀ᶠ n : ℕ in atTop, |(lengthTwoUpperOrder n : ℝ) - lengthTwoXn n| ≤ 2 := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop 1,
    tendsto_lengthTwoEtaN_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_lengthTwoXn_div_log.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4))]
    with n hL hη hRatio
  have hX := (lt_div_iff₀ (by linarith : 0 < log2 (n : ℝ))).mp hRatio
  have hη0 : 0 ≤ lengthTwoEtaN n := by unfold lengthTwoEtaN; positivity
  have h₁ := Nat.floor_le (show 0 ≤ lengthTwoXn n + lengthTwoEtaN n by linarith)
  have h₂ := Nat.lt_floor_add_one (lengthTwoXn n + lengthTwoEtaN n)
  exact abs_le.mpr ⟨by unfold lengthTwoUpperOrder; linarith, by unfold lengthTwoUpperOrder; linarith⟩

/-- Uniformly in the printed shrinking window, the disjoint-projection
mean is at most `1/n` for all sufficiently large `n`. -/
theorem eventually_lengthTwoNu_le_inv_of_window :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      lengthTwoNu n m ≤ (n : ℝ)⁻¹ := by
  let m := lengthTwoUpperOrder
  have hNear := eventually_lengthTwo_upperOrder_centered
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_critical_eq_upper, hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ), eventually_lengthTwoCenteredOrder_size hNear,
    tendsto_lengthTwoEtaN_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    (lengthTwoCenteredOrder_tendsto hNear).eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4)),
    eventually_lengthTwo_centered_mean_errors hNear (show 0 < Real.log 2 / 4 by positivity)]
    with n hEq hL hn hSize hη hRatio hErr k hk
  have hkm : k = m n := hEq k hk
  subst k
  let L := log2 (n : ℝ)
  have hL0 : 0 < L := by linarith
  have hM : 3 * L ≤ (m n : ℝ) := ((lt_div_iff₀ hL0).mp hRatio).le
  have hShift : lengthTwoXn n - 1 - (m n : ℝ) ≤ -(3 / 4 : ℝ) := by
    linarith only [(abs_le.mp hk).1, hη]
  have hMain : (m n : ℝ) / 2 * (lengthTwoXn n - 1 - (m n : ℝ)) ≤ -(9 / 8 : ℝ) * L := by
    have h₁ := mul_le_mul_of_nonneg_left hShift (show 0 ≤ (m n : ℝ) / 2 by positivity)
    linarith only [h₁, hM]
  have hErrScale := mul_le_mul_of_nonneg_right hη hL0.le
  have hLogN : Real.log (n : ℝ) = Real.log 2 * L := by unfold L log2; field_simp
  have hNuLog : Real.log (lengthTwoNu n (m n)) ≤ -Real.log (n : ℝ) := by
    rw [hLogN]
    have h₁ := mul_le_mul_of_nonneg_left hMain hLn2.le
    have h₂ := mul_le_mul_of_nonneg_left hErrScale (show 0 ≤ Real.log 2 / 4 by positivity)
    have h₃ := mul_nonneg hLn2.le hL0.le
    nlinarith only [(abs_le.mp hErr.2).2, h₁, h₂, h₃]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hSize' : 4 * m n ≤ n := hSize.2
  have hFall : 0 < (n.descFactorial (2 * m n) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show 2 * m n ≤ n by omega)
  have hNu : 0 < lengthTwoNu n (m n) := by unfold lengthTwoNu; positivity
  calc
    _ = Real.exp (Real.log (lengthTwoNu n (m n))) := (Real.exp_log hNu).symm
    _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr hNuLog
    _ = _ := by rw [Real.exp_neg, Real.exp_log hn0]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
