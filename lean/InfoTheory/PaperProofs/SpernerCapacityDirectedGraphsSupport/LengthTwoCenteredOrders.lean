import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoWindows

/-! Size conditions for orders in a bounded neighborhood of the threshold. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem lengthTwoLog_tendsto :
    Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop

/-- Every order within bounded distance of the center is asymptotic to
four times the base-two logarithm of the tournament order. -/
theorem lengthTwoCenteredOrder_tendsto {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    Tendsto (fun n : ℕ => (m n : ℝ) / log2 (n : ℝ)) atTop (𝓝 4) := by
  let err (n : ℕ) := ((m n : ℝ) - lengthTwoXn n) / log2 (n : ℝ)
  let bound (n : ℕ) := C * (log2 (n : ℝ))⁻¹
  have hBound : ∀ᶠ n in atTop, |err n| ≤ bound n := by
    filter_upwards [hm, lengthTwoLog_tendsto.eventually_gt_atTop 0] with n hnm hL
    dsimp [err, bound]
    rw [abs_div, abs_of_pos hL, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hnm hL.le
  have hB : Tendsto bound atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp lengthTwoLog_tendsto).const_mul C
  have hBneg : Tendsto (fun n => -bound n) atTop (𝓝 0) := by simpa using hB.neg
  have hErr : Tendsto err atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hBneg hB
      (hBound.mono fun _ h => (abs_le.mp h).1) (hBound.mono fun _ h => (abs_le.mp h).2)
  have h := tendsto_lengthTwoXn_div_log.add hErr
  rw [add_zero] at h
  apply h.congr
  intro n
  dsimp [err]
  rw [← add_div]
  congr 1
  ring

/-- Such orders eventually satisfy the small-size hypotheses of both
finite falling-factorial estimates. -/
theorem eventually_lengthTwoCenteredOrder_size {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n in atTop, 2 ≤ m n ∧ 4 * m n ≤ n := by
  have hOrder := lengthTwoCenteredOrder_tendsto hm
  have hLn : Tendsto (fun n : ℕ => log2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [hOrder.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4)),
    hOrder.eventually_lt_const (by norm_num : (4 : ℝ) < 5),
    lengthTwoLog_tendsto.eventually_ge_atTop 1,
    hLn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 20),
    eventually_gt_atTop (0 : ℕ)] with n hLower hUpper hL hnR hn0
  have hL0 : 0 < log2 (n : ℝ) := by linarith
  have hn0' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hFirst : 3 * log2 (n : ℝ) < (m n : ℝ) := (lt_div_iff₀ hL0).1 hLower
  have hLast : (m n : ℝ) < 5 * log2 (n : ℝ) := (div_lt_iff₀ hL0).1 hUpper
  have hOn : log2 (n : ℝ) < (1 / 20 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn0').1 hnR
  constructor
  · exact_mod_cast (show (2 : ℝ) ≤ (m n : ℝ) by linarith)
  · exact_mod_cast (show 4 * (m n : ℝ) ≤ (n : ℝ) by linarith)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
