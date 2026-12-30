import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoThresholdLog

/-! Asymptotic scales used by the length-two concentration window. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem tendsto_lengthTwoLog_atTop :
    Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop

private theorem tendsto_lengthTwoLog_power_div (k : ℕ) :
    Tendsto (fun n : ℕ => log2 (log2 (n : ℝ)) ^ k / log2 (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.logb 2 x ^ k / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 k one_ne_zero
  exact h.comp tendsto_lengthTwoLog_atTop

/-- The printed window shrinks to zero. -/
theorem tendsto_lengthTwoEtaN_zero : Tendsto lengthTwoEtaN atTop (𝓝 0) :=
  tendsto_lengthTwoLog_power_div 2

/-- The printed threshold is asymptotic to four times the base-two logarithm. -/
theorem tendsto_lengthTwoXn_div_log :
    Tendsto (fun n : ℕ => lengthTwoXn n / log2 (n : ℝ)) atTop (𝓝 4) := by
  let c := 2 - 2 * log2 (4 / Real.exp 1)
  have hlog := (tendsto_lengthTwoLog_power_div 1).const_mul 2
  have hc := (tendsto_inv_atTop_zero.comp tendsto_lengthTwoLog_atTop).const_mul c
  have h : Tendsto (fun n : ℕ =>
      4 - 2 * (log2 (log2 (n : ℝ)) / log2 (n : ℝ)) + c * (log2 (n : ℝ))⁻¹) atTop (𝓝 4) := by
    simpa only [pow_one, mul_zero, sub_zero, add_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := (4 : ℝ))).sub hlog).add hc
  apply h.congr'
  filter_upwards [tendsto_lengthTwoLog_atTop.eventually_gt_atTop 0] with n hn
  unfold lengthTwoXn
  dsimp [c]
  field_simp [hn.ne'] <;> ring

/-- The logarithmic scale times the width dominates every affine function
of the iterated logarithm. -/
theorem eventually_lengthTwo_window_dominates (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      A * log2 (log2 (n : ℝ)) + B ≤ lengthTwoEtaN n * log2 (n : ℝ) := by
  have h := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_lengthTwoLog_atTop
  filter_upwards [h.eventually_ge_atTop (|A| + |B| + 1),
    tendsto_lengthTwoLog_atTop.eventually_gt_atTop 0] with n hz hn
  let z := log2 (log2 (n : ℝ))
  have hz' : |A| + |B| + 1 ≤ z := hz
  have h1 : 1 ≤ z := by linarith [abs_nonneg A, abs_nonneg B]
  have hzA : 0 ≤ z - A := by linarith [le_abs_self A, abs_nonneg B]
  have hzB : B ≤ z - A := by linarith [le_abs_self A, le_abs_self B]
  calc
    _ ≤ A * z + (z - A) := by
      change A * z + B ≤ A * z + (z - A)
      linarith only [hzB]
    _ ≤ A * z + (z - A) * z := by
      have hMul := mul_le_mul_of_nonneg_left h1 hzA
      rw [mul_one] at hMul
      linarith only [hMul]
    _ = z ^ 2 := by ring
    _ = _ := by
      unfold lengthTwoEtaN
      exact (div_mul_cancel₀ _ hn.ne').symm

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
