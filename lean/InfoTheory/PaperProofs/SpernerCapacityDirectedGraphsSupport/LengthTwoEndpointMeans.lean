import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCenteredOrders

/-! The two mean estimates at the concentration endpoints. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem lengthTwoLog_tendsto :
    Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop

/-- Both logarithmic mean errors are smaller than every positive constant
multiple of the scale that separates the two concentration endpoints. -/
theorem eventually_lengthTwo_centered_mean_errors {m : ℕ → ℕ} {C a : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      |Real.log (lengthTwoMu n (m n)) - Real.log 2 * ((m n : ℝ) / 4 * (lengthTwoXn n - m n))| ≤
        a * (lengthTwoEtaN n * log2 (n : ℝ)) ∧
      |Real.log (lengthTwoNu n (m n)) - Real.log 2 * ((m n : ℝ) / 2 * (lengthTwoXn n - 1 - m n))| ≤
        a * (lengthTwoEtaN n * log2 (n : ℝ)) := by
  let c := 2 - 2 * log2 (4 / Real.exp 1)
  let B := 5 + Real.log 5 + 2 * |c| + 2 * |C| + Real.log 2
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLn2' : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith only [h]
  have hSquare : Tendsto (fun n : ℕ => log2 (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.logb 2 x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [hm, eventually_lengthTwoCenteredOrder_size hm,
    (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 5),
    lengthTwoLog_tendsto.eventually_ge_atTop 1,
    hSquare.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 200),
    eventually_lengthTwo_window_dominates (5 / a) (B / a)]
    with n hNear hSize hOrder hL hSq hWin
  let L := log2 (n : ℝ)
  let z := log2 L
  obtain ⟨hm2, hmN⟩ := hSize
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < L := by linarith
  have hm5 : (m n : ℝ) ≤ 5 * L := ((div_lt_iff₀ hL0).mp hOrder).le
  have hm8 : (m n : ℝ) ≤ 8 * L := by linarith
  have hZ : 0 ≤ z := div_nonneg (Real.log_nonneg hL) hLn2.le
  have hmLog : Real.log (m n : ℝ) ≤ Real.log 5 + z := by
    calc
      _ ≤ Real.log (5 * L) := Real.log_le_log (by exact_mod_cast (show 0 < m n by omega)) hm5
      _ = Real.log 5 + Real.log L := Real.log_mul (by norm_num) hL0.ne'
      _ ≤ _ := by
        have he : Real.log L = Real.log 2 * z := by unfold z log2; field_simp
        linarith only [he, mul_le_mul_of_nonneg_right hLn2' hZ]
  have hCenter : 4 * L - lengthTwoXn n = 2 * z - c := by
    unfold lengthTwoXn
    dsimp [z, L, c]
    ring
  have hGap : |4 * L - (m n : ℝ)| ≤ 2 * z + |c| + |C| := by
    calc
      _ ≤ |4 * L - lengthTwoXn n| + |lengthTwoXn n - (m n : ℝ)| := by
        rw [show 4 * L - (m n : ℝ) = (4 * L - lengthTwoXn n) + (lengthTwoXn n - (m n : ℝ)) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [hCenter, abs_sub_comm (lengthTwoXn n) (m n : ℝ)]
        have hb : |2 * z - c| ≤ 2 * z + |c| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * z)]
            using abs_add_le (2 * z) (-c)
        linarith only [hb, hNear, le_abs_self C]
  have hRem : 8 * (m n : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hn0).mpr
    have hb := (div_le_iff₀ hn0).mp hSq
    have hc : (m n : ℝ) ^ 2 ≤ (5 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm5 2
    nlinarith only [hb, hc]
  have hRemMu : 2 * (m n : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
    apply le_trans (div_le_div_of_nonneg_right ?_ hn0.le) hRem
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hWindow : 5 * z + B ≤ a * (lengthTwoEtaN n * L) := by
    rw [mul_comm a (lengthTwoEtaN n * L)]
    apply (div_le_iff₀ ha).mp
    rw [add_div]
    convert hWin using 1 <;> ring
  have hMu := lengthTwoMu_log_center_bound hm2 (show 2 * m n ≤ n by omega) hm8
  have hNu := lengthTwoNu_log_center_bound (show 1 ≤ m n by omega) hmN hm8
  dsimp only [B] at hWindow
  constructor <;>
    linarith only [hMu, hNu, hWindow, hZ, hRem, hRemMu, hmLog, hGap, abs_nonneg c, abs_nonneg C, hLn2]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
