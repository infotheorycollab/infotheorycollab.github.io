import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCenteredOrders

/-! Uniform estimates within the shrinking length-two window. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem lengthTwoLog_window_tendsto :
    Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop

/-- The size and falling-factorial error bounds hold uniformly over pairs
in the shrinking window, including when some orders admit no such pair. -/
theorem eventually_lengthTwoWindow_size :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      2 ≤ m ∧ 2 * m ≤ n ∧ (m : ℝ) ≤ 6 * log2 (n : ℝ) ∧
        2 * (m : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
  have hRatio (k : ℕ) : Tendsto (fun n : ℕ => log2 (n : ℝ) ^ k / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.logb 2 x ^ k / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 k one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), lengthTwoLog_window_tendsto.eventually_ge_atTop 2,
    tendsto_lengthTwoXn_div_log.eventually_lt_const (by norm_num : (4 : ℝ) < 5),
    tendsto_lengthTwoXn_div_log.eventually (eventually_gt_nhds (by norm_num : (3 : ℝ) < 4)),
    tendsto_lengthTwoEtaN_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hRatio 1).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 12),
    (hRatio 2).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 72)]
    with n hn hL hUpper hLower hEta hSize hSquare m hm
  let L := log2 (n : ℝ)
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hXU : lengthTwoXn n < 5 * L := (div_lt_iff₀ hL0).mp hUpper
  have hXL : 3 * L < lengthTwoXn n := (lt_div_iff₀ hL0).mp hLower
  obtain ⟨hmL, hmU⟩ := abs_le.mp hm
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith)
  have hm6 : (m : ℝ) ≤ 6 * L := by linarith
  have hmN : 2 * m ≤ n := by
    have hb : L ≤ (1 / 12 : ℝ) * n := (div_le_iff₀ hn0).mp (by simpa only [pow_one] using hSize)
    exact_mod_cast (show 2 * (m : ℝ) ≤ n by linarith)
  refine ⟨hm2, hmN, hm6, (div_le_iff₀ hn0).mpr ?_⟩
  have hs : (m : ℝ) ^ 2 ≤ (6 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm6 2
  have hb : L ^ 2 ≤ (1 / 72 : ℝ) * n := (div_le_iff₀ hn0).mp hSquare
  simp only [one_mul]
  nlinarith only [hs, hb]


/-- The involution mean grows more slowly than every positive power
of the order, uniformly over integer pairs in the printed window. -/
theorem eventually_lengthTwoMu_le_rpow_of_window {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      lengthTwoMu n m ≤ (n : ℝ) ^ ε := by
  let c := 2 - 2 * log2 (4 / Real.exp 1)
  let B := 4 + |c| + Real.log 6 + Real.log 2 / 4
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLn2' : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith only [h]
  filter_upwards [eventually_ge_atTop (2 : ℕ), lengthTwoLog_window_tendsto.eventually_ge_atTop 2,
    tendsto_lengthTwoEtaN_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    tendsto_lengthTwoEtaN_zero.eventually_le_const (show 0 < ε * Real.log 2 / 3 by positivity),
    eventually_lengthTwo_window_dominates 3 B, eventually_lengthTwoWindow_size]
    with n hn hL hEta hTiny hWindow hSize m hm
  let L := log2 (n : ℝ)
  let η := lengthTwoEtaN n
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hm2, hmN, hm6, hmRem⟩ := hSize m hm
  have hm8 : (m : ℝ) ≤ 8 * L := by linarith
  have hIter : 0 ≤ log2 L := div_nonneg (Real.log_nonneg (by linarith)) hLn2.le
  have hmLog : Real.log (m : ℝ) ≤ Real.log 6 + log2 L := by
    calc
      _ ≤ Real.log (6 * L) := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) hm6
      _ = Real.log 6 + Real.log L := Real.log_mul (by norm_num) hL0.ne'
      _ ≤ _ := by
        have h : Real.log L = Real.log 2 * log2 L := by unfold log2; field_simp
        linarith only [h, mul_le_mul_of_nonneg_right hLn2' hIter]
  have hCenter : 4 * L - lengthTwoXn n = 2 * log2 L - c := by
    unfold lengthTwoXn
    dsimp [L, c]
    ring
  have hGap : |4 * L - (m : ℝ)| ≤ 2 * log2 L + |c| + 1 := by
    calc
      _ ≤ |4 * L - lengthTwoXn n| + |lengthTwoXn n - (m : ℝ)| := by
        rw [show 4 * L - (m : ℝ) = (4 * L - lengthTwoXn n) + (lengthTwoXn n - (m : ℝ)) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by
        rw [hCenter, abs_sub_comm (lengthTwoXn n) (m : ℝ)]
        have h : |2 * log2 L - c| ≤ 2 * log2 L + |c| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * log2 L)]
            using abs_add_le (2 * log2 L) (-c)
        linarith only [h, hm, hEta]
  have hMain : Real.log 2 * ((m : ℝ) / 4 * (lengthTwoXn n - (m : ℝ))) ≤ 2 * L * η := by
    have hEta0 : 0 ≤ η := (abs_nonneg _).trans hm
    have hs : (m : ℝ) / 4 * (lengthTwoXn n - (m : ℝ)) ≤ ((m : ℝ) / 4) * η :=
      mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hm).1]) (by positivity)
    have hM : (m : ℝ) / 4 * η ≤ 2 * L * η :=
      mul_le_mul_of_nonneg_right (by linarith only [hm8]) hEta0
    exact (mul_le_mul_of_nonneg_left (hs.trans hM) hLn2.le).trans
      (by simpa using mul_le_mul_of_nonneg_right hLn2' (show 0 ≤ 2 * L * η by positivity))
  have hErr := (abs_le.mp (lengthTwoMu_log_center_bound hm2 hmN hm8)).2
  have hSum : Real.log (lengthTwoMu n m) ≤ 3 * L * η := by
    have hh : 3 * log2 L + B ≤ η * L := hWindow
    dsimp [B] at hh
    nlinarith only [hErr, hMain, hmRem, hmLog, hGap, hh]
  have hLogN : Real.log (n : ℝ) = Real.log 2 * L := by unfold L log2; field_simp
  have hMu : 0 < lengthTwoMu n m := by
    have hd : 0 < ((n.descFactorial m : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m ≤ n)
    unfold lengthTwoMu
    positivity
  rw [Real.rpow_def_of_pos hn0, ← Real.exp_log hMu]
  apply Real.exp_le_exp.mpr
  rw [hLogN]
  have h := mul_le_mul_of_nonneg_left hTiny (show 0 ≤ L by linarith)
  change L * η ≤ _ at h
  nlinarith only [hSum, h]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
