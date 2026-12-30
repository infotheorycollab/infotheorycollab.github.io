import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoSmallOverlapRate

/-! The high-overlap, low-agreement terms have a uniform quadratic saving. -/

noncomputable section

open Filter
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A bound covering the two distinct cycle estimates in the middle range. -/
theorem eventually_lengthTwo_middleOverlap_term_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (b d : ℕ) (c : ℝ), b ≤ m n →
      (19 / 20 : ℝ) * (m n : ℝ) < b → (d : ℝ) ≤ (9 / 10 : ℝ) * (m n : ℝ) →
      c ≤ (b : ℝ) ^ 2 / 6 + (d : ℝ) ^ 2 / 12 →
      (((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ))) ^ b * (2 : ℝ) ^ c ≤
        (n : ℝ) ^ (-(b : ℝ) / 100) := by
  have hLn := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLn.eventually_ge_atTop 1,
    (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 401 / 100),
    eventually_lengthTwoCenteredOrder_size hm, eventually_lengthTwo_overlapBase_le hm]
    with n hn hL hmRatio hSize hSmall b d c hbm hOverlap hd hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < log2 (n : ℝ) := zero_lt_one.trans_le hL
  have hM := ((div_lt_iff₀ hL0).mp hmRatio).le
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hbL : (b : ℝ) ≤ (401 / 100 : ℝ) * log2 (n : ℝ) := (by exact_mod_cast hbm : (b : ℝ) ≤ m n).trans hM
  have hdB : (d : ℝ) ≤ (18 / 19 : ℝ) * (b : ℝ) := by linarith only [hOverlap, hd]
  have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hdB 2
  have hB2 := mul_le_mul_of_nonneg_left hbL hb
  have hExponent : c ≤ (97 / 100 : ℝ) * (b : ℝ) * log2 (n : ℝ) := by
    nlinarith only [hc, hb, sq_nonneg (b : ℝ), hd2, hB2]
  have hLogN : Real.log (n : ℝ) = log2 (n : ℝ) * Real.log 2 := by unfold log2; field_simp
  have hExp : (2 : ℝ) ^ c ≤ (n : ℝ) ^ ((97 / 100 : ℝ) * (b : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0, hLogN]
    exact Real.exp_le_exp.mpr (by
      have h' := mul_le_mul_of_nonneg_left hExponent (Real.log_pos one_lt_two).le
      nlinarith only [h'])
  have hFour : 4 * (m n : ℝ) ≤ n := by exact_mod_cast hSize.2
  have hBase0 : 0 ≤ (m n : ℝ) ^ 2 / ((n : ℝ) - (m n : ℝ)) :=
    div_nonneg (sq_nonneg _) (by linarith only [hFour, hn0])
  calc
    _ ≤ ((n : ℝ) ^ (-(49 / 50 : ℝ))) ^ b * (n : ℝ) ^ ((97 / 100 : ℝ) * (b : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ hBase0 hSmall b) hExp (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1
      ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
