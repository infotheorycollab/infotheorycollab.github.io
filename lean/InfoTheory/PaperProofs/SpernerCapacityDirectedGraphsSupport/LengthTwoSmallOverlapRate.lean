import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCenteredOrders
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The uniform geometric bound in the small-overlap regime. -/

noncomputable section

open Filter
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem smallOverlap_exponentialTerm_le {n m b : ℕ} (hn : 1 < n)
    (hm : (m : ℝ) ≤ (401 / 100 : ℝ) * log2 (n : ℝ)) (hb : (b : ℝ) ≤ (19 / 20 : ℝ) * (m : ℝ)) :
    (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4) ≤ (n : ℝ) ^ ((191 / 200 : ℝ) * (b : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL0 : 0 ≤ log2 (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn.le)) hLn2.le
  have hbB : (b : ℝ) / 4 ≤ (191 / 200 : ℝ) * log2 (n : ℝ) := by linarith only [hb, hm, hL0]
  have hLogN : Real.log (n : ℝ) = log2 (n : ℝ) * Real.log 2 := by unfold log2; field_simp
  have hProd := mul_le_mul_of_nonneg_right hbB (mul_nonneg (Nat.cast_nonneg b) hLn2.le)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn0, hLogN]
  exact Real.exp_le_exp.mpr (by nlinarith only [hProd])

/-- The binomial-overlap base is small uniformly at every centered order. -/
theorem eventually_lengthTwo_overlapBase_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      ((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ)) ≤ (n : ℝ) ^ (-(49 / 50 : ℝ)) := by
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLn := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 50)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLn.eventually_ge_atTop 1,
    eventually_lengthTwoCenteredOrder_size hm,
    (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 401 / 100),
    hLog.bound (show 0 < Real.log 2 ^ (2 : ℕ) / 50 by positivity)]
    with n hn hL hSize hmRatio hLogSquare
  have hn1 : 1 < n := by omega
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn1
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hmBound : (m n : ℝ) ≤ (401 / 100 : ℝ) * log2 (n : ℝ) :=
    ((div_lt_iff₀ (zero_lt_one.trans_le hL)).mp hmRatio).le
  have hm5 : (m n : ℝ) ≤ 5 * log2 (n : ℝ) := by linarith
  have hS : Real.log (n : ℝ) ^ (2 : ℕ) ≤ (Real.log 2 ^ (2 : ℕ) / 50) * (n : ℝ) ^ (1 / 50 : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ ≤ (Real.log 2 ^ (2 : ℕ) / 50) * ‖(n : ℝ) ^ (1 / 50 : ℝ)‖ at hLogSquare
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hLogSquare
    exact hLogSquare
  have hSq : (m n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 50 : ℝ) / 2 := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hm5 2
    have he : (5 * log2 (n : ℝ)) ^ (2 : ℕ) = 25 * Real.log (n : ℝ) ^ (2 : ℕ) / Real.log 2 ^ (2 : ℕ) := by
      unfold log2
      rw [mul_pow, div_pow]
      ring
    rw [he] at hh
    apply hh.trans
    apply (div_le_iff₀ (pow_pos hLn2 2)).mpr
    nlinarith only [hS]
  have hFour : 4 * (m n : ℝ) ≤ n := by exact_mod_cast hSize.2
  have hDen : 0 < (n : ℝ) - (m n : ℝ) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (1 / 50 : ℝ) / 2) / ((n : ℝ) / 2) :=
      div_le_div₀ (by positivity) hSq (by positivity) (by linarith)
    _ = (n : ℝ) ^ (1 / 50 : ℝ) / (n : ℝ) := by field_simp [hn0.ne']
    _ = _ := by rw [show -(49 / 50 : ℝ) = 1 / 50 - 1 by norm_num, Real.rpow_sub hn0, Real.rpow_one]

/-- For the centered orders, the combined entropy savings of the small
 overlap range are bounded by `n^(-b/40)` uniformly over its integer overlaps. -/
theorem eventually_lengthTwo_smallOverlap_term_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (b : ℝ) ≤ (19 / 20 : ℝ) * (m n : ℝ) →
      (((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ))) ^ b * (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4) ≤
        (n : ℝ) ^ (-(b : ℝ) / 40) := by
  have hLn := (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLn.eventually_ge_atTop 1,
    (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 401 / 100),
    eventually_lengthTwoCenteredOrder_size hm, eventually_lengthTwo_overlapBase_le hm]
    with n hn hL hmRatio hSize hSmall b hb
  have hn1 : 1 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmBound : (m n : ℝ) ≤ (401 / 100 : ℝ) * log2 (n : ℝ) :=
    ((div_lt_iff₀ (zero_lt_one.trans_le hL)).mp hmRatio).le
  have hFour : 4 * (m n : ℝ) ≤ n := by exact_mod_cast hSize.2
  have hBase0 : 0 ≤ (m n : ℝ) ^ 2 / ((n : ℝ) - (m n : ℝ)) :=
    div_nonneg (sq_nonneg _) (by linarith only [hFour, hn0])
  calc
    _ ≤ ((n : ℝ) ^ (-(49 / 50 : ℝ))) ^ b * (n : ℝ) ^ ((191 / 200 : ℝ) * (b : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ hBase0 hSmall b)
        (smallOverlap_exponentialTerm_le hn1 hmBound hb) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
      congr 1
      ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
