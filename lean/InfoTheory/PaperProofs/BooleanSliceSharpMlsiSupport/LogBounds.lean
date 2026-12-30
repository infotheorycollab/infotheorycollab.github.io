import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational enclosures of logarithms of small integers, from the inverse hyperbolic tangent series. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Real

theorem log_series_bounds {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, ((a - 1) / (a + 1)) ^ (2 * i + 1) / (2 * i + 1) ≤ log a ∧
      log a ≤ 2 * (∑ i ∈ Finset.range n, ((a - 1) / (a + 1)) ^ (2 * i + 1) / (2 * i + 1) +
        ((a - 1) / (a + 1)) ^ (2 * n + 1) / (1 - ((a - 1) / (a + 1)) ^ 2)) := by
  have hp : 0 < a + 1 := by linarith
  have h0 : 0 ≤ (a - 1) / (a + 1) := div_nonneg (by linarith) hp.le
  have h1 : (a - 1) / (a + 1) < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (1 + (a - 1) / (a + 1)) / (1 - (a - 1) / (a + 1)) = a := by
    field_simp
    ring_nf
  have hl := sum_range_le_log_div h0 h1 n
  have hu := log_div_le_sum_range_add h0 h1 n
  rw [he] at hl hu
  constructor <;> linarith

theorem log_two_bounds : 0.6931471803 < log 2 ∧ log 2 < 0.6931471808 :=
  ⟨log_two_gt_d9, log_two_lt_d9⟩

theorem log_three_bounds : 1.0986122884 < log 3 ∧ log 3 < 1.0986122893 := by
  have h := log_series_bounds (a := 3 / 2) (by norm_num) 7
  rw [log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

theorem log_five_bounds : 1.6094379119 < log 5 ∧ log 5 < 1.6094379132 := by
  have h := log_series_bounds (a := 5 / 4) (by norm_num) 6
  rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

theorem log_seven_bounds : 1.9459101482 < log 7 ∧ log 7 < 1.9459101500 := by
  have h := log_series_bounds (a := 8 / 7) (by norm_num) 5
  rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

theorem log_thirteen_bounds : 2.5649493560 < log 13 ∧ log 13 < 2.5649493600 := by
  have h := log_series_bounds (a := 13 / 12) (by norm_num) 5
  rw [log_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2, h3.1, h3.2]

theorem log_fiftythree_bounds : 3.9702919115 < log 53 ∧ log 53 < 3.9702919180 := by
  have h := log_series_bounds (a := 54 / 53) (by norm_num) 4
  rw [log_div (by norm_num) (by norm_num), show (54 : ℝ) = 2 * 3 ^ 3 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2, h3.1, h3.2]

theorem log_sixtyseven_bounds : 4.2046926175 < log 67 ∧ log 67 < 4.2046926215 := by
  have h := log_series_bounds (a := 67 / 64) (by norm_num) 5
  rw [log_div (by norm_num) (by norm_num), show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

theorem log_twoeightythree_bounds : 5.6454468955 < log 283 ∧ log 283 < 5.6454469005 := by
  have h := log_series_bounds (a := 288 / 283) (by norm_num) 4
  rw [log_div (by norm_num) (by norm_num), show (288 : ℝ) = 2 ^ 5 * 3 ^ 2 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  constructor <;> linarith [h.1, h.2, h2.1, h2.2, h3.1, h3.2]

theorem exp_neg_two_bounds : 0.13533 < exp (-2) ∧ exp (-2) < 0.13534 := by
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have he : exp (-2) = (exp 1 ^ 2)⁻¹ := by rw [exp_neg, ← exp_nat_mul]; norm_num
  rw [he]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    calc exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
      _ < _ := by norm_num
  · rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    calc (0.13534 : ℝ)⁻¹ < 2.7182818283 ^ 2 := by norm_num
      _ < _ := by gcongr

theorem exp_neg_three_lower : 0.0497 < exp (-3) := by
  have h2 := exp_one_lt_d9
  have he : exp (-3) = (exp 1 ^ 3)⁻¹ := by rw [exp_neg, ← exp_nat_mul]; norm_num
  rw [he, lt_inv_comm₀ (by norm_num) (by positivity)]
  calc exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < _ := by norm_num

theorem exp_neg_four_lower : 0.0183 < exp (-4) := by
  have h2 := exp_one_lt_d9
  have he : exp (-4) = (exp 1 ^ 4)⁻¹ := by rw [exp_neg, ← exp_nat_mul]; norm_num
  rw [he, lt_inv_comm₀ (by norm_num) (by positivity)]
  calc exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
    _ < _ := by norm_num

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
