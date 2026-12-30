import Mathlib
import InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate

/-!
# Binomial bounds in cross-entropy form (for Lemma 3)

For `0 < s < 1` and `j ≤ n`:
* `log_choose_le`: `ln C(n,j) ≤ -j ln s - (n-j) ln(1-s)` (one term of `(s + (1-s))^n`);
* `log_choose_ge`: `ln C(n,j) ≥ -j ln s - (n-j) ln(1-s) - (j - ns)²/(n s (1-s)) - ln(n+1)`
  (the entropy lower bound plus the `χ²` bound on the divergence).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

lemma binEntropy_eq' (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  ring

lemma choose_term_le_one {n j : ℕ} (hj : j ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (n.choose j : ℝ) * (s ^ j * (1 - s) ^ (n - j)) ≤ 1 := by
  have hsum := add_pow s (1 - s) n
  rw [show s + (1 - s) = 1 by ring, one_pow] at hsum
  have := Finset.single_le_sum (s := Finset.range (n + 1))
    (f := fun m => s ^ m * (1 - s) ^ (n - m) * (n.choose m : ℝ))
    (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg (by linarith) _))
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [← hsum] at this
  linarith

lemma log_choose_le {n j : ℕ} (hj : j ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.log (n.choose j) ≤ -((j : ℝ) * Real.log s) - ((n : ℝ) - j) * Real.log (1 - s) := by
  have hc : (0 : ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h1s : 0 < 1 - s := by linarith
  have hpos : 0 < s ^ j * (1 - s) ^ (n - j) := by positivity
  have := Real.log_le_log (by positivity) (choose_term_le_one hj hs0 hs1)
  rw [Real.log_one, Real.log_mul hc.ne' hpos.ne', Real.log_mul (pow_pos hs0 _).ne'
    (pow_pos h1s _).ne', Real.log_pow, Real.log_pow, Nat.cast_sub hj] at this
  linarith

/-- `-a ln a ≥ -a ln b - a²/b + a` for `a ≥ 0`, `b > 0`. -/
lemma negMulLog_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    -a * Real.log b - a ^ 2 / b + a ≤ -(a * Real.log a) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb)
  rw [Real.log_div ha'.ne' hb.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha
  have : a * (a / b - 1) = a ^ 2 / b - a := by field_simp
  nlinarith

lemma log_choose_ge {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    -((j : ℝ) * Real.log s) - ((n : ℝ) - j) * Real.log (1 - s) -
      ((j : ℝ) - n * s) ^ 2 / (n * (s * (1 - s))) - Real.log ((n : ℝ) + 1) ≤
      Real.log (n.choose j) := by
  have h := InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate.log_choose_ge_binEntropy
    (K := n) (r := j) hn hj
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1s : 0 < 1 - s := by linarith
  set p : ℝ := (j : ℝ) / n
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    have : p ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr hj)
    linarith
  have hjp : (j : ℝ) = n * p := by simp only [p]; field_simp
  have hent : Real.binEntropy p = -(p * Real.log p) - ((1 - p) * Real.log (1 - p)) :=
    binEntropy_eq' p
  have e1 := negMulLog_ge hp0 hs0
  have e2 := negMulLog_ge hp1 h1s
  have hchi : p ^ 2 / s + (1 - p) ^ 2 / (1 - s) - 1 = (p - s) ^ 2 / (s * (1 - s)) := by
    field_simp; ring
  have hlow : -p * Real.log s - (1 - p) * Real.log (1 - s) - (p - s) ^ 2 / (s * (1 - s)) ≤
      Real.binEntropy p := by
    rw [hent]; linarith
  have hlow' := mul_le_mul_of_nonneg_left hlow hn'.le
  have hsq : ((j : ℝ) - n * s) ^ 2 / (n * (s * (1 - s))) = n * ((p - s) ^ 2 / (s * (1 - s))) := by
    rw [hjp]; field_simp
  rw [hsq]
  have : -((j : ℝ) * Real.log s) - ((n : ℝ) - j) * Real.log (1 - s) - n * ((p - s) ^ 2 / (s * (1 - s)))
      = n * (-p * Real.log s - (1 - p) * Real.log (1 - s) - (p - s) ^ 2 / (s * (1 - s))) := by
    rw [hjp]; ring
  rw [this]
  linarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability
