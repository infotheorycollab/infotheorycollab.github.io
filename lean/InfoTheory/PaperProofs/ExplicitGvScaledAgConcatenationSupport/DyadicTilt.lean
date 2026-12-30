import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.EntropyScale
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import Lean.Util.CollectAxioms

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- At small rates the positive entropy tilt is larger than one dyadic
rounding step, so rounding down cannot turn it into zero. -/
theorem lowRate_balance_gt_fourth_power {x b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hBalance : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4)) : x ^ 4 < b := by
  have hLog : (1 : ℝ) / 4 < Real.log 2 :=
    (by norm_num : (1 : ℝ) / 4 < 0.6931471803).trans Real.log_two_gt_d9
  have hbsq := pow_le_pow_left₀ hb0 hb1 2
  have hb4 := mul_le_mul_of_nonneg_right hbsq (sq_nonneg b)
  have hDeficit : balanceDeficit b ≤ b ^ 2 := by
    nlinarith only [(balanceDeficit_quadratic hb0 hb1).2, hb4, sq_nonneg b]
  have hx3 : x ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hx0.le hx1 3).trans (by norm_num)
  have hx4 : x ^ 4 ≤ x / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx3 hx0.le]
  by_contra! hSmall
  have hSquare := pow_le_pow_left₀ hb0 (hSmall.trans hx4) 2
  have hStrict := mul_lt_mul_of_pos_right hLog (sq_pos_of_pos hx0)
  have hTail : 0 ≤ Real.log 2 * x ^ 4 := by
    exact mul_nonneg (by linarith only [hLog]) (pow_nonneg hx0.le _)
  rw [hBalance] at hDeficit
  nlinarith only [hDeficit, hSquare, hStrict, hTail]

/-- A positive dyadic rounded tilt with logarithmically many binary digits. -/
theorem lowRate_dyadic_tilt {x b : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hb1 : b < 1)
    (hbLarge : x ^ 4 < b) :
    let bits := lowRateDimension 4 x
    ∃ numerator : ℕ, 0 < numerator ∧ numerator < 2 ^ bits ∧
      (bits : ℝ) < 4 * log2 (1 / x) + 2 ∧
      let s : ℚ := (numerator : ℚ) / (2 : ℚ) ^ bits
      0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 := by
  intro bits
  let Q := (2 : ℝ) ^ bits
  let numerator := ⌊b * Q⌋₊
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hb0 : 0 < b := (pow_pos hx0 4).trans hbLarge
  have hQBound : x ^ (-(4 : ℝ)) ≤ Q := (lowRateAlphabet_bounds (p := 4) (by norm_num) hx0 hx1).1
  have hStep := inv_anti₀ (Real.rpow_pos_of_pos hx0 (-(4 : ℝ))) hQBound
  rw [Real.rpow_neg hx0.le, inv_inv, show x ^ (4 : ℝ) = x ^ (4 : ℕ) from Real.rpow_natCast x 4] at hStep
  have hOne : (1 : ℝ) < b * Q := by
    apply (div_lt_iff₀ hQ).mp
    rw [one_div]
    exact hStep.trans_lt hbLarge
  have hNumerator : 0 < numerator := (Nat.one_le_floor_iff _).mpr hOne.le
  have hNumeratorLt : numerator < (2 : ℕ) ^ bits := by
    apply (Nat.floor_lt (mul_nonneg hb0.le hQ.le)).mpr
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left hQ hb1
  have hDigits : (bits : ℝ) < 4 * log2 (1 / x) + 2 :=
    (lowRateDimension_bounds (p := 4) (by norm_num) hx0 hx1).2
  refine ⟨numerator, hNumerator, hNumeratorLt, hDigits, ?_⟩
  intro s
  have hs : (s : ℝ) = (numerator : ℝ) / Q := by
    simp only [s, Q, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [hs]
  refine ⟨div_pos (by exact_mod_cast hNumerator) hQ, (div_le_iff₀ hQ).mpr (Nat.floor_le (by positivity)), ?_⟩
  have hRounded : b < (numerator : ℝ) / Q + Q⁻¹ := by
    rw [← one_div, ← add_div, lt_div_iff₀ hQ]
    exact Nat.lt_floor_add_one _
  exact hRounded.le.trans (add_le_add_right hStep _)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRate_balance_gt_fourth_power, ``lowRate_dyadic_tilt] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
