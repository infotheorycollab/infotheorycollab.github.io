import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalBisection
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem balanceScale_bounds {x b : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 32)
    (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4)) : x / 2 ≤ b ∧ b ≤ 2 * x := by
  have hLo : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hHi : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hQ := balanceDeficit_quadratic hb0.le hb1
  have hb4 : b ^ 4 ≤ b ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0.le hb1 2) (sq_nonneg b)
    nlinarith only [h]
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    have hx2 := pow_le_one₀ (n := 2) hx0.le (hx1.trans (by norm_num : (1 / 32 : ℝ) ≤ 1))
    nlinarith only [mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)]
  have hDeficitLo : x ^ 2 / 4 ≤ balanceDeficit b := by
    rw [hDeficit]
    nlinarith only [mul_le_mul_of_nonneg_right hLo (sq_nonneg x),
      mul_nonneg (by linarith only [hLo] : 0 ≤ Real.log 2) (pow_nonneg hx0.le 4)]
  have hDeficitHi : balanceDeficit b ≤ 2 * x ^ 2 := by
    rw [hDeficit]
    nlinarith only [mul_le_mul_of_nonneg_right hHi (add_nonneg (sq_nonneg x) (pow_nonneg hx0.le 4)), hx4]
  refine ⟨(sq_le_sq₀ (by positivity) hb0.le).mp ?_, (sq_le_sq₀ hb0.le (by positivity)).mp ?_⟩
  · nlinarith only [hDeficitLo, hQ.2, hb4, sq_nonneg b]
  · nlinarith only [hDeficitHi, hQ.1]

private theorem balanceDeficitUpper_below_target {x b target : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 32) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4))
    (hGap : balanceDeficit b - target ≤ 2 * x ^ 6) :
    let test := b - x ^ 4 / 2
    0 ≤ test ∧ balanceDeficitUpper test < target := by
  intro test
  obtain ⟨hSmall, hBig⟩ := balanceScale_bounds hx0 hx1 hb0 hb1 hDeficit
  have hX3 : x ^ 3 ≤ 1 / 32768 := (pow_le_pow_left₀ hx0.le hx1 3).trans_eq (by norm_num)
  have hX4 : x ^ 4 ≤ x / 32768 := by
    nlinarith only [mul_le_mul_of_nonneg_left hX3 hx0.le]
  have hTest0 : 0 ≤ test := by dsimp only [test]; linarith only [hSmall, hX4, hx0]
  have hTestB : test ≤ b := sub_le_self _ (by positivity)
  have hGain : x ^ 5 / 8 ≤ balanceDeficitPolynomial b - balanceDeficitPolynomial test := by
    have hGain2 : x ^ 5 / 8 ≤ (b ^ 2 - test ^ 2) / 2 := by
      have h := mul_le_mul_of_nonneg_right (show x / 2 ≤ b + test by linarith only [hSmall, hTest0])
        (show 0 ≤ x ^ 4 / 2 by positivity)
      dsimp only [test] at h ⊢
      nlinarith only [h]
    have h4 := pow_le_pow_left₀ hTest0 hTestB 4
    have h6 := pow_le_pow_left₀ hTest0 hTestB 6
    dsimp only [balanceDeficitPolynomial]
    linarith only [hGain2, h4, h6]
  have hRemainder : test ^ 8 / 6 ≤ x ^ 6 := by
    have h8 := pow_le_pow_left₀ hTest0 (hTestB.trans hBig) 8
    have hx2 := pow_le_pow_left₀ hx0.le hx1 2
    have h := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hx0.le 6)
    nlinarith only [h8, h, pow_nonneg hx0.le 6]
  have hMargin : 3 * x ^ 6 < x ^ 5 / 8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hx1 (pow_nonneg hx0.le 5), pow_pos hx0 5]
  have hD := (balanceDeficitPolynomial_bounds hb0.le hb1).1
  refine ⟨hTest0, ?_⟩
  dsimp only [balanceDeficitUpper]
  linarith only [hD, hGap, hGain, hRemainder, hMargin]

set_option maxHeartbeats 1000000 in
/-- The executable tilt is at most `x⁴` below the true entropy tilt. -/
theorem lowRateBisectedTilt_spec {x : ℚ} {b : ℝ} {steps : ℕ}
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1 / 32) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * ((x : ℝ) ^ 2 + (x : ℝ) ^ 4))
    (hPrecision : ((2 : ℝ) ^ steps)⁻¹ ≤ (x : ℝ) ^ 4) :
    let s := (lowRateBisectedTilt x steps steps).1
    0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + (x : ℝ) ^ 4 := by
  let y : ℝ := x
  have hY : y ^ 4 ≤ y ^ 2 := by
    have h := pow_le_one₀ (n := 2) hx0.le (hx1.trans (by norm_num : (1 / 32 : ℝ) ≤ 1))
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  obtain ⟨hSmall, hBig⟩ := balanceScale_bounds hx0 hx1 hb0 hb1 hDeficit
  let targetRat := logTwoPartial steps * (x ^ 2 + x ^ 4)
  let target : ℝ := targetRat
  have hTarget : target = (logTwoPartial steps : ℝ) * (y ^ 2 + y ^ 4) := by simp [target, targetRat, y]
  have hLog := logTwoPartial_bounds steps
  have hSeries : (1 / 3 : ℝ) ^ (2 * steps) ≤ ((2 : ℝ) ^ steps)⁻¹ := by
    rw [pow_mul, ← inv_pow]
    apply pow_le_pow_left₀ <;> norm_num
  have hTargetHi : target ≤ balanceDeficit b := by
    rw [hTarget, hDeficit]
    exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hLog.1) (by positivity)
  have hGap : balanceDeficit b - target ≤ 2 * y ^ 6 := by
    rw [hTarget, hDeficit, ← sub_mul]
    have hStep := mul_le_mul_of_nonneg_right (hLog.2.trans (hSeries.trans hPrecision))
      (show 0 ≤ y ^ 2 + y ^ 4 by positivity)
    nlinarith only [hStep, mul_le_mul_of_nonneg_left hY (pow_nonneg hx0.le 4)]
  have hLogLo : 0 ≤ logTwoPartial steps := by
    unfold logTwoPartial
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  have hxRat : 0 < x := by exact_mod_cast hx0
  have hStartLo : balanceDeficitUpper (0 : ℚ) ≤ targetRat := by
    norm_num [balanceDeficitUpper, balanceDeficitPolynomial]
    exact mul_nonneg hLogLo (by positivity)
  have hCast (v : ℚ) : ((balanceDeficitUpper (R := ℚ) v : ℚ) : ℝ) =
      balanceDeficitUpper (v : ℝ) := by
    simp [balanceDeficitUpper, balanceDeficitPolynomial]
  have hUpperB : balanceDeficit b ≤ balanceDeficitUpper b :=
    (balanceDeficitPolynomial_bounds hb0.le hb1).2
  have hStartHi : targetRat < balanceDeficitUpper (1 / 2 : ℚ) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [hCast (1 / 2 : ℚ), Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    change target < balanceDeficitUpper (1 / 2 : ℝ)
    have hbb : b ≤ 1 / 16 := by linarith only [hBig, hx1]
    exact (hTargetHi.trans hUpperB).trans_lt
      (balanceDeficitUpper_strictMonoOn hb0.le (by norm_num) (hbb.trans_lt (by norm_num)))
  let interval := lowRateBisectedTilt x steps steps
  obtain ⟨hLeft, hOrder, _, hLow, hHigh, hWidth⟩ :=
    rationalBisect_spec balanceDeficitUpper targetRat steps (by norm_num : (0 : ℚ) ≤ 1 / 2) hStartLo hStartHi
  change 0 ≤ interval.1 at hLeft
  change interval.1 ≤ interval.2 at hOrder
  change balanceDeficitUpper interval.1 ≤ targetRat at hLow
  change targetRat < balanceDeficitUpper interval.2 at hHigh
  change interval.2 - interval.1 = (1 / 2 - 0) / (2 : ℚ) ^ steps at hWidth
  have hL : 0 ≤ (interval.1 : ℝ) := by exact_mod_cast hLeft
  have hHi0 : 0 ≤ (interval.2 : ℝ) := hL.trans (by exact_mod_cast hOrder)
  have hLowR : balanceDeficitUpper (interval.1 : ℝ) ≤ target :=
    (hCast interval.1).symm.le.trans ((Rat.cast_le (K := ℝ)).mpr hLow)
  have hHighR : target < balanceDeficitUpper (interval.2 : ℝ) :=
    ((Rat.cast_lt (K := ℝ)).mpr hHigh).trans_le (hCast interval.2).le
  have hSHi : (interval.1 : ℝ) ≤ b := by
    by_contra h
    have hCmp := balanceDeficitUpper_strictMonoOn hb0.le hL (lt_of_not_ge h)
    exact (not_lt_of_ge hLowR) ((hTargetHi.trans hUpperB).trans_lt hCmp)
  let test := b - y ^ 4 / 2
  obtain ⟨hTest0, hUpperTest⟩ := balanceDeficitUpper_below_target hx0 hx1 hb0 hb1 hDeficit hGap
  have hTestHi : test < (interval.2 : ℝ) := by
    by_contra h
    have hS := balanceDeficitUpper_strictMonoOn.monotoneOn hHi0 hTest0 (le_of_not_gt h)
    exact (not_lt_of_ge (hS.trans hUpperTest.le)) hHighR
  have hWidthR : (interval.2 : ℝ) - (interval.1 : ℝ) = ((2 : ℝ) ^ steps)⁻¹ / 2 := by
    have h := congrArg (fun v : ℚ => (v : ℝ)) hWidth
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_zero,
      Rat.cast_ofNat, sub_zero] at h
    rw [h]
    ring
  have hLower : b < (interval.1 : ℝ) + y ^ 4 := by
    dsimp only [test] at hTestHi
    linarith only [hTestHi, hWidthR, hPrecision]
  have hX3 : y ^ 3 ≤ 1 / 32768 := (pow_le_pow_left₀ hx0.le hx1 3).trans_eq (by norm_num)
  have hX4 : y ^ 4 ≤ y / 32768 := by nlinarith only [mul_le_mul_of_nonneg_left hX3 hx0.le]
  exact ⟨by linarith only [hLower, hSmall, hX4, hx0], hSHi, hLower.le⟩

/-- The same rounded logarithmic parameter certifies accuracy and bounds the number of bisections. -/
theorem lowRateBisectedTilt_logarithmic_precision {x : ℚ} {b : ℝ}
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1 / 32) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * ((x : ℝ) ^ 2 + (x : ℝ) ^ 4)) :
    let steps := lowRateDimension 4 x
    let s := (lowRateBisectedTilt x steps steps).1
    (steps : ℝ) < 4 * log2 (1 / (x : ℝ)) + 2 ∧
    0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + (x : ℝ) ^ 4 := by
  intro steps s
  have hxUnit : (x : ℝ) < 1 := hx1.trans_lt (by norm_num)
  have hQBound : (x : ℝ) ^ (-(4 : ℝ)) ≤ (2 : ℝ) ^ steps :=
    (lowRateAlphabet_bounds (p := 4) (by norm_num) hx0 hxUnit).1
  have hPrec := inv_anti₀ (Real.rpow_pos_of_pos hx0 (-(4 : ℝ))) hQBound
  rw [Real.rpow_neg hx0.le, inv_inv,
    show (x : ℝ) ^ (4 : ℝ) = (x : ℝ) ^ (4 : ℕ) from Real.rpow_natCast (x : ℝ) 4] at hPrec
  exact ⟨(lowRateDimension_bounds (p := 4) (by norm_num) hx0 hxUnit).2,
    lowRateBisectedTilt_spec hx0 hx1 hb0 hb1 hDeficit hPrec⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateBisectedTilt_spec, ``lowRateBisectedTilt_logarithmic_precision] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
