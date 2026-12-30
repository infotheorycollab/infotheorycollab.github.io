import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPath

/-! A pathwise power bound for the second polarization stage, including absorbing zero. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Along a binary path, a growing step can at most double the nonnegative score,
and a favorable step squares it. The bound groups the doubling steps first. -/
theorem polarEndpoint_power {Channel : Type*} (grow square : Channel → Channel) (score : Channel → ℝ)
    (hscore : ∀ U, 0 ≤ score U) (hgrow : ∀ U, score (grow U) ≤ 2 * score U)
    (hsquare : ∀ U, score (square U) ≤ score U ^ 2) (U : Channel) (w : List Bool) :
    score (syntheticPrefix grow square U w) ≤
      ((2 : ℝ) ^ w.count false * score U) ^ (2 ^ w.count true : ℕ) := by
  induction w generalizing U with
  | nil => simp [syntheticPrefix]
  | cons b w ih =>
    let a := (2 : ℝ) ^ w.count false
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    cases b
    · have h := (ih (grow U)).trans
        (pow_le_pow_left₀ (mul_nonneg ha (hscore (grow U)))
          (mul_le_mul_of_nonneg_left (hgrow U) ha) (2 ^ w.count true))
      simpa only [a, syntheticPrefix, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        pow_succ, mul_assoc] using h
    · have hbase : a * score (square U) ≤ (a * score U) ^ 2 := by
        calc
          _ ≤ a * score U ^ 2 := mul_le_mul_of_nonneg_left (hsquare U) ha
          _ ≤ (a * score U) ^ 2 := by
            rw [mul_pow]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right ha1 ha
      have h := (ih (square U)).trans
        (pow_le_pow_left₀ (mul_nonneg ha (hscore (square U))) hbase (2 ^ w.count true))
      simpa only [a, syntheticPrefix, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        ← pow_mul, ← pow_succ'] using h

/-- A prefix already below the entrance threshold ends below a double-exponential
threshold in its number of favorable steps. -/
theorem polarEndpoint_small {Channel : Type*} (grow square : Channel → Channel) (score : Channel → ℝ)
    (hscore : ∀ U, 0 ≤ score U) (hgrow : ∀ U, score (grow U) ≤ 2 * score U)
    (hsquare : ∀ U, score (square U) ≤ score U ^ 2) (U : Channel) (w : List Bool)
    (hU : score U ≤ (1 / 2 : ℝ) ^ (w.length + 1)) :
    score (syntheticPrefix grow square U w) ≤ (1 / 2 : ℝ) ^ (2 ^ w.count true : ℕ) := by
  apply (polarEndpoint_power grow square score hscore hgrow hsquare U w).trans
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (hscore U))
  have hcount : (2 : ℝ) ^ w.count false ≤ 2 ^ w.length :=
    pow_le_pow_right₀ (by norm_num) List.count_le_length
  calc
    _ ≤ (2 : ℝ) ^ w.length * (1 / 2 : ℝ) ^ (w.length + 1) :=
      mul_le_mul hcount hU (hscore U) (by positivity)
    _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
