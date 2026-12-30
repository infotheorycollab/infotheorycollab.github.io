import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Charges

/-! Per-coordinate costs of the reduction steps (proof of Lemma 3, first part).

For an orbit with `m` blocks of width `b` (or a diagonal class of total width `B`):

* (H1) `m ≤ b²`: `log₂(m!) / (m b) ≤ chargeF (m b)`;
* (H2) `m > b²` and the block action has order at most `m^{√m}`:
  `√m log₂ m / (m b) ≤ chargeF (m b)`;
* (T) `B ≥ (log₂ m)²`: `log₂(m!) / (m B) ≤ 1 / log₂ m`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Real

theorem logb_factorial_le (m : ℕ) : logb 2 (m.factorial : ℝ) ≤ m * logb 2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  calc logb 2 (m.factorial : ℝ) ≤ logb 2 ((m : ℝ) ^ m) :=
        logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.factorial_pos m) h
    _ = m * logb 2 m := by rw [logb_pow]

private theorem logb_nonneg_nat {m : ℕ} (hm : 1 ≤ m) : 0 ≤ logb 2 (m : ℝ) :=
  logb_nonneg (by norm_num) (by exact_mod_cast hm)

/-- (T) A top step on a class of width `B ≥ (log₂ m)²` costs at most `1 / log₂ m` per
coordinate. -/
theorem cost_T {m B : ℕ} (hm : 2 ≤ m) (hB : (logb 2 (m : ℝ)) ^ 2 ≤ B) :
    logb 2 (m.factorial : ℝ) / (m * B) ≤ 1 / logb 2 m := by
  have hL : 0 < logb 2 (m : ℝ) := logb_pos (by norm_num) (by exact_mod_cast hm)
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [div_le_div_iff₀ (by positivity) hL]
  calc logb 2 (m.factorial : ℝ) * logb 2 m ≤ m * logb 2 m * logb 2 m :=
        mul_le_mul_of_nonneg_right (logb_factorial_le m) hL.le
    _ = m * (logb 2 m) ^ 2 := by ring
    _ ≤ m * B := mul_le_mul_of_nonneg_left hB hm0.le
    _ = 1 * (m * B) := by ring

private theorem cube_root_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y ^ 3) :
    x ^ ((1 : ℝ) / 3) ≤ y := by
  calc x ^ ((1 : ℝ) / 3) ≤ (y ^ 3) ^ ((1 : ℝ) / 3) := rpow_le_rpow hx h (by norm_num)
    _ = y := by
      rw [← rpow_natCast, ← rpow_mul hy]
      norm_num

/-- (H1) A halving step with `m ≤ b²` costs at most `chargeF (m b)` per coordinate. -/
theorem cost_H1 {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hmb : m ≤ b ^ 2) :
    logb 2 (m.factorial : ℝ) / (m * b) ≤ chargeF ((m * b : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogm := logb_nonneg_nat hm
  have hlog : logb 2 (m : ℝ) ≤ logb 2 ((m * b : ℕ) : ℝ) :=
    logb_le_logb_of_le (by norm_num) hm0 (by exact_mod_cast Nat.le_mul_of_pos_right m hb)
  have hcube : ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ b := by
    apply cube_root_le (by positivity) hb0.le
    have : m * b ≤ b ^ 3 := by
      calc m * b ≤ b ^ 2 * b := Nat.mul_le_mul_right b hmb
        _ = b ^ 3 := by ring
    exact_mod_cast this
  have hc0 : 0 < ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
    rpow_pos_of_pos (by positivity) _
  calc logb 2 (m.factorial : ℝ) / (m * b) ≤ m * logb 2 m / (m * b) :=
        div_le_div_of_nonneg_right (logb_factorial_le m) (by positivity)
    _ = logb 2 m / b := by field_simp
    _ ≤ logb 2 ((m * b : ℕ) : ℝ) / b := div_le_div_of_nonneg_right hlog hb0.le
    _ ≤ logb 2 ((m * b : ℕ) : ℝ) / ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_left (hlogm.trans hlog) hc0 hcube
    _ = chargeF ((m * b : ℕ) : ℝ) := rfl

/-- (H2) A halving step whose block action has `log₂`-order at most `√m log₂ m` costs at
most `chargeF (m b)` per coordinate. -/
theorem cost_H2 {m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) {ℓ : ℝ}
    (hℓ : ℓ ≤ Real.sqrt m * logb 2 m) :
    ℓ / (m * b) ≤ chargeF ((m * b : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogm := logb_nonneg_nat hm
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hlog : logb 2 (m : ℝ) ≤ logb 2 ((m * b : ℕ) : ℝ) :=
    logb_le_logb_of_le (by norm_num) hm0 (by exact_mod_cast Nat.le_mul_of_pos_right m hb)
  have hc0 : 0 < ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos (by positivity) _
  have hcube : ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt m * b := by
    apply cube_root_le (by positivity) (by positivity)
    have hs : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
    have hs1 : 1 ≤ Real.sqrt (m : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hm
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    push_cast
    calc (m : ℝ) * b = Real.sqrt m ^ 2 * b := by rw [hs]
      _ ≤ Real.sqrt m ^ 3 * b ^ 3 := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact pow_le_pow_right₀ hs1 (by norm_num)
        · calc (b : ℝ) = b ^ 1 := (pow_one _).symm
            _ ≤ b ^ 3 := pow_le_pow_right₀ hb1 (by norm_num)
      _ = (Real.sqrt m * b) ^ 3 := by ring
  calc ℓ / (m * b) ≤ Real.sqrt m * logb 2 m / (m * b) :=
        div_le_div_of_nonneg_right hℓ (by positivity)
    _ ≤ Real.sqrt m * logb 2 m / (Real.sqrt m * (Real.sqrt m * b)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [← mul_assoc, Real.mul_self_sqrt hm0.le]
    _ = logb 2 m / (Real.sqrt m * b) := by field_simp
    _ ≤ logb 2 ((m * b : ℕ) : ℝ) / (Real.sqrt m * b) :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ logb 2 ((m * b : ℕ) : ℝ) / ((m * b : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_left (hlogm.trans hlog) hc0 hcube
    _ = chargeF ((m * b : ℕ) : ℝ) := rfl

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
