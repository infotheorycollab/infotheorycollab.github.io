import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBinaryPrecision
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding

/-! # Exact doubling for binary precision and normalized source logarithms -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- The precision selected by the existing enclosure is the first exponent
whose dyadic rescaling reaches one. -/
theorem binaryPrecision_le_iff_scale {q : ℚ} (hq : 0 < q) (n : ℕ) :
    binaryPrecision q ≤ n ↔ 1 ≤ q * (2 : ℚ) ^ n := by
  rw [binaryPrecision, Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ)), Nat.ceil_le]
  rw [Nat.cast_pow]
  change q⁻¹ ≤ (2 : ℚ) ^ n ↔ _
  rw [inv_eq_one_div, div_le_iff₀ hq, mul_comm ((2 : ℚ) ^ n) q]

theorem binaryPrecision_eq_zero_of_one_le {q : ℚ} (hq : 1 ≤ q) :
    binaryPrecision q = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (binaryPrecision_le_iff_scale (zero_lt_one.trans_le hq) 0).mpr (by simpa using hq)

/-- While the current word is below one, a single exact doubling removes one
unit from the requested precision. -/
theorem binaryPrecision_double {q : ℚ} (hq : 0 < q) (hq₁ : q < 1) :
    binaryPrecision q = binaryPrecision (2 * q) + 1 := by
  have hTwo : 0 < 2 * q := by positivity
  have hn : 0 < binaryPrecision q := by
    by_contra! h
    have hp := (binaryPrecision_le_iff_scale hq 0).mp h
    exact (not_le_of_gt hq₁) (by simpa using hp)
  apply le_antisymm
  · rw [binaryPrecision_le_iff_scale hq, pow_succ]
    have h := (binaryPrecision_le_iff_scale hTwo (binaryPrecision (2 * q))).mp le_rfl
    calc
      1 ≤ (2 * q) * (2 : ℚ) ^ binaryPrecision (2 * q) := h
      _ = q * ((2 : ℚ) ^ binaryPrecision (2 * q) * 2) := by ring
  · have he : binaryPrecision q - 1 + 1 = binaryPrecision q := by omega
    have h := (binaryPrecision_le_iff_scale hq (binaryPrecision q)).mp le_rfl
    rw [← he, pow_succ] at h
    have hs : binaryPrecision (2 * q) ≤ binaryPrecision q - 1 := by
      rw [binaryPrecision_le_iff_scale hTwo]
      calc
        1 ≤ q * ((2 : ℚ) ^ (binaryPrecision q - 1) * 2) := h
        _ = (2 * q) * (2 : ℚ) ^ (binaryPrecision q - 1) := by ring
    omega

/-- A finite precision evaluator using only comparisons with one and exact
doublings. The result contains the number of doublings and the rescaled word. -/
def scaleUntilOne : ℕ → ℚ → ℕ × ℚ
  | 0, q => (0, q)
  | fuel + 1, q =>
    if 1 ≤ q then (0, q) else
      let r := scaleUntilOne fuel (2 * q)
      (r.1 + 1, r.2)

theorem scaleUntilOne_exact (fuel : ℕ) {q : ℚ} (hq : 0 < q)
    (hFuel : binaryPrecision q ≤ fuel) :
    scaleUntilOne fuel q = (binaryPrecision q, q * (2 : ℚ) ^ binaryPrecision q) := by
  induction fuel generalizing q with
  | zero =>
    have hz : binaryPrecision q = 0 := Nat.eq_zero_of_le_zero hFuel
    simp [scaleUntilOne, hz]
  | succ fuel ih =>
    by_cases hOne : 1 ≤ q
    · simp [scaleUntilOne, hOne, binaryPrecision_eq_zero_of_one_le hOne]
    · have hdouble := binaryPrecision_double hq (lt_of_not_ge hOne)
      have hf : binaryPrecision (2 * q) ≤ fuel := by omega
      simp only [scaleUntilOne, ite_eq_right hOne, ih (by positivity : 0 < 2 * q) hf, hdouble, pow_succ]
      congr 1
      ring

/-- The precision and range reduction coincide for a normalized positive source
word. The same finite loop therefore selects both the exact exponent and the
mantissa used by the existing logarithm enclosure. -/
theorem scaleUntilOne_mantissa (fuel : ℕ) {q : ℚ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hFuel : binaryPrecision q ≤ fuel) :
    scaleUntilOne fuel q = ((-Int.log 2 q).toNat, binaryMantissa q) := by
  have hLog : Int.log 2 q = -(binaryPrecision q : ℤ) := by
    rw [Int.log_of_right_le_one _ hq₁]
    rfl
  rw [scaleUntilOne_exact fuel hq hFuel]
  simp [hLog, binaryMantissa, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- During a run, each exact doubling consumes at most one extra bit in the
common numerator/denominator height bound. -/
theorem rescaledWord_height {q : ℚ} {H : ℕ} (h : BernsteinRatHeight q H) (n : ℕ) :
    BernsteinRatHeight (q * (2 : ℚ) ^ n) (H + n) := by
  have hp : BernsteinRatHeight ((2 ^ n : ℕ) : ℚ) n := BernsteinRatHeight.natCast le_rfl
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hp
  exact h.mul hp

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
