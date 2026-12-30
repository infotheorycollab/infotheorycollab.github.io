import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import Lean.Util.CollectAxioms

/-! Dyadic selection in an open interval with explicit precision. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A dyadic grid finer than the interval width contains an interior point. -/
theorem exists_nonnegative_dyadic_between {lo hi : ℝ} {bits : ℕ} (hLo : 0 ≤ lo)
    (hStep : ((2 : ℝ) ^ bits)⁻¹ < hi - lo) :
    ∃ numerator : ℕ, 0 < numerator ∧
      lo < (((numerator : ℚ) / (2 : ℚ) ^ bits) : ℝ) ∧
      (((numerator : ℚ) / (2 : ℚ) ^ bits) : ℝ) < hi := by
  let D := (2 : ℝ) ^ bits
  let numerator := ⌊lo * D⌋₊ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hFloor : lo * D < (numerator : ℝ) := by
    simpa only [numerator, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (lo * D)
  have hFloorUpper : (numerator : ℝ) ≤ lo * D + 1 := by
    simp only [numerator, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hLo hD.le)) _
  have hNum : lo < (numerator : ℝ) / D := (lt_div_iff₀ hD).mpr hFloor
  have hUpper : (numerator : ℝ) / D < hi := by
    have h : (numerator : ℝ) / D ≤ (lo * D + 1) / D :=
      div_le_div_of_nonneg_right hFloorUpper hD.le
    rw [add_div, mul_div_cancel_right₀ _ hD.ne', one_div] at h
    dsimp only [D] at h
    linarith only [h, hStep]
  refine ⟨numerator, by dsimp only [numerator]; omega, ?_, ?_⟩
  · simpa only [D, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hNum
  · simpa only [D, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hUpper

/-- For an interval inside the unit interval, the numerator also fits inside
the specified binary precision. -/
theorem exists_dyadic_between {lo hi : ℝ} {bits : ℕ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hStep : ((2 : ℝ) ^ bits)⁻¹ < hi - lo) :
    ∃ numerator : ℕ, 0 < numerator ∧ numerator < 2 ^ bits ∧
      lo < (((numerator : ℚ) / (2 : ℚ) ^ bits) : ℝ) ∧
      (((numerator : ℚ) / (2 : ℚ) ^ bits) : ℝ) < hi := by
  obtain ⟨numerator, hNumerator, hLower, hUpper⟩ := exists_nonnegative_dyadic_between hLo hStep
  have hReal : (numerator : ℝ) / (2 : ℝ) ^ bits < 1 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hUpper.trans_le hHi
  have hBits : (numerator : ℝ) < (2 : ℝ) ^ bits := (div_lt_one (by positivity)).mp hReal
  exact ⟨numerator, hNumerator, by exact_mod_cast hBits, hLower, hUpper⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``exists_nonnegative_dyadic_between, ``exists_dyadic_between] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
