import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalDyadicInterval

/-! Input precision for the certified dyadic Cayley degree and spectral tilt. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The degree threshold admits a dyadic enclosure between the logarithms
for the number of vertices and that number plus one. -/
theorem cayleyThreshold_dyadic {q : ℕ} (hq : 2 ≤ q) {tilt : ℝ}
    (hTilt : 0 < tilt) (hTilt1 : tilt ≤ 1) :
    let lower := 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2
    let upper := 2 * Real.log (4 * ((q + 1 : ℕ) : ℝ)) / tilt ^ 2
    ∃ numerator : ℕ,
      let threshold := (numerator : ℚ) / (2 : ℚ) ^ (q + 1)
      lower < (threshold : ℝ) ∧ (threshold : ℝ) < upper := by
  intro lower upper
  let Q := (q : ℝ)
  have hQ : 2 ≤ Q := by
    dsimp only [Q]
    exact_mod_cast hq
  have hLow0 : 0 < 4 * Q := by linarith only [hQ]
  have hQpos : 0 < Q + 1 := by linarith only [hQ]
  have hUpper0 : 0 < 4 * (Q + 1) := mul_pos (by norm_num) hQpos
  have hDen : 0 < tilt ^ 2 := sq_pos_of_pos hTilt
  have hUnit : tilt ^ 2 ≤ 1 := pow_le_one₀ hTilt.le hTilt1
  have hLog := Real.log_le_sub_one_of_pos (div_pos hLow0 hUpper0)
  rw [Real.log_div hLow0.ne' hUpper0.ne'] at hLog
  have hRatio : 4 * Q / (4 * (Q + 1)) - 1 = -(1 / (Q + 1)) := by
    field_simp [hQpos.ne'] <;> ring
  rw [hRatio] at hLog
  have hGap : 1 / (Q + 1) < upper - lower := by
    have hDifference : upper - lower =
        2 * (Real.log (4 * (Q + 1)) - Real.log (4 * Q)) / tilt ^ 2 := by
      dsimp only [upper, lower, Q]
      push_cast
      ring
    rw [hDifference]
    apply (lt_div_iff₀ hDen).mpr
    have hPositive : 0 < 1 / (Q + 1) := one_div_pos.mpr hQpos
    linarith only [hLog, hPositive, mul_le_of_le_one_right hPositive.le hUnit]
  have hPow : Q + 1 < (2 : ℝ) ^ (q + 1) := by
    dsimp only [Q]
    exact_mod_cast (Nat.lt_two_pow_self (n := q + 1))
  have hStep : ((2 : ℝ) ^ (q + 1))⁻¹ < upper - lower := by
    have hInverse := inv_strictAnti₀ hQpos hPow
    exact hInverse.trans (by rwa [one_div] at hGap)
  have hLower : 0 ≤ lower := by
    change 0 ≤ 2 * Real.log (4 * Q) / tilt ^ 2
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hQ]))) hDen.le
  obtain ⟨numerator, _, hL, hU⟩ := exists_nonnegative_dyadic_between hLower hStep
  refine ⟨numerator, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hL
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hU

/-- Rounding down is within one dyadic grid spacing, including at zero. -/
theorem unitReal_dyadic_approximation {v : ℝ} (hV0 : 0 ≤ v) (hV1 : v ≤ 1) (bits : ℕ) :
    ∃ numerator : ℕ,
      let a := (numerator : ℚ) / (2 : ℚ) ^ bits
      numerator ≤ 2 ^ bits ∧ (a : ℝ) ∈ Set.Icc 0 1 ∧ |v - (a : ℝ)| ≤ ((2 : ℝ) ^ bits)⁻¹ := by
  let D := (2 : ℝ) ^ bits
  let numerator := ⌊v * D⌋₊
  let a := (numerator : ℚ) / (2 : ℚ) ^ bits
  have hD : 0 < D := by dsimp only [D]; positivity
  have hFloat : (a : ℝ) = (numerator : ℝ) / D := by simp [a, D]
  have hFloor : (numerator : ℝ) ≤ v * D := Nat.floor_le (mul_nonneg hV0 hD.le)
  have hFloor' : v * D < (numerator : ℝ) + 1 := Nat.lt_floor_add_one (v * D)
  have hUpper : (a : ℝ) ≤ v := by rw [hFloat]; exact (div_le_iff₀ hD).mpr hFloor
  have hLower : v < (a : ℝ) + D⁻¹ := by
    rw [hFloat, ← one_div, ← add_div]
    exact (lt_div_iff₀ hD).mpr hFloor'
  have hA : (numerator : ℝ) ≤ D := hFloor.trans (mul_le_of_le_one_left hD.le hV1)
  have hNumerator : numerator ≤ 2 ^ bits := by
    dsimp only [D] at hA
    exact_mod_cast hA
  refine ⟨numerator, hNumerator, ⟨by rw [hFloat]; positivity, hUpper.trans hV1⟩, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hUpper)]
  linarith only [hLower]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyThreshold_dyadic, ``unitReal_dyadic_approximation] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
