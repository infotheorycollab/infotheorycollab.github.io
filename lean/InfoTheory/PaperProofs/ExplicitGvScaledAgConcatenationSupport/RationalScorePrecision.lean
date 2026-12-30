import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalPrefixPotential
import Lean.Util.CollectAxioms

/-! Dyadic precision bounds for the rational inner-code scorer. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- After cancelling the common factors, the Walsh term uses powers of
`1 + s` and `1 - s` whose exponents add to the prefix length. -/
theorem lowRateConditionalRow_factored {k m filled weight : ℕ} {s : ℚ}
    (hPrefix : filled ≤ m) (hWeight : weight ≤ filled) (hs : 1 + s ≠ 0) :
    lowRateConditionalRow k m s (m - filled) weight =
      (1 + s) ^ (filled - weight) * (1 - s) ^ weight / (2 : ℚ) ^ k +
        fairSuffixExpectation (fun w => if lowRateBadWeight k m w then 1 else 0) (m - filled) weight := by
  have hMean : (1 + (1 - s) / (1 + s)) / 2 = (1 + s)⁻¹ := by
    field_simp [hs] <;> ring
  have hPower : (1 + s) ^ m =
      (1 + s) ^ (filled - weight) * (1 + s) ^ weight * (1 + s) ^ (m - filled) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  simp only [lowRateConditionalRow, lowRateNormalizer, hMean, div_pow, inv_pow]
  rw [hPower]
  have hQ : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [hQ, hs] <;> ring

/-- With a dyadic tilt, the two row terms have a common denominator whose
binary exponent is linear in the precision and prefix length. -/
theorem lowRateConditionalRow_dyadic_denominator {k m filled weight bits numerator : ℕ}
    (hPrefix : filled ≤ m) (hWeight : weight ≤ filled) (hNumerator : numerator < 2 ^ bits) :
    ∃ total : ℕ,
      lowRateConditionalRow k m ((numerator : ℚ) / (2 : ℚ) ^ bits) (m - filled) weight =
        (total : ℚ) / (2 : ℚ) ^ (k + bits * filled + (m - filled)) := by
  let D : ℕ := 2 ^ bits
  let s : ℚ := (numerator : ℚ) / (2 : ℚ) ^ bits
  let r := m - filled
  let Z := (D + numerator) ^ (filled - weight) * (D - numerator) ^ weight
  let B := ∑ j ∈ range (r + 1), (Nat.choose r j) *
    (if lowRateBadWeight k m (weight + j) then 1 else 0)
  have hD : (D : ℚ) = (2 : ℚ) ^ bits := by simp [D]
  have hD0 : (D : ℚ) ≠ 0 := by rw [hD]; positivity
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hEval : s = (numerator : ℚ) / (D : ℚ) := by simp only [s, hD]
  have hPlus : 1 + s = ((D + numerator : ℕ) : ℚ) / (D : ℚ) := by
    rw [hEval, Nat.cast_add]
    field_simp [hD0] <;> ring
  have hMinus : 1 - s = ((D - numerator : ℕ) : ℚ) / (D : ℚ) := by
    rw [hEval, Nat.cast_sub hNumerator.le]
    field_simp [hD0] <;> ring
  have hWalsh : (1 + s) ^ (filled - weight) * (1 - s) ^ weight / (2 : ℚ) ^ k =
      (Z : ℚ) / (2 : ℚ) ^ (k + bits * filled) := by
    rw [hPlus, hMinus, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.sub_add_cancel hWeight,
      hD, ← pow_mul, div_div, ← pow_add, add_comm (bits * filled) k]
    simp only [Z, Nat.cast_mul, Nat.cast_pow]
  have hBinomial : fairSuffixExpectation (fun w => if lowRateBadWeight k m w then 1 else 0) r weight =
      (B : ℚ) / (2 : ℚ) ^ r := by
    rw [div_eq_inv_mul]
    simp only [fairSuffixExpectation, fairSuffixSum, B, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine ⟨Z * 2 ^ r + B * 2 ^ (k + bits * filled), ?_⟩
  change lowRateConditionalRow k m s r weight = _
  rw [lowRateConditionalRow_factored hPrefix hWeight (by positivity), hWalsh, hBinomial]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp <;> ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateConditionalRow_factored, ``lowRateConditionalRow_dyadic_denominator] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
