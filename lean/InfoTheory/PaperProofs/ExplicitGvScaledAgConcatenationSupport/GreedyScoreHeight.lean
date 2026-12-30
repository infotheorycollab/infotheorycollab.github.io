import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalPrefixPotential
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateAlgorithmTilt
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.AlgorithmScanCounts
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import Mathlib.Data.Nat.Choose.Bounds

/-! Bit bounds for the exact rational column evaluations. -/

open Finset
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The binomial computation has `remaining+1` rational terms. -/
theorem fairSuffixExpectation_height (value : ℕ → ℚ) (remaining weight : ℕ) {height : ℕ}
    (hValue : ∀ i < remaining + 1, BernsteinRatHeight (value (weight + i)) height) :
    BernsteinRatHeight (fairSuffixExpectation value remaining weight)
      (remaining + (remaining + 1) * (remaining + height + 1)) := by
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hDiv : BernsteinRatHeight (((2 : ℚ) ^ remaining)⁻¹) remaining := by
    simpa only [Nat.mul_one] using (hTwo.pow remaining).inv
  have hSum : BernsteinRatHeight (fairSuffixSum value remaining weight)
      ((remaining + 1) * (remaining + height + 1)) := by
    unfold fairSuffixSum
    simpa only [card_range] using BernsteinRatHeight.sum (range (remaining + 1))
      (fun i => (Nat.choose remaining i : ℚ) * value (weight + i)) (fun i hi =>
        (BernsteinRatHeight.natCast (Nat.choose_le_two_pow remaining i)).mul (hValue i (mem_range.mp hi)))
  exact hDiv.mul hSum

private theorem prefixColumnWeight_le_length {k : ℕ} (a : Fin k → ZMod 2) (columns : List (Fin k → ZMod 2)) :
    prefixColumnWeight a columns ≤ columns.length := by
  unfold prefixColumnWeight
  exact List.countP_le_length

/-- Each intermediate row score has a numerator and denominator of polynomial
height in the inner parameters and the precision of the supplied tilt. -/
theorem lowRateConditionalRow_height {k m remaining weight height : ℕ} {s : ℚ}
    (hs : BernsteinRatHeight s height) (hRem : remaining ≤ m) (hWeight : weight ≤ m) :
    BernsteinRatHeight (lowRateConditionalRow k m s remaining weight)
      (k + m * (height + 1) + m * (2 * (height + 1)) + m * (2 * (height + 1) + 2) +
        (m + (m + 1) * (m + 1)) + 1) := by
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hPlus : BernsteinRatHeight (1 + s) (height + 1) := by
    simpa only [zero_add] using BernsteinRatHeight.one.add hs
  have hMinus : BernsteinRatHeight (1 - s) (height + 1) := by
    simpa only [zero_add] using BernsteinRatHeight.one.sub hs
  have hz : BernsteinRatHeight ((1 - s) / (1 + s)) (2 * (height + 1)) := by
    simpa only [two_mul] using hMinus.div hPlus
  have hMean : BernsteinRatHeight ((1 + (1 - s) / (1 + s)) / 2) (2 * (height + 1) + 2) := by
    simpa only [zero_add, Nat.add_assoc] using (BernsteinRatHeight.one.add hz).div hTwo
  have hNorm : BernsteinRatHeight (lowRateNormalizer k m s) (k + m * (height + 1)) := by
    simpa only [lowRateNormalizer, Nat.mul_one] using ((hTwo.pow k).mul (hPlus.pow m).inv).inv
  have hZpow := (hz.pow weight).mono (Nat.mul_le_mul_right _ hWeight)
  have hMpow := (hMean.pow remaining).mono (Nat.mul_le_mul_right _ hRem)
  have hSuffix := fairSuffixExpectation_height (fun w => if lowRateBadWeight k m w then 1 else 0) remaining weight
    (height := 0) (fun i _ => by split <;> first | exact BernsteinRatHeight.one | exact BernsteinRatHeight.zero)
  have hSuffix' : BernsteinRatHeight
      (fairSuffixExpectation (fun w => if lowRateBadWeight k m w then 1 else 0) remaining weight)
      (m + (m + 1) * (m + 1)) := by
    apply hSuffix.mono
    simpa only [Nat.add_zero] using Nat.add_le_add hRem
      (Nat.mul_le_mul (Nat.succ_le_succ hRem) (Nat.succ_le_succ hRem))
  exact ((hNorm.mul hZpow).mul hMpow).add hSuffix'

/-- The sum over all nonzero rows retains a polynomial bit bound in the
alphabet size, inner length, and the precision of the rational tilt. -/
theorem lowRatePrefixPotential_height {k m height : ℕ} {s : ℚ} (hs : BernsteinRatHeight s height)
    (columns : List (Fin k → ZMod 2)) (hLength : columns.length ≤ m) :
    let rowHeight := k + m * (height + 1) + m * (2 * (height + 1)) + m * (2 * (height + 1) + 2) +
      (m + (m + 1) * (m + 1)) + 1
    BernsteinRatHeight (lowRatePrefixPotential m s columns)
      (k + m * (height + 1) + 1 + 2 ^ k * (rowHeight + 1) + 1) := by
  intro rowHeight
  let rows := univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hPlus : BernsteinRatHeight (1 + s) (height + 1) := by
    simpa only [zero_add] using BernsteinRatHeight.one.add hs
  have hNorm : BernsteinRatHeight (lowRateNormalizer k m s) (k + m * (height + 1)) := by
    simpa only [lowRateNormalizer, Nat.mul_one] using ((hTwo.pow k).mul (hPlus.pow m).inv).inv
  have hBase : BernsteinRatHeight (lowRateNormalizer k m s - 1) (k + m * (height + 1) + 1) := by
    simpa only [Nat.add_zero] using hNorm.sub BernsteinRatHeight.one
  have hCard : rows.card ≤ 2 ^ k := by
    have hAll : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by simp [Fintype.card_fun, ZMod.card]
    exact (card_filter_le _ _).trans_eq hAll
  have hSum := BernsteinRatHeight.sum rows
    (fun a => lowRateConditionalRow k m s (m - columns.length) (prefixColumnWeight a columns))
    (B := rowHeight) (fun a _ => lowRateConditionalRow_height hs (Nat.sub_le _ _)
      ((prefixColumnWeight_le_length a columns).trans hLength))
  exact hBase.add (hSum.mono (Nat.mul_le_mul_right _ hCard))

/-- The bisection result itself has logarithmic numerator and denominator size. -/
theorem lowRateAlgorithmTilt_height {x : ℚ} {b : ℝ}
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) ≤ 1 / 32) (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hDeficit : balanceDeficit b = Real.log 2 * ((x : ℝ) ^ 2 + (x : ℝ) ^ 4)) :
    BernsteinRatHeight (lowRateAlgorithmTilt x) (2 * (lowRateTiltBits x + 1)) := by
  obtain ⟨_, hsb, _, a, ha⟩ := lowRateAlgorithmTilt_spec hx0 hx1 hb0 hb1 hDeficit
  let bits := lowRateTiltBits x + 1
  change lowRateAlgorithmTilt x = (a : ℚ) / (2 : ℚ) ^ bits at ha
  change (lowRateAlgorithmTilt x : ℝ) ≤ b at hsb
  rw [ha, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at hsb
  have hA : a ≤ 2 ^ bits := by
    have h : (a : ℝ) ≤ (2 : ℝ) ^ bits :=
      (div_le_one (by positivity)).mp (hsb.trans (hb1.trans (by norm_num)))
    exact_mod_cast h
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  rw [ha]
  simpa only [Nat.mul_one, two_mul, bits] using (BernsteinRatHeight.natCast hA).div (hTwo.pow bits)

/-- The counted scan computes the same columns as the construction. Its exact
number of score evaluations and the bit length of every score are polynomial
in the construction parameters and the input tilt precision. -/
theorem lowRateGreedyColumnSearch_cost (k m : ℕ) {s : ℚ} {height : ℕ}
    (hs : BernsteinRatHeight s height) :
    let readColumn := lowRateColumnEquiv k
    let score := fun columns : List (Fin (2 ^ k)) =>
      lowRatePrefixPotential m s (columns.map readColumn)
    let counted := rationalGreedyExtendCounted (by positivity) score m []
    let rowHeight := k + m * (height + 1) + m * (2 * (height + 1)) + m * (2 * (height + 1) + 2) +
      (m + (m + 1) * (m + 1)) + 1
    counted.1.map readColumn = lowRateGreedyColumns k m s ∧
    counted.2 = m * 2 ^ k ∧
    ∀ columns : List (Fin (2 ^ k)), columns.length ≤ m →
      bernsteinRatBitLength (score columns) ≤
        4 * (k + m * (height + 1) + 1 + 2 ^ k * (rowHeight + 1) + 1) + 7 := by
  intro readColumn score counted rowHeight
  have hCount := rationalGreedyExtendCounted_eq (by positivity : 0 < 2 ^ k) score m []
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun result => result.1.map readColumn) hCount
  · exact congrArg Prod.snd hCount
  · intro columns hLength
    exact (lowRatePrefixPotential_height hs (columns.map readColumn)
      (by simpa only [List.length_map] using hLength)).bitLength_le

/-- Across all column candidates, the number of binomial summands in the
nonzero-row scores is at most quadratic in the alphabet size. -/
theorem binaryColumnScan_suffix_count (k m prefixLength : ℕ) :
    (m * 2 ^ k) * (univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)).card *
      (range (m - prefixLength + 1)).card ≤ m * (2 ^ k) ^ 2 * (m + 1) := by
  have hCard : (univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)).card ≤ 2 ^ k := by
    have hAll : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by simp [Fintype.card_fun, ZMod.card]
    exact (card_filter_le _ _).trans_eq hAll
  rw [card_range, pow_two, ← mul_assoc m]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hCard) (Nat.add_le_add_right (Nat.sub_le _ _) 1)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``fairSuffixExpectation_height, ``lowRateConditionalRow_height, ``lowRatePrefixPotential_height,
      ``lowRateAlgorithmTilt_height, ``lowRateGreedyColumnSearch_cost, ``binaryColumnScan_suffix_count] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
