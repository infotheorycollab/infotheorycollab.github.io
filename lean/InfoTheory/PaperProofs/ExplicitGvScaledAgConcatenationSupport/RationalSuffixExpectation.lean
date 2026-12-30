import Mathlib
import Lean.Util.CollectAxioms

/-! Conditional weights of the remaining independent fair bits. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The unnormalized binomial sum after a prefix of fixed weight. -/
def fairSuffixSum (value : ℕ → ℚ) (remaining weight : ℕ) : ℚ :=
  ∑ j ∈ range (remaining + 1), (Nat.choose remaining j : ℚ) * value (weight + j)

/-- Evaluating the conditional contribution needs one term per suffix weight. -/
def fairSuffixExpectation (value : ℕ → ℚ) (remaining weight : ℕ) : ℚ :=
  ((2 : ℚ) ^ remaining)⁻¹ * fairSuffixSum value remaining weight

@[simp]
theorem fairSuffixExpectation_zero (value : ℕ → ℚ) (weight : ℕ) :
    fairSuffixExpectation value 0 weight = value weight := by
  simp [fairSuffixExpectation, fairSuffixSum]

/-- Pascal's identity splits the sum according to the next bit. -/
theorem fairSuffixSum_succ (value : ℕ → ℚ) (remaining weight : ℕ) :
    fairSuffixSum value (remaining + 1) weight =
      fairSuffixSum value remaining weight + fairSuffixSum value remaining (weight + 1) := by
  let term := fun j => (Nat.choose remaining j : ℚ) * value (weight + j)
  have hPadded : (∑ j ∈ range (remaining + 1), term (j + 1)) =
      ∑ j ∈ range remaining, term (j + 1) := by
    rw [sum_range_succ]
    simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self remaining)]
  have hFirst : (∑ j ∈ range (remaining + 1), term (j + 1)) =
      fairSuffixSum value remaining weight - value weight := by
    rw [hPadded, fairSuffixSum, sum_range_succ']
    simp [term]
  have hSecond : (∑ j ∈ range (remaining + 1),
      (Nat.choose remaining j : ℚ) * value (weight + (j + 1))) =
      fairSuffixSum value remaining (weight + 1) := by
    unfold fairSuffixSum
    refine sum_congr rfl fun j _ => ?_
    rw [show weight + (j + 1) = weight + 1 + j by omega]
  rw [fairSuffixSum, sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one, one_mul,
    Nat.add_zero, add_mul, sum_add_distrib]
  change (∑ j ∈ range (remaining + 1), (Nat.choose remaining j : ℚ) * value (weight + (j + 1))) +
      (∑ j ∈ range (remaining + 1), term (j + 1)) +
      value weight = _
  rw [hFirst, hSecond]
  ring

/-- Exact rational conditional expectations average the two child values. -/
theorem fairSuffixExpectation_succ (value : ℕ → ℚ) (remaining weight : ℕ) :
    fairSuffixExpectation value (remaining + 1) weight =
      (fairSuffixExpectation value remaining weight +
        fairSuffixExpectation value remaining (weight + 1)) / 2 := by
  simp only [fairSuffixExpectation, fairSuffixSum_succ, pow_succ, mul_inv]
  ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``fairSuffixSum, ``fairSuffixExpectation, ``fairSuffixExpectation_zero,
      ``fairSuffixSum_succ, ``fairSuffixExpectation_succ] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
