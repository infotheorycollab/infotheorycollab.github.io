import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # Timed weighted entropy accumulation and exact cut-set combination -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyAccumulate

open RationalRegisters

/-- One weighted term uses only a rounded log, its probability, and the old sum. -/
inductive Field where
  | mass | logarithm | zero | sum | scratch
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

def addWeighted (field : Field ↪ R) : List (Instruction R) :=
  [⟨.sub, field .zero, field .logarithm, field .scratch⟩,
    ⟨.mul, field .mass, field .scratch, field .scratch⟩,
    ⟨.add, field .sum, field .scratch, field .sum⟩]

omit [DecidableEq R] in
@[simp] theorem addWeighted_length (field : Field ↪ R) : (addWeighted field).length = 3 := rfl

@[simp] theorem addedValue (field : Field ↪ R) (s : RegisterState R) (h₀ : s.bank (field .zero) = 0) :
    (sequenceResult (addWeighted field) s).bank (field .sum) =
      s.bank (field .sum) + -(s.bank (field .mass) * s.bank (field .logarithm)) := by
  have h₁ := field.injective.ne (show Field.sum ≠ .scratch by decide)
  have h₂ := field.injective.ne (show Field.mass ≠ .scratch by decide)
  simp [sequenceResult, addWeighted, RegisterState.next, Instruction.execute, Function.update,
    AtanhOperation.eval, h₀, h₁, h₂]

/-- The chosen log endpoint controls the outward direction after negation. -/
theorem weightedEndpoint (field : Field ↪ R) (s : RegisterState R) (h₀ : s.bank (field .zero) = 0)
    (hMass : 0 < s.bank (field .mass)) (bits : ℕ) (upper : Bool)
    (hLog : s.bank (field .logarithm) = if upper then log2Lower bits (s.bank (field .mass))
      else log2Upper bits (s.bank (field .mass))) :
    (sequenceResult (addWeighted field) s).bank (field .sum) = s.bank (field .sum) +
      (if upper then entropyTermUpper bits (s.bank (field .mass)) else entropyTermLower bits (s.bank (field .mass))) := by
  rw [addedValue field s h₀, hLog]
  cases upper <;> simp [entropyTermLower, entropyTermUpper, not_le_of_gt hMass]

/-- Three rational machine instructions update exactly the weighted entropy sum. -/
def weightedInTime [Fintype R] (solver : KhachiyanBinarySolver) (field : Field ↪ R)
    (s : RegisterState R) {B : ℕ} (hBank : ∀ r, BernsteinRatHeight (s.bank r) B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (routine solver (addWeighted field)).Runs (memory solver s) (memory solver (sequenceResult (addWeighted field) s))
      (3 * stepBudget solver (8 * (B + 1)) + 1) := by
  have trace := ReducerThresholds.shortSequenceFits (addWeighted field) s hBank hHeld
    (B := 8 * (B + 1)) (by rw [addWeighted_length]; rfl)
  simpa only [addWeighted_length] using sequenceInPolynomialTime solver (addWeighted field) s trace

inductive FinishField where
  | output | two | alphabetSize | joint | col | row
  deriving DecidableEq

/-- Combine the three finished entropy sums with the cut-set scaling factor. -/
def finishCutSet (field : FinishField ↪ R) : List (Instruction R) :=
  [⟨.mul, field .two, field .joint, field .output⟩,
    ⟨.sub, field .output, field .col, field .output⟩,
    ⟨.sub, field .output, field .row, field .output⟩,
    ⟨.mul, field .alphabetSize, field .output, field .output⟩]

omit [DecidableEq R] in
@[simp] theorem finishCutSet_length (field : FinishField ↪ R) : (finishCutSet field).length = 4 := rfl

@[simp] theorem finishCutSet_value (field : FinishField ↪ R) (s : RegisterState R) :
    (sequenceResult (finishCutSet field) s).bank (field .output) = s.bank (field .alphabetSize) *
      (s.bank (field .two) * s.bank (field .joint) - s.bank (field .col) - s.bank (field .row)) := by
  have ha := field.injective.ne (show FinishField.alphabetSize ≠ .output by decide)
  have hc := field.injective.ne (show FinishField.col ≠ .output by decide)
  have hr := field.injective.ne (show FinishField.row ≠ .output by decide)
  simp [sequenceResult, finishCutSet, RegisterState.next, Instruction.execute, Function.update,
    AtanhOperation.eval, ha, hc, hr]

theorem finishCutSet_exact (field : FinishField ↪ R) (I : RationalTwoWayInput) (s : RegisterState R)
    (hsize : s.bank (field .alphabetSize) = (I.k * I.l : ℕ)) (htwo : s.bank (field .two) = 2)
    (hJoint : s.bank (field .joint) = finiteEntropyUpper (binaryPrecision (I.tolerance / 32))
      (rationalJoint (uniformRationalJoint I.p)))
    (hCol : s.bank (field .col) = finiteEntropyLower (binaryPrecision (I.tolerance / 32))
      (rationalCol (uniformRationalJoint I.p)))
    (hRow : s.bank (field .row) = finiteEntropyLower (binaryPrecision (I.tolerance / 32))
      (rationalRow (uniformRationalJoint I.p))) :
    (sequenceResult (finishCutSet field) s).bank (field .output) = cutSetApproximation I.tolerance I.p := by
  simp [finishCutSet_value, hsize, htwo, hJoint, hCol, hRow, cutSetApproximation, cutSetConstantUpper,
    residualEntropyUpper, Nat.cast_mul]

/-- The terminal cut-set field is written by four checked rational instructions. -/
def finishCutSetInTime [Fintype R] (solver : KhachiyanBinarySolver) (field : FinishField ↪ R)
    (s : RegisterState R) {B : ℕ} (hBank : ∀ r, BernsteinRatHeight (s.bank r) B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (routine solver (finishCutSet field)).Runs (memory solver s)
      (memory solver (sequenceResult (finishCutSet field) s)) (4 * stepBudget solver (16 * (B + 1)) + 1) := by
  have trace := ReducerThresholds.shortSequenceFits (finishCutSet field) s hBank hHeld
    (B := 16 * (B + 1)) (by rw [finishCutSet_length]; rfl)
  simpa only [finishCutSet_length] using sequenceInPolynomialTime solver (finishCutSet field) s trace

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyAccumulate
