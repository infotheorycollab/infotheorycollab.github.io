import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecision
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution

/-! # Timed combination of the two rational atanh expansions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLogRatios

open RationalRegisters

inductive Register where
  | reduction | lower | upper | lowerTwo | tailTwo
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.reduction, .lower, .upper, .lowerTwo, .tailTwo}, by intro r; cases r <;> simp⟩

/-- The input bank contains the positive reduction count and both atanh intervals. -/
def input (reduction lower tail lowerTwo tailTwo : ℚ) : Register → ℚ
  | .reduction => reduction
  | .lower => lower
  | .upper => tail
  | .lowerTwo => lowerTwo
  | .tailTwo => tailTwo

/-- Form both raw base-two bounds. The original reduction count is preserved. -/
def instructions : List (Instruction Register) :=
  [⟨.add, .lowerTwo, .tailTwo, .tailTwo⟩,
    ⟨.add, .lower, .upper, .upper⟩,
    ⟨.div, .lower, .tailTwo, .lower⟩,
    ⟨.div, .upper, .lowerTwo, .upper⟩,
    ⟨.sub, .lower, .reduction, .lower⟩,
    ⟨.sub, .upper, .reduction, .upper⟩]

@[simp] theorem instructions_length : instructions.length = 6 := rfl

def result (n lo tail loTwo tailTwo : ℚ) (held : Bool → List Bool) : RegisterState Register :=
  sequenceResult instructions ⟨input n lo tail loTwo tailTwo, held⟩

@[simp] theorem result_lower (n lo tail loTwo tailTwo : ℚ) (held : Bool → List Bool) :
    (result n lo tail loTwo tailTwo held).bank .lower = lo / (loTwo + tailTwo) - n := by
  simp [result, instructions, sequenceResult, RegisterState.next, Instruction.execute, Function.update,
    input, AtanhOperation.eval]

@[simp] theorem result_upper (n lo tail loTwo tailTwo : ℚ) (held : Bool → List Bool) :
    (result n lo tail loTwo tailTwo held).bank .upper = (lo + tail) / loTwo - n := by
  simp [result, instructions, sequenceResult, RegisterState.next, Instruction.execute, Function.update,
    input, AtanhOperation.eval]

/-- The ratio and exponent operations take six checked rational-machine calls. -/
def ratiosInTime (solver : KhachiyanBinarySolver) (n lo tail loTwo tailTwo : ℚ) (held : Bool → List Bool)
    {B : ℕ} (hn : BernsteinRatHeight n B) (hl : BernsteinRatHeight lo B) (ht : BernsteinRatHeight tail B)
    (h₂ : BernsteinRatHeight loTwo B) (ht₂ : BernsteinRatHeight tailTwo B)
    (hHeld : ∀ side, (held side).length ≤ 4 * B + 7) :
    (routine solver instructions).Runs (memory solver ⟨input n lo tail loTwo tailTwo, held⟩)
      (memory solver (result n lo tail loTwo tailTwo held))
      (6 * stepBudget solver (64 * (B + 1)) + 1) := by
  let start : RegisterState Register := ⟨input n lo tail loTwo tailTwo, held⟩
  have hBank (r : Register) : BernsteinRatHeight (start.bank r) B := by
    cases r
    · exact hn
    · exact hl
    · exact ht
    · exact h₂
    · exact ht₂
  have hTrace := ReducerThresholds.shortSequenceFits instructions start hBank hHeld
    (B := 64 * (B + 1)) (by rw [instructions_length]; rfl)
  simpa only [instructions_length, start, result] using sequenceInPolynomialTime solver instructions start hTrace

/-- Once the two raw results have been rounded outward, they are exactly the
endpoints used by the source-coding entropy estimator. -/
theorem roundedResult_exact (q : ℚ) (hq : 0 < q) (hOne : q ≤ 1) (bits : ℕ) (held : Bool → List Bool) :
    let terms := bits + 2
    let mantissa := q * (2 : ℚ) ^ binaryPrecision q
    let out := result (binaryPrecision q : ℚ) (atanhLogLower terms mantissa)
      (atanhLogTail terms mantissa) (atanhLogLower terms 2) (atanhLogTail terms 2) held
    ((⌊(2 : ℚ) ^ terms * out.bank .lower⌋ : ℚ) / (2 : ℚ) ^ terms,
      (⌈(2 : ℚ) ^ terms * out.bank .upper⌉ : ℚ) / (2 : ℚ) ^ terms) =
      (log2Lower bits q, log2Upper bits q) := by
  have hm : q * (2 : ℚ) ^ binaryPrecision q = binaryMantissa q := by
    have e := scaleUntilOne_mantissa (binaryPrecision q) hq hOne le_rfl
    rw [scaleUntilOne_exact (binaryPrecision q) hq le_rfl] at e
    exact congrArg Prod.snd e
  have hLog : Int.log 2 q = -(binaryPrecision q : ℤ) := by
    rw [Int.log_of_right_le_one _ hOne]
    rfl
  simp only [result_lower, result_upper, hm]
  change ((⌊_⌋ : ℚ) / _, (⌈_⌉ : ℚ) / _) =
    ((⌊(2 : ℚ) ^ (bits + 2) * ((Int.log 2 q : ℚ) + atanhLogLower (bits + 2) (binaryMantissa q) /
      (atanhLogLower (bits + 2) 2 + atanhLogTail (bits + 2) 2))⌋ : ℚ) / (2 : ℚ) ^ (bits + 2),
      (⌈(2 : ℚ) ^ (bits + 2) * ((Int.log 2 q : ℚ) + (atanhLogLower (bits + 2) (binaryMantissa q) +
        atanhLogTail (bits + 2) (binaryMantissa q)) / atanhLogLower (bits + 2) 2)⌉ : ℚ) / (2 : ℚ) ^ (bits + 2))
  simp only [hLog, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg, add_comm]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLogRatios
