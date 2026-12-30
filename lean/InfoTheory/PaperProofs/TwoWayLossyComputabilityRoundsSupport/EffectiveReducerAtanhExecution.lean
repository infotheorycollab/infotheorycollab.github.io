import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerAtanhLoop

/-! # Timed lower endpoint and tail of the finite rational atanh series -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhLoop

open RationalRegisters RationalPrimitiveTemplate

/-- The input stage loads the original mantissa, truncation count, and tiny constants. -/
def inputBank (q : ℚ) (terms : ℕ) : Register → ℚ
  | .remaining => terms
  | .one | .denominator => 1
  | .two => 2
  | .oddPower => q
  | .square | .sum | .term => 0

def initializeSeries : List (Instruction Register) :=
  [⟨.sub, .oddPower, .one, .term⟩,
    ⟨.add, .oddPower, .one, .square⟩,
    ⟨.div, .term, .square, .oddPower⟩,
    ⟨.mul, .oddPower, .oddPower, .square⟩,
    ⟨.sub, .one, .one, .term⟩]

def finish : List (Instruction Register) :=
  [⟨.sub, .one, .square, .square⟩,
    ⟨.mul, .denominator, .square, .denominator⟩,
    ⟨.mul, .two, .oddPower, .oddPower⟩,
    ⟨.div, .oddPower, .denominator, .term⟩,
    ⟨.mul, .two, .sum, .sum⟩]

@[simp] theorem initialize_length : initializeSeries.length = 5 := rfl
@[simp] theorem finish_length : finish.length = 5 := rfl

def initializedHeld : Bool → List Bool := operands (encodeRational 1) (encodeRational 1)

@[simp] theorem initialize_value (q : ℚ) (terms : ℕ) (held : Bool → List Bool) :
    sequenceResult initializeSeries (⟨inputBank q terms, held⟩ : RegisterState Register) =
      state q terms terms initializedHeld := by
  change RegisterState.mk _ _ = RegisterState.mk _ _
  rw [RegisterState.mk.injEq]
  constructor
  · funext r
    cases r <;> simp [RegisterState.next, Instruction.execute,
      Function.update, inputBank, bank, visited, AtanhOperation.eval, atanhArgument, pow_two]
  · simp [RegisterState.next, Instruction.execute,
      Function.update, inputBank, initializedHeld]

/-- The tail and lower endpoint are stored in the two designated output registers. -/
def atanhResult (q : ℚ) (terms : ℕ) : RegisterState Register :=
  sequenceResult finish (state q terms 0 initializedHeld)

@[simp] theorem result_sum (q : ℚ) (terms : ℕ) :
    (atanhResult q terms).bank .sum = atanhLogLower terms q := by
  simpa [atanhResult, finish, sequenceResult, RegisterState.next, Instruction.execute,
    Function.update, AtanhOperation.eval, state, bank] using (seriesOutput q terms initializedHeld).1

@[simp] theorem result_tail (q : ℚ) (terms : ℕ) :
    (atanhResult q terms).bank .term = atanhLogTail terms q := by
  simp [atanhResult, finish, sequenceResult, RegisterState.next, Instruction.execute,
    Function.update, state, bank, visited, AtanhOperation.eval, atanhLogTail]

private theorem input_height {q : ℚ} {B : ℕ} (hQ : BernsteinRatHeight q B) (terms : ℕ) :
    ∀ r, BernsteinRatHeight (inputBank q terms r) (visitHeight B terms) := by
  have hB₁ : 2 * B + 3 ≤ atanhTermHeight B terms := by
    unfold atanhTermHeight
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (2 * B + 3) (show 1 ≤ 2 * terms + 1 by omega)
  have hB₂ : 2 * terms + 1 ≤ atanhTermHeight B terms := by
    unfold atanhTermHeight
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (2 * terms + 1) (show 1 ≤ 2 * B + 3 by omega)
  intro r
  cases r
  · exact (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := terms)).le).mono (by unfold visitHeight; omega)
  · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · exact (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (by unfold visitHeight; omega)
  · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
  · exact hQ.mono (by unfold visitHeight; omega)
  all_goals exact BernsteinRatHeight.zero.mono (Nat.zero_le _)

private theorem initializedHeld_length (B terms : ℕ) :
    ∀ side, (initializedHeld side).length ≤ 4 * visitHeight B terms + 7 := by
  intro side
  cases side <;>
    simpa [initializedHeld, operands, encodeRational_length, bernsteinRatBitLength] using
      (BernsteinRatHeight.one.mono (Nat.zero_le (visitHeight B terms))).bitLength_le

def atanhRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  (routine solver initializeSeries).followedBy ((seriesRoutine solver).followedBy (routine solver finish))

/-- The range-reduced input and canonical truncation count feed one finite
machine for both endpoints. All arithmetic calls and visited widths are bounded. -/
def atanhInTime (solver : KhachiyanBinarySolver) {q : ℚ} {B : ℕ} (hQ : BernsteinRatHeight q B)
    (terms : ℕ) (held : Bool → List Bool) (hHeld : ∀ side, (held side).length ≤ 4 * visitHeight B terms + 7) :
    let cap := 32 * (visitHeight B terms + 1)
    let step := 5 * stepBudget solver cap + 1
    (atanhRoutine solver).Runs (memory solver ⟨inputBank q terms, held⟩)
      (memory solver (atanhResult q terms)) (step + ((terms * (2 + step) + 2) + step)) := by
  let width := visitHeight B terms
  let cap := 32 * (width + 1)
  let start : RegisterState Register := ⟨inputBank q terms, held⟩
  have hInit := ReducerThresholds.shortSequenceFits initializeSeries start (input_height hQ terms) hHeld
    (B := cap) (by rw [initialize_length]; rfl)
  have hRunInit := sequenceInPolynomialTime solver initializeSeries start hInit
  have hLoop := seriesInTime solver hQ terms initializedHeld (initializedHeld_length B terms)
  have hFinish := ReducerThresholds.shortSequenceFits finish (state q terms 0 initializedHeld)
    (bank_height hQ (Nat.zero_le terms)) (held_bound (Nat.zero_le terms) initializedHeld (initializedHeld_length B terms))
    (B := cap) (by rw [finish_length]; rfl)
  have hRunFinish := sequenceInPolynomialTime solver finish (state q terms 0 initializedHeld) hFinish
  change (routine solver initializeSeries).Runs (memory solver start)
    (memory solver (sequenceResult initializeSeries ⟨inputBank q terms, held⟩)) _ at hRunInit
  rw [initialize_value] at hRunInit
  simpa only [initialize_length, finish_length, atanhRoutine, atanhResult, start, cap, width] using
    Routine.followedByInTime _ _ hRunInit (Routine.followedByInTime _ _ hLoop hRunFinish)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhLoop
