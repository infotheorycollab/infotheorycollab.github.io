import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalProductTrace
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence

/-! # Timed powers and factorials on shared rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.ProductTrace

variable {R : Type} [DecidableEq R]

/-- The abstract register and scratch contents after `steps` completed visits. -/
def stateAfter (ops : List (Instruction R)) (s : RegisterState R) : ℕ → RegisterState R
  | 0 => s
  | steps + 1 => sequenceResult ops (stateAfter ops s steps)

private theorem trace_bank (ops : List (Instruction R)) (s : RegisterState R)
    (expected : ℕ → R → ℚ) (n : ℕ) (start : s.bank = expected n)
    (step : ∀ i < n, ops.foldl (fun b op => op.execute b) (expected (i + 1)) = expected i)
    (steps : ℕ) (hSteps : steps ≤ n) :
    (stateAfter ops s steps).bank = expected (n - steps) := by
  induction steps with
  | zero => simpa [stateAfter] using start
  | succ steps ih =>
    have hlt : n - (steps + 1) < n := by omega
    have heq : n - steps = n - (steps + 1) + 1 := by omega
    rw [stateAfter, sequenceResult_bank, ih (by omega), heq, step _ hlt]

def HeldFits (B : ℕ) (s : RegisterState R) : Prop :=
  ∀ side, (s.held side).length ≤ 4 * B + 7

private theorem next_held {s : RegisterState R} {B : ℕ}
    (hBank : ∀ r, BernsteinRatHeight (s.bank r) B) (op : Instruction R) : HeldFits B (s.next op) := by
  intro side
  cases side
  · simpa [RegisterState.next, RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using
      (hBank op.left).bitLength_le
  · simpa [RegisterState.next, RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using
      (hBank op.right).bitLength_le

private theorem next_height {s : RegisterState R} {B : ℕ}
    (hBank : ∀ r, BernsteinRatHeight (s.bank r) B) (op : Instruction R) (r : R) :
    BernsteinRatHeight ((s.next op).bank r) (B + B + 1) := by
  by_cases h : r = op.destination
  · subst r
    have hInputs : AtanhArithmeticStep.InputsFit B ⟨op.op, s.bank op.left, s.bank op.right⟩ :=
      ⟨hBank op.left, hBank op.right⟩
    simpa [RegisterState.next, AtanhArithmeticStep.value] using hInputs.value
  · simpa [RegisterState.next, op.execute_other s.bank h] using (hBank r).mono (by omega)

private theorem visit_fits (slot : Field ↪ R) (factor : Field) {s : RegisterState R} {B : ℕ}
    (hBank : ∀ r, BernsteinRatHeight (s.bank r) B) (held : HeldFits (B + B + 1) s) :
    Routine.validTrace (fun op s => s.next op) (Fits (B + B + 1)) (code slot factor) s ∧
      HeldFits (B + B + 1) (sequenceResult (code slot factor) s) := by
  let mul : Instruction R := ⟨.mul, slot .accumulator, slot factor, slot .accumulator⟩
  let dec : Instruction R := ⟨.sub, slot .counter, slot .one, slot .counter⟩
  have hMulBank : ∀ r, BernsteinRatHeight ((s.next mul).bank r) (B + B + 1) := next_height hBank mul
  have hMulHeld : HeldFits (B + B + 1) (s.next mul) := fun side =>
    (next_held hBank mul side).trans (by omega)
  have hStartBank (r : R) : BernsteinRatHeight (s.bank r) (B + B + 1) := (hBank r).mono (by omega)
  exact ⟨⟨⟨hStartBank _, hStartBank _, hStartBank _, held⟩,
      ⟨hMulBank _, hMulBank _, hMulBank _, hMulHeld⟩, trivial⟩, next_held hMulBank dec⟩

variable [Fintype R]

/-- The repeated multiply/decrement routine, with its counter in the persistent register bank. -/
def machineRoutine (solver : KhachiyanBinarySolver) (slot : Field ↪ R) (factor : Field) :
    Routine (Alphabet solver R) :=
  CountedLoop.routine (RationalRegisters.routine solver (code slot factor))
    (RationalRegisters.slot (slot .counter)) (Equiv.refl Bool)

/-- Refine the exact product trace to the fixed finite-stack control. Its
running time charges two rational instructions and two control steps per visit. -/
def machineInTime (solver : KhachiyanBinarySolver) (slot : Field ↪ R) (factor : Field)
    (initial : RegisterState R) (expected : ℕ → R → ℚ) (n B : ℕ)
    (start : initial.bank = expected n) (initialHeld : HeldFits (B + B + 1) initial)
    (counter : ∀ i ≤ n, expected i (slot .counter) = (i : ℚ))
    (step : ∀ i < n, (code slot factor).foldl (fun b op => op.execute b) (expected (i + 1)) = expected i)
    (height : ∀ i ≤ n, ∀ r, BernsteinRatHeight (expected i r) B) :
    (machineRoutine solver slot factor).Runs (memory solver initial)
      (memory solver (stateAfter (code slot factor) initial n))
      (n * (2 + (2 * stepBudget solver (B + B + 1) + 1)) + 2) := by
  let ops := code slot factor
  let remaining (i : ℕ) := stateAfter ops initial (n - i)
  have remaining_bank (i : ℕ) (hi : i ≤ n) : (remaining i).bank = expected i := by
    have hi' : n - i ≤ n := by omega
    have h := trace_bank ops initial expected n start step (n - i) hi'
    have heq : n - (n - i) = i := by omega
    simpa [remaining, heq] using h
  have held (j : ℕ) (hj : j ≤ n) : HeldFits (B + B + 1) (stateAfter ops initial j) := by
    induction j with
    | zero => exact initialHeld
    | succ j ih =>
      have hBank := trace_bank ops initial expected n start step j (by omega)
      have hWidth : ∀ r, BernsteinRatHeight ((stateAfter ops initial j).bank r) B := by
        rw [hBank]
        exact height (n - j) (by omega)
      exact (visit_fits slot factor hWidth (ih (by omega))).2
  have words (i : ℕ) (hi : i ≤ n) :
      memory solver (remaining i) (RationalRegisters.slot (slot .counter)) =
        (encodeRational (i : ℚ)).map (Equiv.refl Bool).symm := by
    simp [remaining_bank i hi, counter i hi]
  have runs (i : ℕ) (hi : i < n) :
      (RationalRegisters.routine solver ops).Runs (memory solver (remaining (i + 1)))
        (memory solver (remaining i)) (2 * stepBudget solver (B + B + 1) + 1) := by
    have hBank : ∀ r, BernsteinRatHeight ((remaining (i + 1)).bank r) B := by
      rw [remaining_bank (i + 1) (by omega)]
      exact height (i + 1) (by omega)
    have hHeld := held (n - (i + 1)) (by omega)
    have hTrace := (visit_fits slot factor hBank hHeld).1
    have hr := sequenceInPolynomialTime solver ops (remaining (i + 1)) hTrace
    have heq : remaining i = sequenceResult ops (remaining (i + 1)) := by
      have hIndex : n - i = n - (i + 1) + 1 := by omega
      simp only [remaining, hIndex, stateAfter]
    rw [heq]
    exact hr
  have run := CountedLoop.inTime (RationalRegisters.routine solver ops)
    (RationalRegisters.slot (slot .counter)) (Equiv.refl Bool) (fun i => memory solver (remaining i))
    (fun _ => 2 * stepBudget solver (B + B + 1) + 1) n (2 * stepBudget solver (B + B + 1) + 1)
    words runs (fun _ _ => le_rfl)
  simpa [remaining, stateAfter, machineRoutine, ops] using run

theorem final_bank (slot : Field ↪ R) (factor : Field) (initial : RegisterState R)
    (expected : ℕ → R → ℚ) (n : ℕ) (start : initial.bank = expected n)
    (step : ∀ i < n, (code slot factor).foldl (fun b op => op.execute b) (expected (i + 1)) = expected i) :
    (stateAfter (code slot factor) initial n).bank = expected 0 := by
  simpa using trace_bank (code slot factor) initial expected n start step n le_rfl

/-- From the loaded base and counter, the machine computes the power on the accumulator tape. -/
def powerInTime (solver : KhachiyanBinarySolver) (slot : Field ↪ R) (initial : RegisterState R)
    (values : R → ℚ) (n B : ℕ) (start : initial.bank = powerBank slot values n n)
    (one : values (slot .one) = 1) (count : n ≤ 2 ^ B)
    (height : ∀ r, BernsteinRatHeight (values r) B)
    (held : HeldFits (((n + 1) * B) + ((n + 1) * B) + 1) initial) :
    let W := (n + 1) * B
    (machineRoutine solver slot .base).Runs (memory solver initial)
      (memory solver (stateAfter (code slot .base) initial n))
      (n * (2 + (2 * stepBudget solver (W + W + 1) + 1)) + 2) :=
  machineInTime solver slot .base initial (powerBank slot values n) n ((n + 1) * B) start held
    (fun i _ => bank_counter slot values i _) (fun _ hi => power_next slot values one hi)
    (fun _ hi r => powerBank_height slot values hi count height r)

theorem power_accumulator (slot : Field ↪ R) (initial : RegisterState R) (values : R → ℚ)
    (n : ℕ) (start : initial.bank = powerBank slot values n n) (one : values (slot .one) = 1) :
    (stateAfter (code slot .base) initial n).bank (slot .accumulator) = values (slot .base) ^ n := by
  rw [final_bank slot .base initial (powerBank slot values n) n start (fun _ => power_next slot values one),
    power_final]

/-- With the counter as the factor, the same timed loop computes the factorial. -/
def factorialInTime (solver : KhachiyanBinarySolver) (slot : Field ↪ R) (initial : RegisterState R)
    (values : R → ℚ) (n B : ℕ) (start : initial.bank = factorialBank slot values n n)
    (one : values (slot .one) = 1) (count : n ≤ 2 ^ B)
    (height : ∀ r, BernsteinRatHeight (values r) B)
    (held : HeldFits (((n + 1) * B) + ((n + 1) * B) + 1) initial) :
    let W := (n + 1) * B
    (machineRoutine solver slot .counter).Runs (memory solver initial)
      (memory solver (stateAfter (code slot .counter) initial n))
      (n * (2 + (2 * stepBudget solver (W + W + 1) + 1)) + 2) :=
  machineInTime solver slot .counter initial (factorialBank slot values n) n ((n + 1) * B) start held
    (fun i _ => bank_counter slot values i _) (fun _ hi => factorial_next slot values one hi)
    (fun _ hi r => factorialBank_height slot values hi count height r)

theorem factorial_accumulator (slot : Field ↪ R) (initial : RegisterState R) (values : R → ℚ)
    (n : ℕ) (start : initial.bank = factorialBank slot values n n) (one : values (slot .one) = 1) :
    (stateAfter (code slot .counter) initial n).bank (slot .accumulator) = (n.factorial : ℚ) := by
  rw [final_bank slot .counter initial (factorialBank slot values n) n start
    (fun _ => factorial_next slot values one), factorial_final]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.ProductTrace
