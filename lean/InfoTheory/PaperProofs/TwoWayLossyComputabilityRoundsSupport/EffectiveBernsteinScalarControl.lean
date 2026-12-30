import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalProductExecution

/-! # Finite register control with exact Bernstein product calls -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open TimedTransducer

/-- Products read the counter from the canonical bank and share all its tapes. -/
inductive BernsteinInstruction (R : Type) where
  | arithmetic (instruction : Instruction R)
  | power (slot : ProductTrace.Field ↪ R)
  | factorial (slot : ProductTrace.Field ↪ R)

namespace BernsteinInstruction

variable {R : Type} [DecidableEq R] [Fintype R]

def counter (slot : ProductTrace.Field ↪ R) (state : RegisterState R) : ℕ :=
  (state.bank (slot .counter)).num.toNat

omit [DecidableEq R] [Fintype R] in
theorem counter_eq (slot : ProductTrace.Field ↪ R) (state : RegisterState R) {n : ℕ}
    (h : state.bank (slot .counter) = (n : ℚ)) : counter slot state = n := by
  simp [counter, h]

/-- Use the actual state emitted by each subroutine, including its operand copies. -/
def execute : BernsteinInstruction R → RegisterState R → RegisterState R
  | .arithmetic instruction, state => state.next instruction
  | .power slot, state => ProductTrace.stateAfter (ProductTrace.code slot .base) state (counter slot state)
  | .factorial slot, state =>
    ProductTrace.stateAfter (ProductTrace.code slot .counter) state (counter slot state)

theorem execute_power_bank (slot : ProductTrace.Field ↪ R) (state : RegisterState R) (n : ℕ)
    (hCounter : state.bank (slot .counter) = (n : ℚ)) (hAcc : state.bank (slot .accumulator) = 1)
    (hOne : state.bank (slot .one) = 1) :
    (execute (.power slot) state).bank = ProductTrace.powerBank slot state.bank n 0 := by
  have start : state.bank = ProductTrace.powerBank slot state.bank n n := by
    unfold ProductTrace.powerBank ProductTrace.bank
    rw [Nat.sub_self, pow_zero, ← hAcc, Function.update_eq_self, ← hCounter, Function.update_eq_self]
  simp only [execute, counter_eq slot state hCounter]
  exact ProductTrace.final_bank slot .base state (ProductTrace.powerBank slot state.bank n) n start
    (fun _ hi => ProductTrace.power_next slot state.bank hOne hi)

theorem execute_factorial_bank (slot : ProductTrace.Field ↪ R) (state : RegisterState R) (n : ℕ)
    (hCounter : state.bank (slot .counter) = (n : ℚ)) (hAcc : state.bank (slot .accumulator) = 1)
    (hOne : state.bank (slot .one) = 1) :
    (execute (.factorial slot) state).bank = ProductTrace.factorialBank slot state.bank n 0 := by
  have start : state.bank = ProductTrace.factorialBank slot state.bank n n := by
    unfold ProductTrace.factorialBank ProductTrace.bank
    rw [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, ← hAcc, Function.update_eq_self,
      ← hCounter, Function.update_eq_self]
  simp only [execute, counter_eq slot state hCounter]
  exact ProductTrace.final_bank slot .counter state (ProductTrace.factorialBank slot state.bank n) n start
    (fun _ hi => ProductTrace.factorial_next slot state.bank hOne hi)

def compile (solver : KhachiyanBinarySolver) : BernsteinInstruction R → Routine (Alphabet solver R)
  | .arithmetic instruction => compileInstruction solver instruction
  | .power slot => ProductTrace.machineRoutine solver slot .base
  | .factorial slot => ProductTrace.machineRoutine solver slot .counter

def width (maxCount operandHeight : ℕ) : ℕ :=
  2 * ((maxCount + 1) * operandHeight) + 1

private theorem width_mono {count maxCount B : ℕ} (h : count ≤ maxCount) :
    (count + 1) * B + (count + 1) * B + 1 ≤ width maxCount B := by
  have hWidth := Nat.mul_le_mul_right B (Nat.add_le_add_right h 1)
  unfold width
  omega

private theorem budget_mono (solver : KhachiyanBinarySolver) {B C : ℕ} (h : B ≤ C) :
    stepBudget solver B ≤ stepBudget solver C := by
  unfold stepBudget
  gcongr

def ProductFits (maxCount B : ℕ) (slot : ProductTrace.Field ↪ R) (state : RegisterState R) : Prop :=
  let n := counter slot state
  n ≤ maxCount ∧ state.bank (slot .counter) = (n : ℚ) ∧ state.bank (slot .accumulator) = 1 ∧
    state.bank (slot .one) = 1 ∧ n ≤ 2 ^ B ∧ (∀ r, BernsteinRatHeight (state.bank r) B) ∧
    ProductTrace.HeldFits (((n + 1) * B) + ((n + 1) * B) + 1) state

/-- The limits are uniform over a fixed program. Each count and operand is
constrained at the state that the instruction actually receives. -/
def FitsAt (maxCount B : ℕ) : BernsteinInstruction R → RegisterState R → Prop
  | .arithmetic instruction, state => Fits (width maxCount B) instruction state
  | .power slot, state => ProductFits maxCount B slot state
  | .factorial slot, state => ProductFits maxCount B slot state

def phaseBudget (solver : KhachiyanBinarySolver) (maxCount operandHeight : ℕ) : ℕ :=
  let cost := stepBudget solver (width maxCount operandHeight)
  cost + maxCount * (2 + (2 * cost + 1)) + 2

private theorem productBudget_le (solver : KhachiyanBinarySolver) {n maxCount B : ℕ}
    (hn : n ≤ maxCount) :
    let W := (n + 1) * B
    n * (2 + (2 * stepBudget solver (W + W + 1) + 1)) + 2 ≤ phaseBudget solver maxCount B := by
  dsimp only
  have hCost := budget_mono solver (width_mono (B := B) hn)
  have hLoop : n * (2 + (2 * stepBudget solver ((n + 1) * B + (n + 1) * B + 1) + 1)) ≤
      maxCount * (2 + (2 * stepBudget solver (width maxCount B) + 1)) := by gcongr
  unfold phaseBudget
  dsimp only
  omega

def inTime (solver : KhachiyanBinarySolver) (instruction : BernsteinInstruction R)
    (state : RegisterState R) {maxCount B : ℕ} (h : FitsAt maxCount B instruction state) :
    (compile solver instruction).Runs (memory solver state) (memory solver (execute instruction state))
      (phaseBudget solver maxCount B) := by
  cases instruction with
  | arithmetic op =>
    have hf : Fits (width maxCount B) op state := h
    apply enlargeTime (instructionInTime solver op state hf.1 hf.2.1)
    exact (instructionCost_le solver hf).trans (by unfold phaseBudget; dsimp only; omega)
  | power slot =>
    let n := counter slot state
    change ProductFits maxCount B slot state at h
    obtain ⟨hn, hCounter, hAcc, one, count, height, held⟩ := h
    have start : state.bank = ProductTrace.powerBank slot state.bank n n := by
      unfold ProductTrace.powerBank ProductTrace.bank
      rw [Nat.sub_self, pow_zero, ← hAcc, Function.update_eq_self, ← hCounter, Function.update_eq_self]
    have run := ProductTrace.powerInTime solver slot state state.bank n B start one count height held
    exact enlargeTime run (productBudget_le solver (B := B) hn)
  | factorial slot =>
    let n := counter slot state
    change ProductFits maxCount B slot state at h
    obtain ⟨hn, hCounter, hAcc, one, count, height, held⟩ := h
    have start : state.bank = ProductTrace.factorialBank slot state.bank n n := by
      unfold ProductTrace.factorialBank ProductTrace.bank
      rw [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, ← hAcc, Function.update_eq_self,
        ← hCounter, Function.update_eq_self]
    have run := ProductTrace.factorialInTime solver slot state state.bank n B start one count height held
    exact enlargeTime run (productBudget_le solver (B := B) hn)

/-- Run any fixed array of scalar arithmetic and product calls with a bound on their exact traces. -/
def sequenceInTime (solver : KhachiyanBinarySolver) (ops : List (BernsteinInstruction R))
    (initial : RegisterState R) {maxCount B : ℕ}
    (trace : Routine.validTrace execute (FitsAt maxCount B) ops initial) :
    (Routine.sequence (compile solver) ops).Runs (memory solver initial)
      (memory solver (ops.foldl (fun s op => execute op s) initial))
      (ops.length * phaseBudget solver maxCount B + 1) := by
  have run := Routine.sequenceInTime (compile solver) (memory solver) execute
    (fun _ _ => phaseBudget solver maxCount B) (FitsAt maxCount B)
    (fun op s h => inTime solver op s h) ops initial trace
  exact enlargeTime run (Routine.sequenceCost_le execute (fun _ _ => phaseBudget solver maxCount B)
    (FitsAt maxCount B) (phaseBudget solver maxCount B) (fun _ _ _ => le_rfl) ops initial trace)

end BernsteinInstruction

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
