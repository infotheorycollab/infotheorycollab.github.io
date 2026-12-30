import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget

/-! # Initialize and advance the counted LP field iterator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldCounter

inductive Register where
  | variables | constraints | one | stride | total | remaining | ordinal | offset | reverseOffset
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.variables, .constraints, .one, .stride, .total, .remaining, .ordinal, .offset, .reverseOffset},
    by intro r; cases r <;> simp⟩

def initializeCounter : List (Instruction Register) :=
  [⟨.add, .variables, .one, .stride⟩, ⟨.mul, .constraints, .stride, .total⟩,
    ⟨.add, .variables, .total, .total⟩, ⟨.mul, .total, .one, .remaining⟩,
    ⟨.sub, .one, .one, .ordinal⟩]

def offsets : List (Instruction Register) :=
  [⟨.sub, .ordinal, .variables, .offset⟩, ⟨.sub, .variables, .ordinal, .reverseOffset⟩]

def advance : List (Instruction Register) :=
  [⟨.sub, .remaining, .one, .remaining⟩, ⟨.add, .ordinal, .one, .ordinal⟩]

theorem initialize_exact (lp : EncodedRationalLP) (s : RegisterState Register)
    (vars : s.bank .variables = (lp.numVariables : ℚ)) (rows : s.bank .constraints = (lp.numConstraints : ℚ))
    (one : s.bank .one = 1) :
    let out := (sequenceResult initializeCounter s).bank
    out .stride = (lp.numVariables : ℚ) + 1 ∧ out .total = (lp.entries.length : ℚ) ∧
      out .remaining = (lp.entries.length : ℚ) ∧ out .ordinal = 0 := by
  rw [EncodedRationalLP.entries_length]
  push_cast
  simp [initializeCounter, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, vars, rows, one]

theorem offsets_exact (s : RegisterState Register) {V i : ℕ} (variableCount : s.bank .variables = (V : ℚ))
    (ordinal : s.bank .ordinal = (i : ℚ)) :
    let out := (sequenceResult offsets s).bank
    out .offset = (i : ℚ) - V ∧ out .reverseOffset = (V : ℚ) - i := by
  simp [offsets, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, variableCount, ordinal]

/-- The induction invariant relates the ascending matrix ordinal to the
descending counter that drives the physical serializer loop. -/
theorem advance_exact (s : RegisterState Register) {i length : ℕ} (valid : i < length)
    (ordinal : s.bank .ordinal = (i : ℚ)) (remaining : s.bank .remaining = ((length - i : ℕ) : ℚ))
    (one : s.bank .one = 1) :
    let out := (sequenceResult advance s).bank
    out .ordinal = ((i + 1 : ℕ) : ℚ) ∧ out .remaining = ((length - (i + 1) : ℕ) : ℚ) := by
  have next : length - (i + 1) = (length - i) - 1 := by omega
  have positive : 1 ≤ length - i := by omega
  simp [advance, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, ordinal, remaining, one, next,
    Nat.cast_sub positive]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldCounter
