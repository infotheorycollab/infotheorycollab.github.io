import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBudgets
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Exact register program for the effective distortion thresholds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds

open RationalRegisters

/-- The original source supplies the scalar inputs. Only the three work
registers are overwritten by the fixed arithmetic program. -/
inductive Register where
  | alphabetSize | sourceMinimum | distortionMinimum | cap | tolerance | zeroCount
  | two | three | four | six
  | powerWork | denominatorWork | candidate
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.alphabetSize, .sourceMinimum, .distortionMinimum, .cap, .tolerance, .zeroCount, .two, .three,
    .four, .six, .powerWork, .denominatorWork, .candidate}, by intro r; cases r <;> simp⟩

def loaded (K pmin dmin cap γ : ℚ) (J : ℕ) : Register → ℚ
  | .alphabetSize => K
  | .sourceMinimum => pmin
  | .distortionMinimum => dmin
  | .cap => cap
  | .tolerance => γ
  | .zeroCount => J
  | .two => 2
  | .three => 3
  | .four => 4
  | .six => 6
  | .powerWork | .denominatorWork | .candidate => 0

/-- Exact rational relaxation candidate and its difference from the cap. A
branch on the sign of the latter selects the minimum. -/
def instructions : List (Instruction Register) :=
  [⟨.add, .three, .alphabetSize, .powerWork⟩,
    ⟨.mul, .two, .powerWork, .powerWork⟩,
    ⟨.add, .six, .powerWork, .powerWork⟩,
    ⟨.mul, .four, .powerWork, .powerWork⟩,
    ⟨.div, .tolerance, .powerWork, .powerWork⟩,
    ⟨.mul, .powerWork, .powerWork, .powerWork⟩,
    ⟨.mul, .powerWork, .powerWork, .powerWork⟩,
    ⟨.mul, .alphabetSize, .alphabetSize, .denominatorWork⟩,
    ⟨.mul, .zeroCount, .denominatorWork, .denominatorWork⟩,
    ⟨.mul, .sourceMinimum, .distortionMinimum, .candidate⟩,
    ⟨.div, .candidate, .denominatorWork, .candidate⟩,
    ⟨.mul, .candidate, .powerWork, .candidate⟩,
    ⟨.sub, .candidate, .cap, .denominatorWork⟩]

theorem instructions_length : instructions.length = 13 := rfl

def result (K pmin dmin cap γ : ℚ) (J : ℕ) : Register → ℚ :=
  instructions.foldl (fun bank i => i.execute bank) (loaded K pmin dmin cap γ J)

private def exactCandidate (K pmin dmin γ : ℚ) (J : ℕ) : ℚ :=
  pmin * dmin / ((J : ℚ) * K ^ 2) * (γ / (4 * zeroFaceRepairFactor K)) ^ 4

theorem result_candidate (K pmin dmin cap γ : ℚ) (J : ℕ) :
    result K pmin dmin cap γ J .candidate = exactCandidate K pmin dmin γ J := by
  simp [result, instructions, Instruction.execute, Function.update, loaded, AtanhOperation.eval,
    exactCandidate, zeroFaceRepairFactor]
  ring

theorem result_difference (K pmin dmin cap γ : ℚ) (J : ℕ) :
    result K pmin dmin cap γ J .denominatorWork =
      result K pmin dmin cap γ J .candidate - cap := by
  simp [result, instructions, Instruction.execute, Function.update, loaded, AtanhOperation.eval]

theorem result_cap (K pmin dmin cap γ : ℚ) (J : ℕ) :
    result K pmin dmin cap γ J .cap = cap := by
  simp [result, instructions, Instruction.execute, Function.update, loaded]

/-- Read either the cap or the exact candidate by inspecting the sign of their
difference. The selected word equals the manuscript's specified relaxation. -/
def selected (K pmin dmin cap γ : ℚ) (J : ℕ) : ℚ :=
  let bank := result K pmin dmin cap γ J
  if bank .denominatorWork < 0 then bank .candidate else bank .cap

theorem selected_eq (K pmin dmin cap γ : ℚ) (J : ℕ) :
    selected K pmin dmin cap γ J = zeroFaceRelaxation K pmin dmin cap γ J := by
  dsimp only [selected, zeroFaceRelaxation]
  rw [result_difference, result_candidate, result_cap]
  simp only [sub_lt_zero, exactCandidate]
  split_ifs with h
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (le_of_not_gt h)).symm

/-- Feed the decoded original scalars into the active-face arithmetic. The
finite zero flags replace only the zero thresholds with the selected relaxation. -/
def targets (I : RationalTwoWayInput) : ℚ × ℚ :=
  let J := rationalHardZeroCount I.D
  let t := if J = 0 then 1 else
    selected (I.k * I.l : ℕ) I.pmin I.dmin I.relaxationCap I.tolerance J
  rationalRelaxDistortion I.D t

theorem targets_eq (I : RationalTwoWayInput) : targets I = I.interiorBudget := by
  simp [targets, RationalTwoWayInput.interiorBudget, RationalTwoWayInput.relaxationStep, selected_eq]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds
