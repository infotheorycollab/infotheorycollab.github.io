import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # Exact box coefficient and fixed right-hand sides of the Bernstein LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinBoxFields

inductive Register where
  | row | column | unsignedSide | one | two | rankDifference | output
  | upper | epsilon | eight | curvatureDenom | reward
  | joint | columnEntropy | rowEntropy | loss₁ | loss₂ | penalty₁ | penalty₂ | productWork
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.row, .column, .unsignedSide, .one, .two, .rankDifference, .output, .upper, .epsilon, .eight,
    .curvatureDenom, .reward, .joint, .columnEntropy, .rowEntropy, .loss₁, .loss₂, .penalty₁, .penalty₂,
    .productWork}, by intro x; cases x <;> simp⟩

instance (solver : KhachiyanBinarySolver) : DecidableEq (Stack solver Register) :=
  RegisterEmbedding.stackDecidableEq solver

private def compareRanks : List (Instruction Register) :=
  [⟨.sub, .row, .column, .rankDifference⟩, ⟨.sub, .one, .one, .output⟩]

private def writeSide : List (Instruction Register) :=
  [⟨.mul, .two, .unsignedSide, .output⟩, ⟨.sub, .output, .one, .output⟩]

def coefficientRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  (routine solver compareRanks).followedBy
    (OrderingGuard.routine (routine solver writeSide) (slot .rankDifference) (Equiv.refl Bool) OrderingGuard.isZero)

def coefficientOutput (s : RegisterState Register) : RegisterState Register :=
  let prepared := sequenceResult compareRanks s
  if prepared.bank .rankDifference = 0 then sequenceResult writeSide prepared else prepared

private theorem compareRanks_result (s : RegisterState Register) (r : Register) :
    (sequenceResult compareRanks s).bank r = if r = .output then 0
      else if r = .rankDifference then s.bank .row - s.bank .column else s.bank r := by
  simp [compareRanks, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_apply]

private theorem writeSide_result (s : RegisterState Register) :
    (sequenceResult writeSide s).bank .output = s.bank .two * s.bank .unsignedSide - s.bank .one := by
  simp [writeSide, sequenceResult_bank, Instruction.execute, AtanhOperation.eval]

/-- The output is the signed unit column selected by the box row. -/
theorem coefficient_exact {d n : ℕ} (row column : Fin ((n + 1) ^ d)) (side : Bool) (s : RegisterState Register)
    (rowWord : s.bank .row = (row.val : ℚ)) (columnWord : s.bank .column = (column.val : ℚ))
    (sideWord : s.bank .unsignedSide = if side then 1 else 0) (one : s.bank .one = 1) (two : s.bank .two = 2) :
    (coefficientOutput s).bank .output =
      if side then bernsteinUnitColumn (finFunctionFinEquiv.symm row) (finFunctionFinEquiv.symm column)
      else -(bernsteinUnitColumn (finFunctionFinEquiv.symm row) (finFunctionFinEquiv.symm column)) := by
  have test : (sequenceResult compareRanks s).bank .rankDifference = 0 ↔ row = column := by
    rw [compareRanks_result, ite_eq_right (by decide : Register.rankDifference ≠ .output), ite_eq_left rfl,
      rowWord, columnWord, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  by_cases equal : row = column
  · subst column
    rw [coefficientOutput, ite_eq_left (test.mpr rfl), writeSide_result]
    cases side <;> norm_num [compareRanks_result, one, two, sideWord, bernsteinUnitColumn]
  · have different : finFunctionFinEquiv.symm column ≠ finFunctionFinEquiv.symm row :=
      fun h => equal (finFunctionFinEquiv.symm.injective h).symm
    rw [coefficientOutput, ite_eq_right (fun h => equal (test.mp h))]
    simp [compareRanks_result, bernsteinUnitColumn, different]

def coefficientInTime (solver : KhachiyanBinarySolver) (s : RegisterState Register) {B : ℕ} (fit : BankFits B s) :
    (coefficientRoutine solver).Runs (memory solver s) (memory solver (coefficientOutput s))
      ((2 * stepBudget solver (listHeight 2 B) + 1) +
        (2 * stepBudget solver (listHeight 2 (listHeight 2 B)) + 1 + 3)) := by
  let prepared := sequenceResult compareRanks s
  have prepare := fixedListInTime solver compareRanks s fit
  have ready : BankFits (listHeight 2 B) prepared := (fixedList_bounds compareRanks s fit).2
  have write := fixedListInTime solver writeSide prepared ready
  have h := OrderingGuard.inTime (routine solver writeSide) (slot .rankDifference) (Equiv.refl Bool) OrderingGuard.isZero
    (before := memory solver prepared) (after := memory solver (sequenceResult writeSide prepared))
    (q := prepared.bank .rankDifference) (List.map_id _).symm (fun _ => write)
  have finish : (OrderingGuard.routine (routine solver writeSide) (slot .rankDifference) (Equiv.refl Bool)
      OrderingGuard.isZero).Runs (memory solver prepared) (memory solver (coefficientOutput s))
      (2 * stepBudget solver (listHeight 2 (listHeight 2 B)) + 1 + 3) := by
    by_cases zero : prepared.bank .rankDifference = 0 <;> simpa [coefficientOutput, prepared, zero, writeSide] using h
  exact Routine.followedByInTime _ _ prepare finish

inductive RightHandSide where
  | box | majorant | curvature

def rhsCode : RightHandSide → List (Instruction Register)
  | .box => [⟨.add, .upper, .one, .output⟩]
  | .majorant => [⟨.div, .epsilon, .eight, .output⟩, ⟨.add, .output, .reward, .output⟩,
      ⟨.sub, .one, .one, .rankDifference⟩, ⟨.sub, .rankDifference, .output, .output⟩]
  | .curvature => [⟨.div, .epsilon, .curvatureDenom, .output⟩,
      ⟨.sub, .one, .one, .rankDifference⟩, ⟨.sub, .rankDifference, .output, .output⟩]

theorem rhs_exact (kind : RightHandSide) (s : RegisterState Register) {M ε F : ℚ} (d : ℕ)
    (hM : s.bank .upper = M) (hε : s.bank .epsilon = ε) (hF : s.bank .reward = F)
    (one : s.bank .one = 1) (eight : s.bank .eight = 8) (denom : s.bank .curvatureDenom = 16 * ((d : ℚ) + 1)) :
    (sequenceResult (rhsCode kind) s).bank .output = match kind with
    | .box => M + 1
    | .majorant => -(F + ε / 8)
    | .curvature => -(ε / (16 * ((d : ℚ) + 1))) := by
  cases kind <;>
    simp [rhsCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, hM, hε, hF, one, eight, denom, add_comm]

def rhsInTime (solver : KhachiyanBinarySolver) (kind : RightHandSide) (s : RegisterState Register) {B : ℕ}
    (fit : BankFits B s) :
    (routine solver (rhsCode kind)).Runs (memory solver s) (memory solver (sequenceResult (rhsCode kind) s))
      ((rhsCode kind).length * stepBudget solver (listHeight (rhsCode kind).length B) + 1) :=
  fixedListInTime solver (rhsCode kind) s fit

def rewardCode : List (Instruction Register) :=
  [⟨.mul, .two, .joint, .reward⟩, ⟨.sub, .reward, .columnEntropy, .reward⟩,
   ⟨.sub, .reward, .rowEntropy, .reward⟩, ⟨.mul, .penalty₁, .loss₁, .productWork⟩,
   ⟨.sub, .reward, .productWork, .reward⟩, ⟨.mul, .penalty₂, .loss₂, .productWork⟩,
   ⟨.sub, .reward, .productWork, .reward⟩]

theorem terminal_reward_exact {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (s : RegisterState Register) (bits : ℕ) (w : X → Y → ℚ) (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ)
    (penalty : ℚ × ℚ) (h₂ : s.bank .two = 2)
    (joint : s.bank .joint = finiteEntropyUpper bits (rationalJoint w))
    (col : s.bank .columnEntropy = finiteEntropyLower bits (rationalCol w))
    (row : s.bank .rowEntropy = finiteEntropyLower bits (rationalRow w))
    (loss₁ : s.bank .loss₁ = rationalBayesLoss1 w d₁) (loss₂ : s.bank .loss₂ = rationalBayesLoss2 w d₂)
    (p₁ : s.bank .penalty₁ = penalty.1) (p₂ : s.bank .penalty₂ = penalty.2) :
    (sequenceResult rewardCode s).bank .reward = terminalRewardUpper bits w d₁ d₂ penalty := by
  simp [rewardCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, terminalRewardUpper,
    residualEntropyUpper, h₂, joint, col, row, loss₁, loss₂, p₁, p₂]

def rewardInTime (solver : KhachiyanBinarySolver) (s : RegisterState Register) {B : ℕ} (fit : BankFits B s) :
    (routine solver rewardCode).Runs (memory solver s) (memory solver (sequenceResult rewardCode s))
      (rewardCode.length * stepBudget solver (listHeight rewardCode.length B) + 1) :=
  fixedListInTime solver rewardCode s fit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinBoxFields
