import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoefficientClock
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSelection
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalGridPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixPolynomial

/-! # Polynomial transition and width bounds for the complete physical field evaluator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open BernsteinFieldProgram
open BernsteinFieldBank (dimension guardedRow rowView columnEnvelopeSteps)
open BernsteinRowContinuation (Mode)
open MvPolynomial (eval)

variable {R : Type} {k l n : ℕ}

private noncomputable def flatBank (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := height 5 B
private noncomputable def dispatchBank (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := height 4 (height 1 (height 2 (flatBank B)))
private noncomputable def rowBank (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := height 3 (height 6 (dispatchBank B))
private noncomputable def unrankBank (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := height 3 (height 2 (height 2 (height 2 (rowBank B))))
private noncomputable def columnBank (e : Bank k l ↪ R) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  height (columnEnvelopeSteps (rowView (core e))) (unrankBank B)

private theorem flatBank_eval (x : σ → ℕ) (B : MvPolynomial σ ℕ) :
    eval x (flatBank B) = BernsteinFieldBank.flatWidth (eval x B) := by simp [flatBank, BernsteinFieldBank.flatWidth, LPFlatField.prepareHeight]

private theorem dispatchBank_eval (x : σ → ℕ) (B : MvPolynomial σ ℕ) :
    eval x (dispatchBank B) = BernsteinFieldBank.dispatchInputWidth (eval x B) := by
  simp [dispatchBank, flatBank_eval, BernsteinFieldBank.dispatchInputWidth, LPFlatField.tagHeight]

private theorem rowBank_eval (x : σ → ℕ) (B : MvPolynomial σ ℕ) :
    eval x (rowBank B) = BernsteinFieldBank.rowWidth (eval x B) := by
  simp [rowBank, dispatchBank_eval, BernsteinFieldBank.rowWidth, BernsteinRowRegisters.setupHeight]

private theorem unrankBank_eval (x : σ → ℕ) (B : MvPolynomial σ ℕ) :
    eval x (unrankBank B) = BernsteinFieldBank.unrankWidth (eval x B) := by
  simp [unrankBank, rowBank_eval, BernsteinFieldBank.unrankWidth,
    BernsteinRowContinuation.routeHeight, BernsteinRowRegisters.finishHeight]

private theorem columnBank_eval (x : σ → ℕ) (e : Bank k l ↪ R) (B : MvPolynomial σ ℕ) :
    eval x (columnBank e B) = dispatchColumnWidth e (eval x B) := by
  simp [columnBank, BernsteinFieldBank.columnWidth, dispatchColumnWidth, unrankBank_eval]

private noncomputable def rowReadyBank (e : Bank k l ↪ R) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let a := rowView (core e)
  let U := unrankBank B
  let valid := fun s => height 1 (height (BernsteinRowValidity.code (a.validation s)).length U)
  height 1 (height 1 U + valid none + valid (some .left) + valid (some .right))

private theorem rowReadyBank_eval (x : σ → ℕ) (e : Bank k l ↪ R) (B : MvPolynomial σ ℕ) :
    eval x (rowReadyBank e B) = BernsteinRowField.width (guardedRow (core e)) (BernsteinFieldBank.unrankWidth (eval x B)) := by
  simp [rowReadyBank, unrankBank_eval, BernsteinRowField.width, BernsteinRowContinuation.continuationHeight,
    BernsteinRowValidity.validationHeight, guardedRow]

private noncomputable def rowClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (B body : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  rowDecoderClock solver (rowView (core e)) (dispatchBank B) (rowBank B) (unrankBank B) +
    ((step solver (rowReadyBank e B) + 1) + (body + 3))

private theorem rowClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (B body : MvPolynomial σ ℕ) :
    eval x (rowClock solver e B body) = BernsteinRowField.time solver (guardedRow (core e))
      (BernsteinFieldBank.dispatchInputWidth (eval x B)) (BernsteinFieldBank.rowWidth (eval x B))
      (BernsteinFieldBank.unrankWidth (eval x B)) (eval x body) := by
  simp [rowClock, dispatchBank_eval, rowBank_eval, unrankBank_eval, rowReadyBank_eval, step_eval,
    BernsteinRowField.time, guardedRow]

private noncomputable def rhsBranch (solver : KhachiyanBinarySolver) (ix : Fin k) (iy : Fin l)
    (B H bits : MvPolynomial σ ℕ) : Mode → MvPolynomial σ ℕ
  | .box => step solver (height 1 B) + 1
  | .plain => terminalGridTime solver (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) B H bits
  | .left | .right => 3 * step solver (height 3 B) + 1

private theorem rhsBranch_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (ix : Fin k) (iy : Fin l)
    (B H bits : MvPolynomial σ ℕ) (mode : Mode) : eval x (rhsBranch solver ix iy B H bits mode) =
      rhsCost solver ix iy (eval x B) (eval x H) (eval x bits) mode := by
  cases mode <;> simp [rhsBranch, rhsCost, curvatureRhsTime, BernsteinFields.boxRhsTime,
    step_eval, terminalGridTime_eval]

private noncomputable def coefficientVisitClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (degree shift B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let W := columnBank e B
  rowClock solver e B (unrankClock solver (dimension k l) W +
    modeClock (coefficientBranchClock solver k l degree shift W))

private theorem coefficientVisitClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (hn : 2 ≤ n) (degree shift B : MvPolynomial σ ℕ) (hd : eval x degree = n) (hs : eval x shift = n - 2) :
    eval x (coefficientVisitClock solver e degree shift B) = coefficientClock solver e n (eval x B) := by
  simp only [coefficientVisitClock, rowClock_eval, map_add, unrankClock_eval, columnBank_eval,
    modeClock_eval, coefficientBranchClock_eval x solver k l n hn degree shift _ hd hs,
    coefficientClock, constraintCoefficientTime]

private noncomputable def rhsVisitClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := rowClock solver e B (modeClock (rhsBranch solver ix iy (rowReadyBank e B) H bits))

private theorem rhsVisitClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (B H bits : MvPolynomial σ ℕ) :
    eval x (rhsVisitClock solver e ix iy B H bits) = rhsClock solver e ix iy (eval x B) (eval x H) (eval x bits) := by
  simp only [rhsVisitClock, rowClock_eval, modeClock_eval, rhsBranch_eval, rowReadyBank_eval,
    rhsClock, constraintRhsTime]

noncomputable def fieldVisitClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (degree shift B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  flatDecoderClock solver B (flatBank B) + ((4 * step solver (dispatchBank B) + 1) + modeClock
    (fun mode => match mode with
      | .box => objectiveClock solver (dimension k l) degree (columnBank e B)
      | .plain => coefficientVisitClock solver e degree shift B
      | .left => rhsVisitClock solver e ix iy B H bits
      | .right => 1))

theorem fieldVisitClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (hn : 2 ≤ n) (degree shift B H bits : MvPolynomial σ ℕ)
    (hd : eval x degree = n) (hs : eval x shift = n - 2) :
    eval x (fieldVisitClock solver e ix iy degree shift B H bits) =
      fieldTime solver e ix iy n (eval x B) (eval x H) (eval x bits) := by
  simp only [fieldVisitClock, map_add, map_mul, map_natCast, Nat.cast_id, map_one, flatDecoderClock_eval, flatBank_eval,
    step_eval, dispatchBank_eval, modeClock_eval, BernsteinRowContinuation.dispatchBudget, objectiveClock_eval,
    columnBank_eval, coefficientVisitClock_eval x solver e hn degree shift B hd hs, rhsVisitClock_eval, hd]
  rfl

noncomputable def fieldVisitBank (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l)
    (degree shift B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let W := rowReadyBank e B
  objectiveBank (dimension k l) degree (columnBank e B) +
    (coefficientBank k l degree shift (columnBank e B) + W) +
    (height 1 W + height 3 W + terminalGridBank solver (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) W H bits + W)

theorem fieldVisitBank_eval_le (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (hn : 2 ≤ n) (degree shift B H bits : MvPolynomial σ ℕ)
    (hd : eval x degree = n) (hs : eval x shift = n - 2) :
    fieldWidth solver e ix iy n (eval x B) (eval x H) (eval x bits) ≤
      eval x (fieldVisitBank solver e ix iy degree shift B H bits) := by
  have coefficient := coefficientBank_eval_le x k l n hn degree shift (columnBank e B) hd hs
  rw [columnBank_eval] at coefficient
  simp only [fieldVisitBank, map_add, objectiveBank_eval, columnBank_eval, rowReadyBank_eval, height_eval,
    terminalGridBank_eval, hd, fieldWidth, constraintCoefficientWidth, constraintRhsWidth, rhsHeight,
    BernsteinFields.boxRhsWidth, curvatureRhsWidth, max_le_iff]
  omega

/-- Charged transition count of the complete matrix serializer and solver. The
three size polynomials also bound the canonical LP tape, including its headers. -/
noncomputable def bernsteinMatrixClock (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (degree shift B H bits vars rows length : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  LPFieldProducer.matrixPolynomial solver (visit e) vars rows length
    (fieldVisitBank solver e ix iy degree shift B H bits)
    (fieldVisitClock solver e ix iy degree shift B H bits)

theorem bernsteinMatrixClock_eval_le (x : σ → ℕ) (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (ix : Fin k) (iy : Fin l) (hn : 2 ≤ n) (degree shift B H bits vars rows length : MvPolynomial σ ℕ)
    (hd : eval x degree = n) (hs : eval x shift = n - 2) (lp : EncodedRationalLP)
    (hvars : lp.numVariables ≤ eval x vars) (hrows : lp.numConstraints ≤ eval x rows)
    (hbits : lp.maxBitLength ≤ eval x length) :
    LPFieldProducer.solveMatrixTime solver (visit e) lp
      (fieldWidth solver e ix iy n (eval x B) (eval x H) (eval x bits))
      (fieldTime solver e ix iy n (eval x B) (eval x H) (eval x bits)) ≤
        eval x (bernsteinMatrixClock solver e ix iy degree shift B H bits vars rows length) := by
  apply LPFieldProducer.solveMatrixTime_le_of_field_bounds solver (visit e) lp x vars rows length
    (fieldVisitBank solver e ix iy degree shift B H bits) (fieldVisitClock solver e ix iy degree shift B H bits)
    hvars hrows hbits
  · exact fieldVisitBank_eval_le x solver e ix iy hn degree shift B H bits hd hs
  · rw [fieldVisitClock_eval x solver e ix iy hn degree shift B H bits hd hs]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
