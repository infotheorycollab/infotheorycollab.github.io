import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldExecution

/-! # Polynomial clocks for the mixed-radix address decoders -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open BernsteinRowContinuation (Mode)

variable {R : Type} {k l : ℕ}

noncomputable def height (steps : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := MvPolynomial.C (2 ^ steps) * (B + 1)

@[simp] theorem height_eval (x : σ → ℕ) (steps : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (height steps B) = listHeight steps (MvPolynomial.eval x B) := by
  simp [height, listHeight]

noncomputable def unrankClock (solver : KhachiyanBinarySolver) (d : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  1 + MvPolynomial.C d * quotientTime solver B

@[simp] theorem unrankClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (d : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (unrankClock solver d B) = BernsteinUnrankExecution.budget solver d (MvPolynomial.eval x B) := by
  simp [unrankClock, BernsteinUnrankExecution.budget, quotientTime_eval]

noncomputable def modeClock (clocks : Mode → MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (clocks .box + 3) + ((clocks .plain + 3) + ((clocks .left + 3) + ((clocks .right + 3) + 1)))

@[simp] theorem modeClock_eval (x : σ → ℕ) (clocks : Mode → MvPolynomial σ ℕ) :
    MvPolynomial.eval x (modeClock clocks) =
      BernsteinRowContinuation.dispatchBudget (fun m => MvPolynomial.eval x (clocks m)) := by
  simp [modeClock, BernsteinRowContinuation.dispatchBudget]

noncomputable def flatDecoderClock (solver : KhachiyanBinarySolver) (B H : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (5 * step solver (height 5 B) + 1) +
    (quotientTime solver H + ((2 * step solver (height 2 H) + 1) + (step solver (height 1 (height 2 H)) + 1 + 3)) + 3)

@[simp] theorem flatDecoderClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (B H : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (flatDecoderClock solver B H) =
      LPFlatField.decoderTime solver (MvPolynomial.eval x B) (MvPolynomial.eval x H) := by
  simp [flatDecoderClock, LPFlatField.decoderTime, LPFlatField.prepareTime, LPFlatField.prepareHeight,
    LPFlatField.tagTime, LPFlatField.tagHeight, step_eval, quotientTime_eval]

private noncomputable def rowPreparationClock (solver : KhachiyanBinarySolver) (B H : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let hi := height 6 B
  let two := height 2 H
  let four := height 2 two
  let six := height 2 four
  (((6 * step solver hi + 1) + (3 * step solver (height 3 hi) + 1 + 3)) +
    quotientTime solver H + ((2 * step solver two + 1) + (2 * step solver four + 1 + 3) +
    (2 * step solver six + 1 + 3) + 3)) + (3 * step solver (height 3 six) + 1)

private theorem rowPreparationClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (B H : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (rowPreparationClock solver B H) =
      BernsteinRowContinuation.preparationTime solver (MvPolynomial.eval x B) (MvPolynomial.eval x H) := by
  simp [rowPreparationClock, BernsteinRowContinuation.preparationTime, BernsteinRowContinuation.routeTime,
    BernsteinRowContinuation.routeHeight, BernsteinRowRegisters.decoderTime, BernsteinRowRegisters.rowTime,
    BernsteinRowRegisters.setupTime, BernsteinRowRegisters.setupHeight, BernsteinRowRegisters.finishTime,
    BernsteinRowRegisters.finishHeight, step_eval, quotientTime_eval]

private noncomputable def validationClock (solver : KhachiyanBinarySolver) (a : BernsteinRowValidity.Layout R)
    (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let steps := (BernsteinRowValidity.code a).length
  let H := height steps B
  MvPolynomial.C steps * step solver H + 1 + (step solver (height 1 H) + 1 + 3 + 3 + 3)

private theorem validationClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver)
    (a : BernsteinRowValidity.Layout R) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (validationClock solver a B) =
      BernsteinRowValidity.validationTime solver a (MvPolynomial.eval x B) := by
  simp [validationClock, BernsteinRowValidity.validationTime_formula, BernsteinRowValidity.validationHeight, step_eval]

private noncomputable def rowBodyClock (solver : KhachiyanBinarySolver)
    (a : BernsteinRowContinuation.Layout k l R) (K : MvPolynomial σ ℕ) : Mode → MvPolynomial σ ℕ
  | .box => step solver (height 1 K) + 1
  | .plain => validationClock solver (a.validation none) K
  | .left => unrankClock solver (k - 1) K + validationClock solver (a.validation (some .left)) K
  | .right => unrankClock solver (l - 1) K + validationClock solver (a.validation (some .right)) K

private theorem rowBodyClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver)
    (a : BernsteinRowContinuation.Layout k l R) (K : MvPolynomial σ ℕ) (m : Mode) :
    MvPolynomial.eval x (rowBodyClock solver a K m) =
      BernsteinRowContinuation.bodyTime solver a (MvPolynomial.eval x K) m := by
  cases m <;> simp [rowBodyClock, BernsteinRowContinuation.bodyTime, step_eval, validationClock_eval]

noncomputable def rowDecoderClock (solver : KhachiyanBinarySolver) (a : BernsteinRowContinuation.Layout k l R)
    (B H K : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  rowPreparationClock solver B H + (unrankClock solver ((k - 1) + (l - 1)) K + 3) + modeClock (rowBodyClock solver a K)

@[simp] theorem rowDecoderClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver)
    (a : BernsteinRowContinuation.Layout k l R) (B H K : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (rowDecoderClock solver a B H K) =
      BernsteinRowContinuation.continuationTime solver a (MvPolynomial.eval x B) (MvPolynomial.eval x H) (MvPolynomial.eval x K) := by
  simp [rowDecoderClock, BernsteinRowContinuation.continuationTime, BernsteinRowContinuation.simplexTime,
    rowPreparationClock_eval, rowBodyClock_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
