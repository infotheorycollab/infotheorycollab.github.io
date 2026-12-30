import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowRankPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinUnrankPolynomial

/-! # Polynomial timing and bank widths of the padded row continuation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

open BernsteinRowContinuation

private noncomputable def continuationListHeight (steps : ℕ) (H : Poly) : Poly := MvPolynomial.C (2 ^ steps) * (H + 1)

private theorem continuationListHeight_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (H : Poly) :
    MvPolynomial.eval inputs (continuationListHeight steps H) = listHeight steps (MvPolynomial.eval inputs H) := by
  simp [continuationListHeight, listHeight]

/-- The common width word read by the fixed-dimensional digit routines. -/
noncomputable def rowContinuationWidth (H : Poly) : Poly :=
  continuationListHeight 3 (continuationListHeight 2 (continuationListHeight 2 (continuationListHeight 2 H)))

theorem rowContinuationWidth_eval (inputs : Fin 2 → ℕ) (H : Poly) :
    MvPolynomial.eval inputs (rowContinuationWidth H) = routeHeight (MvPolynomial.eval inputs H) := by
  simp [rowContinuationWidth, routeHeight, BernsteinRowRegisters.finishHeight, continuationListHeight_eval]

/-- The verified padded-row cost, including the guards of all four branches. -/
noncomputable def rowContinuationTime {R : Type} [DecidableEq R] {k l : ℕ} (solver : KhachiyanBinarySolver)
    (L : Layout k l R) (B H K : Poly) : Poly :=
  let prepare := rowDecoderTime solver B H + (3 * step solver (rowContinuationWidth H) + 1)
  let simplex := unrankTime solver ((k - 1) + (l - 1)) K + 3
  let box := step solver (continuationListHeight 1 K) + 1
  let plain := rowValidationTime solver (L.validation none) K
  let left := unrankTime solver (k - 1) K + rowValidationTime solver (L.validation (some .left)) K
  let right := unrankTime solver (l - 1) K + rowValidationTime solver (L.validation (some .right)) K
  (prepare + simplex) + ((box + 3) + ((plain + 3) + ((left + 3) + ((right + 3) + 1))))

theorem rowContinuationTime_eval {R : Type} [DecidableEq R] [Fintype R] {k l : ℕ} (solver : KhachiyanBinarySolver)
    (L : Layout k l R) (inputs : Fin 2 → ℕ) (B H K : Poly) :
    MvPolynomial.eval inputs (rowContinuationTime solver L B H K) =
      continuationTime solver L (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs H) (MvPolynomial.eval inputs K) := by
  simp [rowContinuationTime, continuationTime, preparationTime, routeTime, simplexTime, dispatchBudget, bodyTime,
    rowDecoderTime_eval, rowContinuationWidth_eval, unrankTime_eval, step_eval, continuationListHeight_eval,
    rowValidationTime_eval]

private noncomputable def validationOutputHeight {R : Type} (V : BernsteinRowValidity.Layout R) (K : Poly) : Poly :=
  continuationListHeight 1 (continuationListHeight (BernsteinRowValidity.code V).length K)

/-- A width bound for the final digits, verdict, and retained operands. -/
noncomputable def rowContinuationOutputWidth {R : Type} {k l : ℕ} (L : Layout k l R) (K : Poly) : Poly :=
  continuationListHeight 1 K + validationOutputHeight (L.validation none) K +
    validationOutputHeight (L.validation (some .left)) K + validationOutputHeight (L.validation (some .right)) K

theorem rowContinuationOutputWidth_eval {R : Type} {k l : ℕ} (L : Layout k l R) (inputs : Fin 2 → ℕ) (K : Poly) :
    MvPolynomial.eval inputs (rowContinuationOutputWidth L K) = continuationHeight L (MvPolynomial.eval inputs K) := by
  simp [rowContinuationOutputWidth, continuationHeight, validationOutputHeight, BernsteinRowValidity.validationHeight,
    continuationListHeight_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
