import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowRankExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidity

/-! # Polynomial transition budget for the timed padded row decoder -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

open BernsteinRowRegisters

private noncomputable def fixedHeight (steps : ℕ) (B : Poly) : Poly := MvPolynomial.C (2 ^ steps) * (B + 1)

private theorem fixedHeight_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (fixedHeight steps B) = listHeight steps (MvPolynomial.eval inputs B) := by
  simp [fixedHeight, listHeight]

/-- The canonical width word for Euclidean division after preparing the ordinal. -/
noncomputable def rowDecoderWidth (B : Poly) : Poly := fixedHeight 3 (fixedHeight 6 B)

theorem rowDecoderWidth_eval (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (rowDecoderWidth B) = setupHeight (MvPolynomial.eval inputs B) := by
  simp [rowDecoderWidth, setupHeight, fixedHeight_eval]

noncomputable def rowDecoderTime (solver : KhachiyanBinarySolver) (B H : Poly) : Poly :=
  let prep := (6 * step solver (fixedHeight 6 B) + 1) + (3 * step solver (rowDecoderWidth B) + 1 + 3)
  let H₁ := fixedHeight 2 H
  let H₂ := fixedHeight 2 H₁
  let H₃ := fixedHeight 2 H₂
  let finish := (2 * step solver H₁ + 1) + (2 * step solver H₂ + 1 + 3) + (2 * step solver H₃ + 1 + 3) + 3
  prep + quotientTime solver H + finish

theorem rowDecoderTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B H : Poly) :
    MvPolynomial.eval inputs (rowDecoderTime solver B H) =
      decoderTime solver (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs H) := by
  simp [rowDecoderTime, decoderTime, rowTime, setupTime, finishTime, finishHeight,
    fixedHeight_eval, rowDecoderWidth_eval, quotientTime_eval, step_eval]

/-- The number of digit slots is fixed by the two alphabets and the row type. -/
noncomputable def rowValidationTime {R : Type} [DecidableEq R] (solver : KhachiyanBinarySolver)
    (L : BernsteinRowValidity.Layout R) (B : Poly) : Poly :=
  let count := (BernsteinRowValidity.code L).length
  let H := fixedHeight count B
  MvPolynomial.C count * step solver H + 1 + (step solver (fixedHeight 1 H) + 1 + 3 + 3 + 3)

theorem rowValidationTime_eval {R : Type} [DecidableEq R] [Fintype R] (solver : KhachiyanBinarySolver)
    (L : BernsteinRowValidity.Layout R) (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (rowValidationTime solver L B) =
      BernsteinRowValidity.validationTime solver L (MvPolynomial.eval inputs B) := by
  simp [rowValidationTime, BernsteinRowValidity.validationTime_formula, BernsteinRowValidity.validationHeight,
    fixedHeight_eval, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
