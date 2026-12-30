import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexPolynomial

/-! # Exact polynomial cost of the flat LP field decoder -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

private noncomputable def fieldHeight (steps : ℕ) (B : Poly) : Poly := MvPolynomial.C (2 ^ steps) * (B + 1)

private theorem fieldHeight_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (fieldHeight steps B) = listHeight steps (MvPolynomial.eval inputs B) := by
  simp [fieldHeight, listHeight]

/-- The width word sufficient for preparing the flat ordinal's Euclidean operands. -/
noncomputable def flatFieldWidth (B : Poly) : Poly := fieldHeight 5 B

theorem flatFieldWidth_eval (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (flatFieldWidth B) = LPFlatField.prepareHeight (MvPolynomial.eval inputs B) := by
  simp [flatFieldWidth, LPFlatField.prepareHeight, fieldHeight_eval]

noncomputable def flatFieldTime (solver : KhachiyanBinarySolver) (B H : Poly) : Poly :=
  let prep := 5 * step solver (flatFieldWidth B) + 1
  let tag := (2 * step solver (fieldHeight 2 H) + 1) + (step solver (fieldHeight 1 (fieldHeight 2 H)) + 1 + 3)
  prep + (quotientTime solver H + tag + 3)

theorem flatFieldTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B H : Poly) :
    MvPolynomial.eval inputs (flatFieldTime solver B H) =
      LPFlatField.decoderTime solver (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs H) := by
  simp [flatFieldTime, LPFlatField.decoderTime, LPFlatField.prepareTime, LPFlatField.tagTime, LPFlatField.tagHeight,
    flatFieldWidth_eval, fieldHeight_eval, quotientTime_eval, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
