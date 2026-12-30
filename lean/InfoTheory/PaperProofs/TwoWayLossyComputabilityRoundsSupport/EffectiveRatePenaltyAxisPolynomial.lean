import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyAxisInitialization
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Polynomial transition and height bounds for dual-axis initialization -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

private noncomputable def axisListHeight (instructions : ℕ) (B : Poly) : Poly :=
  MvPolynomial.C (2 ^ instructions) * (B + 1)

private theorem axisListHeight_eval (inputs : Fin 2 → ℕ) (instructions : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (axisListHeight instructions B) =
      listHeight instructions (MvPolynomial.eval inputs B) := by
  simp [axisListHeight, listHeight]

noncomputable def penaltyAxisHeight (B S : Poly) : Poly :=
  axisListHeight 2 (axisListHeight 6 B + S + 1)

theorem penaltyAxisHeight_eval (inputs : Fin 2 → ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (penaltyAxisHeight B S) =
      RatePenaltyAxes.axisHeight (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [penaltyAxisHeight, RatePenaltyAxes.axisHeight, RatePenaltyAxes.ceilingHeight,
    RatePenaltyAxes.prepareHeight, axisListHeight_eval]

noncomputable def penaltyAxisTime (solver : KhachiyanBinarySolver) (B S : Poly) : Poly :=
  let H := axisListHeight 6 B
  let C := H + S + 1
  (6 * step solver H + 1) +
    ((S * (2 + 2 * step solver C) + 2) + (2 * step solver (penaltyAxisHeight B S) + 1))

theorem penaltyAxisTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (penaltyAxisTime solver B S) =
      RatePenaltyAxes.axisBudget solver (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [penaltyAxisTime, RatePenaltyAxes.axisBudget, RatePenaltyAxes.prepareHeight,
    RatePenaltyAxes.ceilingHeight, axisListHeight_eval, penaltyAxisHeight_eval, step_eval]

/-- The common endpoint height for grid initialization and its starting counter. -/
noncomputable def penaltyAxesHeight (B S : Poly) : Poly :=
  axisListHeight 1 (penaltyAxisHeight (penaltyAxisHeight B S) S)

theorem penaltyAxesHeight_eval (inputs : Fin 2 → ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (penaltyAxesHeight B S) =
      RatePenaltyAxes.resultHeight (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [penaltyAxesHeight, RatePenaltyAxes.resultHeight, RatePenaltyAxes.bothHeight,
    axisListHeight_eval, penaltyAxisHeight_eval]

/-- Two exact ceiling runs and the outer counter's initialization. -/
noncomputable def penaltyAxesTime (solver : KhachiyanBinarySolver) (B S : Poly) : Poly :=
  penaltyAxisTime solver B S +
    (penaltyAxisTime solver (penaltyAxisHeight B S) S + (step solver (penaltyAxesHeight B S) + 1))

theorem penaltyAxesTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (penaltyAxesTime solver B S) =
      RatePenaltyAxes.budget solver (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [penaltyAxesTime, RatePenaltyAxes.budget, penaltyAxisTime_eval,
    penaltyAxisHeight_eval, penaltyAxesHeight_eval, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
