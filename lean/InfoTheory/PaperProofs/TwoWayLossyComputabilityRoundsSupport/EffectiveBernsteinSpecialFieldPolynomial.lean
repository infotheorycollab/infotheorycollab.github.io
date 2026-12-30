import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinObjectiveField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinBoxExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinUnrankPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorPolynomial

/-! # Polynomial costs and bounds of concrete objective and box fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

private noncomputable def fixedHeight (steps : ℕ) (B : Poly) : Poly := MvPolynomial.C (2 ^ steps) * (B + 1)

private theorem fixedHeight_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (fixedHeight steps B) = listHeight steps (MvPolynomial.eval inputs B) := by
  simp [fixedHeight, listHeight]

private theorem signedTime_false (solver : KhachiyanBinarySolver) (d n B : ℕ) :
    BernsteinTensorWeight.signedTime solver d n B false = BernsteinTensorWeight.tensorTime solver n d B + 1 := by
  change BernsteinTensorWeight.tensorTime solver n d B +
    (0 * stepBudget solver (listHeight 0 (BernsteinTensorWeight.resultWidth n d B)) + 1) = _
  rw [zero_mul, zero_add]

private theorem signedWidth_false (d n B : ℕ) :
    BernsteinTensorWeight.signedWidth d n B false = listHeight 0 (BernsteinTensorWeight.resultWidth n d B) := rfl

noncomputable def objectiveFieldCost (solver : KhachiyanBinarySolver) (d : ℕ) (n B : Poly) : Poly :=
  let H := fixedHeight 1 B
  unrankTime solver d B + ((step solver H + 1) + (tensorCost solver n d H + 1))

theorem objectiveFieldCost_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (d : ℕ) (n B : Poly) :
    MvPolynomial.eval inputs (objectiveFieldCost solver d n B) =
      BernsteinFields.objectiveTime solver d (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [objectiveFieldCost, BernsteinFields.objectiveTime, unrankTime_eval, fixedHeight_eval,
    step_eval, tensorCost_eval, signedTime_false]

noncomputable def objectiveFieldWidth (d : ℕ) (n B : Poly) : Poly :=
  B + fixedHeight 0 (tensorWidth n d (fixedHeight 1 B))

theorem objectiveFieldWidth_eval (inputs : Fin 2 → ℕ) (d : ℕ) (n B : Poly) :
    MvPolynomial.eval inputs (objectiveFieldWidth d n B) =
      BernsteinFields.objectiveWidth d (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [objectiveFieldWidth, BernsteinFields.objectiveWidth, fixedHeight_eval, tensorWidth_eval, signedWidth_false]

noncomputable def boxCoefficientCost (solver : KhachiyanBinarySolver) (B : Poly) : Poly :=
  (2 * step solver (fixedHeight 2 B) + 1) + (2 * step solver (fixedHeight 2 (fixedHeight 2 B)) + 1 + 3)

theorem boxCoefficientCost_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (boxCoefficientCost solver B) = BernsteinFields.boxCoefficientTime solver (MvPolynomial.eval inputs B) := by
  simp [boxCoefficientCost, BernsteinFields.boxCoefficientTime, fixedHeight_eval, step_eval]

noncomputable def boxRhsCost (solver : KhachiyanBinarySolver) (B : Poly) : Poly := step solver (fixedHeight 1 B) + 1

theorem boxRhsCost_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (boxRhsCost solver B) = BernsteinFields.boxRhsTime solver (MvPolynomial.eval inputs B) := by
  simp [boxRhsCost, BernsteinFields.boxRhsTime, fixedHeight_eval, step_eval]

noncomputable def boxCoefficientOutputWidth (B : Poly) : Poly := fixedHeight 2 (fixedHeight 2 B)

noncomputable def boxRhsOutputWidth (B : Poly) : Poly := fixedHeight 1 B

theorem boxCoefficientOutputWidth_eval (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (boxCoefficientOutputWidth B) = BernsteinFields.boxCoefficientWidth (MvPolynomial.eval inputs B) := by
  simp [boxCoefficientOutputWidth, BernsteinFields.boxCoefficientWidth, fixedHeight_eval]

theorem boxRhsOutputWidth_eval (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (boxRhsOutputWidth B) = BernsteinFields.boxRhsWidth (MvPolynomial.eval inputs B) := by
  simp [boxRhsOutputWidth, BernsteinFields.boxRhsWidth, fixedHeight_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
