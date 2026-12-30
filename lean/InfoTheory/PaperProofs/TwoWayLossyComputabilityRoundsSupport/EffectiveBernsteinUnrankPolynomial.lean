import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinUnrankExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexPolynomial

/-! # The polynomial transition budget for fixed-dimensional unranking -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

/-- A fixed dimension gives one certified quotient budget per digit and one idle step. -/
noncomputable def unrankTime (solver : KhachiyanBinarySolver) (dimension : ℕ) (B : Poly) : Poly :=
  1 + MvPolynomial.C dimension * quotientTime solver B

theorem unrankTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (dimension : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (unrankTime solver dimension B) =
      BernsteinUnrankExecution.budget solver dimension (MvPolynomial.eval inputs B) := by
  simp [unrankTime, BernsteinUnrankExecution.budget, quotientTime_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
