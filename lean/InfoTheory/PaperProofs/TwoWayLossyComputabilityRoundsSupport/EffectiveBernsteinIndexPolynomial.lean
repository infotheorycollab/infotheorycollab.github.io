import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinIndexExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # A polynomial transition bound for loaded mixed-radix index arithmetic -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open DyadicRounding

private noncomputable def dyadicPowerCost (solver : KhachiyanBinarySolver) (B count : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (2 * step solver B + 1) + (count * (2 + (2 * step solver (B + B + 1) + 1)) + 2)

/-- Exact cost of the quotient and remainder subroutine as a polynomial in the
physical height word. This includes clearing reusable dyadic workspace. -/
noncomputable def quotientTime (solver : KhachiyanBinarySolver) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let M := B + 1
  let wide := step solver (2 * M + 3)
  let narrow := step solver M
  let powers :=
    dyadicPowerCost solver M 0 + (2 * narrow + 1 + (dyadicPowerCost solver M M + (2 * wide + 1)))
  let rounding := (M + 1) * (2 + (5 * wide + 6)) + 2 + 4 * wide + 2
  (step solver B + 1) +
    ((powers + rounding) +
      ((3 * wide + 1) + (MvPolynomial.C BernsteinIndexExecution.resetFields.length * wide + 1)))

theorem quotientTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (quotientTime solver B) =
      BernsteinIndexExecution.budget solver (MvPolynomial.eval inputs B) := by
  simp [quotientTime, BernsteinIndexExecution.budget, initializationBudget, roundingBudget,
    scanBudget, digitBudget, dyadicPowerCost, PowerRegisters.budget, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
