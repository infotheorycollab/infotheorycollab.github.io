import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalPrecision
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # A fixed polynomial budget for preparing terminal entropy precision -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

private noncomputable def terminalPreparation (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  MvPolynomial.C (2 ^ 3) * (B + 1)

private theorem terminalPreparation_eval (inputs : σ → ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (terminalPreparation B) =
      BernsteinTerminalPrecision.prepareWidth (MvPolynomial.eval inputs B) := by
  simp [terminalPreparation, BernsteinTerminalPrecision.prepareWidth, listHeight]

/-- Width of the complete bank after the two exact entropy parameters are set. -/
noncomputable def terminalPrecisionBank (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  MvPolynomial.C (2 ^ 16) * (2 * terminalPreparation B + 1 + 1)

theorem terminalPrecisionBank_eval (inputs : σ → ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (terminalPrecisionBank B) =
      BernsteinTerminalPrecision.width (MvPolynomial.eval inputs B) := by
  simp [terminalPrecisionBank, terminalPreparation_eval, BernsteinTerminalPrecision.width,
    BernsteinTerminalPrecision.precisionWidth, listHeight]

/-- The loop counter is bounded by the input bank height plus six. -/
noncomputable def terminalPrecisionTime (solver : KhachiyanBinarySolver) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let W := terminalPreparation B
  (3 * step solver W + 1) +
    (((B + 6) * (3 * step solver (16 * W + 16) + 3) + 2) +
      (16 * step solver (terminalPrecisionBank B) + 1))

theorem terminalPrecisionTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (terminalPrecisionTime solver B) =
      BernsteinTerminalPrecision.time solver (MvPolynomial.eval inputs B) := by
  simp [terminalPrecisionTime, BernsteinTerminalPrecision.time, terminalPreparation_eval,
    terminalPrecisionBank_eval, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
