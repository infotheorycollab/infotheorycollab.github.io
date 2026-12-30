import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Polynomial time and widths of a full fixed-dimensional Bernstein tensor evaluation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

private noncomputable def sequenceWidth (count : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := MvPolynomial.C (2 ^ count) * (B + 1)

@[simp] private theorem sequenceWidth_eval (inputs : σ → ℕ) (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (sequenceWidth count B) = listHeight count (MvPolynomial.eval inputs B) := by
  simp [sequenceWidth, listHeight]

private noncomputable def tensorScalarWidth (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  scalarHeight BernsteinWeight.code.length n (sequenceWidth 2 B)

private noncomputable def coordinateBound (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := sequenceWidth 1 (tensorScalarWidth n B)

private theorem coordinateBound_eval (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (coordinateBound n B) =
      BernsteinTensorWeight.coordinateWidth (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp only [coordinateBound, tensorScalarWidth, sequenceWidth_eval, scalarHeight_eval]
  rfl

private noncomputable def coordinateCost (solver : KhachiyanBinarySolver) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (2 * step solver (sequenceWidth 2 B) + 1) +
    (MvPolynomial.C BernsteinWeight.code.length * phase solver n (tensorScalarWidth n B) + 1) +
    (step solver (coordinateBound n B) + 1)

private theorem coordinateCost_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (coordinateCost solver n B) =
      BernsteinTensorWeight.coordinateTime solver (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [coordinateCost, coordinateBound, tensorScalarWidth, step_eval, phase_eval, scalarHeight_eval] <;> rfl

noncomputable def tensorWidth (n : MvPolynomial σ ℕ) : ℕ → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | 0, B => B
  | count + 1, B => tensorWidth n count (coordinateBound n B)

noncomputable def tensorCost (solver : KhachiyanBinarySolver) (n : MvPolynomial σ ℕ) : ℕ → MvPolynomial σ ℕ → MvPolynomial σ ℕ
  | 0, _ => 1
  | count + 1, B => coordinateCost solver n B + tensorCost solver n count (coordinateBound n B)

theorem tensorWidth_eval (inputs : σ → ℕ) (n : MvPolynomial σ ℕ) (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (tensorWidth n count B) =
      BernsteinTensorWeight.resultWidth (MvPolynomial.eval inputs n) count (MvPolynomial.eval inputs B) := by
  induction count generalizing B with
  | zero => rfl
  | succ count ih => simp [tensorWidth, BernsteinTensorWeight.resultWidth, ih, coordinateBound_eval]

theorem tensorCost_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n : MvPolynomial σ ℕ) (count : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (tensorCost solver n count B) =
      BernsteinTensorWeight.tensorTime solver (MvPolynomial.eval inputs n) count (MvPolynomial.eval inputs B) := by
  induction count generalizing B with
  | zero => simp [tensorCost, BernsteinTensorWeight.tensorTime]
  | succ count ih => simp [tensorCost, BernsteinTensorWeight.tensorTime, ih, coordinateCost_eval, coordinateBound_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
