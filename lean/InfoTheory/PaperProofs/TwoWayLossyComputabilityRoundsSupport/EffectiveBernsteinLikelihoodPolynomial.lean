import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLikelihoodExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Fixed-alphabet polynomial budgets for terminal likelihood preparation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open BernsteinLikelihoodExecution

private noncomputable def fixedWidth (n : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := MvPolynomial.C (2 ^ n) * (B + 1)

private theorem fixedWidth_eval (inputs : σ → ℕ) (n : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (fixedWidth n B) = listHeight n (MvPolynomial.eval inputs B) := by
  simp [fixedWidth, listHeight]

private noncomputable def coordinateBank (k l : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  fixedWidth (BernsteinCoordinates.code (Dimension k l) false).length B

private theorem coordinateBank_eval (inputs : σ → ℕ) (k l : ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (coordinateBank k l B) = coordinatesWidth k l (MvPolynomial.eval inputs B) := by
  simp [coordinateBank, coordinatesWidth, fixedWidth_eval]

/-- Full register height after completing the affine inputs and multiplying the likelihoods. -/
noncomputable def affineLikelihoodBank {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let L := fixedWidth (BernsteinAffineCompletion.code hk).length B
  let R := fixedWidth (BernsteinAffineCompletion.code hl).length L
  fixedWidth (BernsteinLikelihoodRegisters.code k l).length R

theorem affineLikelihoodBank_eval (inputs : σ → ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (affineLikelihoodBank hk hl B) = affineWidth hk hl (MvPolynomial.eval inputs B) := by
  simp [affineLikelihoodBank, affineWidth, completedWidth, leftWidth, fixedWidth_eval]

/-- Transition budget from an already loaded vector of leading coordinates. -/
noncomputable def affineLikelihoodTime (solver : KhachiyanBinarySolver) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let L := fixedWidth (BernsteinAffineCompletion.code hk).length B
  let R := fixedWidth (BernsteinAffineCompletion.code hl).length L
  (MvPolynomial.C (BernsteinAffineCompletion.code hk).length * step solver L + 1) +
    ((MvPolynomial.C (BernsteinAffineCompletion.code hl).length * step solver R + 1) +
      (MvPolynomial.C (BernsteinLikelihoodRegisters.code k l).length *
        step solver (affineLikelihoodBank hk hl B) + 1))

theorem affineLikelihoodTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (affineLikelihoodTime solver hk hl B) =
      affineTime solver hk hl (MvPolynomial.eval inputs B) := by
  simp [affineLikelihoodTime, affineTime, leftWidth, completedWidth, fixedWidth_eval, step_eval,
    affineLikelihoodBank_eval]

/-- The height after all four stages starting from the raw grid numerator words. -/
noncomputable def likelihoodBank {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  affineLikelihoodBank hk hl (coordinateBank k l B)

theorem likelihoodBank_eval (inputs : σ → ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (likelihoodBank hk hl B) =
      BernsteinLikelihoodExecution.width hk hl (MvPolynomial.eval inputs B) := by
  simp [likelihoodBank, BernsteinLikelihoodExecution.width, affineLikelihoodBank_eval, coordinateBank_eval]

/-- Transition budget including the coordinate division on all loaded numerator words. -/
noncomputable def likelihoodTime (solver : KhachiyanBinarySolver) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let H := coordinateBank k l B
  (MvPolynomial.C (BernsteinCoordinates.code (Dimension k l) false).length * step solver H + 1) +
    affineLikelihoodTime solver hk hl H

theorem likelihoodTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (likelihoodTime solver hk hl B) =
      BernsteinLikelihoodExecution.time solver hk hl (MvPolynomial.eval inputs B) := by
  simp [likelihoodTime, BernsteinLikelihoodExecution.time, affineLikelihoodTime_eval, coordinateBank_eval, step_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
