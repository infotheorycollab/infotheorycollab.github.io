import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixSolver
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Polynomial clock for the physical matrix stream and final binary solver -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {σ : Type}

variable {R : Type}

private noncomputable def heightPolynomial (steps : ℕ) (width : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  MvPolynomial.C (2 ^ steps) * (width + 1)

private theorem heightPolynomial_eval (input : σ → ℕ) (steps : ℕ) (width : MvPolynomial σ ℕ) :
    MvPolynomial.eval input (heightPolynomial steps width) = listHeight steps (MvPolynomial.eval input width) := by
  simp [heightPolynomial, listHeight]

noncomputable def visitPolynomial (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (W duration : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let advanced := heightPolynomial 2 W
  let reset := (RegisterReset.code layout.zero layout.scratch).length
  (duration + (2 * BernsteinTiming.step solver advanced + 1) + (8 * advanced + 16)) +
    (MvPolynomial.C reset * BernsteinTiming.step solver (heightPolynomial reset advanced) + 1)

theorem visitPolynomial_eval (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (input : σ → ℕ) (W duration : MvPolynomial σ ℕ) :
    MvPolynomial.eval input (visitPolynomial solver layout W duration) =
      visitTime solver layout (MvPolynomial.eval input duration) (MvPolynomial.eval input W) := by
  simp [visitPolynomial, visitTime, BernsteinTiming.step_eval, heightPolynomial_eval]

noncomputable def matrixPolynomial (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (V C L W duration : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let entries := V + C * (V + 1)
  let messageLength := 2 * (V + C) + 2 + entries * L
  entries * (2 + visitPolynomial solver layout W duration) + 2 +
    ((2 * messageLength + 2) + MvPolynomial.C solver.prefactor * (V + C + L + 1) ^ solver.degree)

/-- A fixed polynomial bounds the actual serializing and solving transition
sequence whenever the matrix size, bit length and field execution bounds do. -/
theorem solveMatrixTime_le_polynomial (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (lp : EncodedRationalLP) (input : σ → ℕ) (V C L W duration : MvPolynomial σ ℕ)
    (hV : lp.numVariables ≤ MvPolynomial.eval input V)
    (hC : lp.numConstraints ≤ MvPolynomial.eval input C)
    (hL : lp.maxBitLength ≤ MvPolynomial.eval input L) :
    solveMatrixTime solver layout lp (MvPolynomial.eval input W) (MvPolynomial.eval input duration) ≤
      MvPolynomial.eval input (matrixPolynomial solver layout V C L W duration) := by
  simpa [matrixPolynomial, visitPolynomial_eval] using
    (solveMatrixTime_le solver layout lp (W := MvPolynomial.eval input W)
      (duration := MvPolynomial.eval input duration) hV hC hL)

/-- The matrix clock can use polynomial upper bounds on the field width and cost. -/
theorem solveMatrixTime_le_of_field_bounds (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (lp : EncodedRationalLP) (input : σ → ℕ) (V C L W duration : MvPolynomial σ ℕ) {w t : ℕ}
    (hV : lp.numVariables ≤ MvPolynomial.eval input V)
    (hC : lp.numConstraints ≤ MvPolynomial.eval input C)
    (hL : lp.maxBitLength ≤ MvPolynomial.eval input L)
    (hw : w ≤ MvPolynomial.eval input W) (ht : t ≤ MvPolynomial.eval input duration) :
    solveMatrixTime solver layout lp w t ≤
      MvPolynomial.eval input (matrixPolynomial solver layout V C L W duration) := by
  refine le_trans ?_ (solveMatrixTime_le_polynomial solver layout lp input V C L W duration hV hC hL)
  unfold solveMatrixTime visitTime stepBudget listHeight
  dsimp only
  gcongr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
