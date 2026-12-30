import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamSolver

/-! # Run the LP producer and the certified solver as a single timed continuation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R] [Fintype R]

def solveMatrixRoutine (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (prepare : Routine (Alphabet solver R)) : Routine (StreamAlphabet solver R) :=
  (matrixRoutine solver layout prepare).followedBy
    ((finishRoutine solver).followedBy (solverRoutine solver))

def solveMatrixTime (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (lp : EncodedRationalLP) (W duration : ℕ) :=
  (lp.entries.length * (2 + visitTime solver layout duration W) + 2) +
    ((2 * lp.encode.length + 2) + solverTime solver lp)

/-- From the exact reversed headers, generate all fields, reverse the full
canonical encoding into the solver's input, and run the binary solver. -/
noncomputable def solveMatrixInTime (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (lp : EncodedRationalLP) (prepare : Routine (Alphabet solver R))
    (output : ℕ → RegisterState R → RegisterState R) (initial : RegisterState R) (retained : RegisterState R → Prop)
    {B W duration : ℕ} (client : FieldStep solver layout lp prepare output retained B W duration)
    (counts : CounterAt layout lp.entries.length 0 initial) (bankFits : BankFits B initial)
    (hRetained : retained initial) (feasible : ∃ x, lp.feasible x) (bounded : lp.objectiveBoundedBelow) :
    (solveMatrixRoutine solver layout prepare).Runs (store solver initial (LPStreamAppend.headerBuffer lp))
      (withReply solver (afterFields layout output initial lp.entries.length) lp)
      (solveMatrixTime solver layout lp W duration) := by
  let last := afterFields layout output initial lp.entries.length
  have matrix := matrixInTime solver layout lp prepare output initial retained client counts bankFits hRetained
  exact Routine.followedByInTime _ _ matrix.run
    (Routine.followedByInTime _ _ (finishInTime solver last lp) (solverInTime solver last lp feasible bounded))

omit [DecidableEq R] [Fintype R] in
theorem solveMatrixTime_le (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (lp : EncodedRationalLP)
    {W duration V C L : ℕ} (hV : lp.numVariables ≤ V) (hC : lp.numConstraints ≤ C) (hL : lp.maxBitLength ≤ L) :
    solveMatrixTime solver layout lp W duration ≤
      (V + C * (V + 1)) * (2 + visitTime solver layout duration W) + 2 +
        ((2 * (2 * (V + C) + 2 + (V + C * (V + 1)) * L) + 2) +
          solver.prefactor * (V + C + L + 1) ^ solver.degree) := by
  have hFields : lp.entries.length ≤ V + C * (V + 1) := by
    rw [EncodedRationalLP.entries_length]
    gcongr
  have hWord : lp.encode.length ≤ 2 * (V + C) + 2 + (V + C * (V + 1)) * L := by
    have raw := lp.encoded_length_le
    rw [← EncodedRationalLP.entries_length] at raw
    exact raw.trans (by gcongr)
  unfold solveMatrixTime solverTime
  gcongr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
