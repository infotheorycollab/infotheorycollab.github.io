import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamCounted

/-! # Deliver the completed binary LP stream to the solver input tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R] [Fintype R]

abbrev solverInput (solver : KhachiyanBinarySolver) : Stack solver R ⊕ Bool :=
  .inl (.inl (.inr (.inl solver.machine.tm.k₀)))

private def finishLayout (solver : KhachiyanBinarySolver) : SolverResultTransfer.Layout (StreamAlphabet solver R) where
  source := .inr false
  destination := solverInput solver
  scratch := .inr true
  source_ne_destination := Sum.inr_ne_inl
  source_ne_scratch := fun h => Bool.false_ne_true (Sum.inr.inj h)
  destination_ne_scratch := Sum.inl_ne_inr
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := solver.machine.inputAlphabet
  scratchAlphabet := Equiv.refl Bool

def finishRoutine (solver : KhachiyanBinarySolver) : Routine (StreamAlphabet solver R) :=
  LPStreamAppend.coefficientRoutine (finishLayout solver)

def readyForSolver (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    ∀ k, List (StreamAlphabet solver R k) :=
  Function.update (store solver s (LPStreamAppend.finishedBuffer lp)) (solverInput solver)
    (lp.encode.map solver.machine.inputAlphabet.symm)

omit [Fintype R] in
theorem readyForSolver_word (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    readyForSolver solver s lp (solverInput solver) = lp.encode.map solver.machine.inputAlphabet.symm := by
  simp [readyForSolver]

def finishInTime (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    (finishRoutine solver).Runs (store solver s (LPStreamAppend.finishedBuffer lp)) (readyForSolver solver s lp)
      (2 * lp.encode.length + 2) := by
  have empty : store solver s (LPStreamAppend.finishedBuffer lp) (solverInput solver) = [] := by
    change TimedTransducer.isolatedStack solver.machine.tm solver.machine.tm.k₁ [] solver.machine.tm.k₀ = []
    simp [TimedTransducer.isolatedStack]
  exact LPStreamAppend.finishInTime (finishLayout solver) _ lp (List.map_id _).symm empty rfl

/-- After the last field visit, one linear reversal leaves the canonical
serialized LP on the solver's input tape. -/
def fieldLoopAndFinishInTime (solver : KhachiyanBinarySolver) (lp : EncodedRationalLP)
    (body : Routine (StreamAlphabet solver R)) (counter : R) (state : ℕ → RegisterState R)
    (visitTime : ℕ → ℕ) (bound : ℕ)
    (counterValue : ∀ i ≤ lp.entries.length, (state i).bank counter = ((lp.entries.length - i : ℕ) : ℚ))
    (visit : ∀ i (hi : i < lp.entries.length), body.Runs
      (store solver (state i) (prefixBuffer lp i))
      (store solver (state (i + 1)) ((encodeRational lp.entries[i]).reverse ++ prefixBuffer lp i)) (visitTime i))
    (bounded : ∀ i < lp.entries.length, visitTime i ≤ bound) :
    ((fieldLoop solver body counter).followedBy (finishRoutine solver)).Runs
      (store solver (state 0) (LPStreamAppend.headerBuffer lp)) (readyForSolver solver (state lp.entries.length) lp)
      ((lp.entries.length * (2 + bound) + 2) + (2 * lp.encode.length + 2)) :=
  Routine.followedByInTime _ _ (fieldLoopInTime solver lp body counter state visitTime bound counterValue visit bounded)
    (finishInTime solver (state lp.entries.length) lp)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
