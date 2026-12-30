import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamFinalize

/-! # Run the certified LP solver on the completed producer tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

open StateTransition Turing TimedTransducer

variable {R : Type} [DecidableEq R]

abbrev solverTrack (solver : KhachiyanBinarySolver) (i : solver.machine.tm.K) : Stack solver R ⊕ Bool :=
  .inl (.inl (.inr (.inl i)))

private def solverWiring (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout solver.machine.tm.Γ (StreamAlphabet solver R) where
  tape := ⟨solverTrack solver, by intro i j e; exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj e)))⟩
  alphabet _ := Equiv.refl _

def solverCallee (solver : KhachiyanBinarySolver) : Routine solver.machine.tm.Γ where
  Label := solver.machine.tm.Λ
  State := solver.machine.tm.σ
  labelFinite := solver.machine.tm.ΛFin
  stateFinite := solver.machine.tm.σFin
  entry := solver.machine.tm.main
  initialState := solver.machine.tm.initialState
  finalState := solver.machine.tm.initialState
  code := solver.machine.tm.m

def solverRoutine (solver : KhachiyanBinarySolver) : Routine (StreamAlphabet solver R) :=
  RoutineTapeEmbedding.routine (solverWiring solver) (solverCallee solver)

noncomputable def withReply (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    ∀ k, List (StreamAlphabet solver R k) :=
  RoutineTapeEmbedding.tapes (solverWiring solver) (readyForSolver solver s lp)
    (haltList solver.machine.tm ((encodeRational (solver.solve lp)).map solver.machine.outputAlphabet.symm)).stk

private theorem ready_compatible (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    RoutineTapeEmbedding.tapes (solverWiring solver) (readyForSolver solver s lp)
      (initList solver.machine.tm (lp.encode.map solver.machine.inputAlphabet.symm)).stk = readyForSolver solver s lp := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro i
  change readyForSolver solver s lp (solverTrack solver i) =
    ((initList solver.machine.tm (lp.encode.map solver.machine.inputAlphabet.symm)).stk i).map id
  rw [List.map_id, init_stacks]
  have empty : store solver s (LPStreamAppend.finishedBuffer lp) (solverTrack solver i) = [] := by
    change isolatedStack solver.machine.tm solver.machine.tm.k₁ [] i = []
    simp [isolatedStack]
  by_cases source : i = solver.machine.tm.k₀
  · subst i
    rw [isolatedStack_at]
    exact readyForSolver_word solver s lp
  · have different : solverTrack solver (R := R) i ≠ solverInput solver :=
      fun e => source ((solverWiring solver (R := R)).tape.injective e)
    rw [readyForSolver, Function.update_of_ne different, empty, isolatedStack, Function.update_of_ne source]

theorem reply_word (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP) :
    withReply solver s lp (solverTrack solver solver.machine.tm.k₁) =
      (encodeRational (solver.solve lp)).map solver.machine.outputAlphabet.symm := by
  have h := RoutineTapeEmbedding.tapes_at (solverWiring solver) (readyForSolver solver s lp)
    (haltList solver.machine.tm ((encodeRational (solver.solve lp)).map solver.machine.outputAlphabet.symm)).stk solver.machine.tm.k₁
  change withReply solver s lp (solverTrack solver solver.machine.tm.k₁) =
    ((haltList solver.machine.tm ((encodeRational (solver.solve lp)).map solver.machine.outputAlphabet.symm)).stk
      solver.machine.tm.k₁).map id at h
  simpa only [halt_stacks, isolatedStack_at, List.map_id] using h

def solverTime (solver : KhachiyanBinarySolver) (lp : EncodedRationalLP) : ℕ :=
  solver.prefactor * (lp.numVariables + lp.numConstraints + lp.maxBitLength + 1) ^ solver.degree

/-- The producer's assembled binary input activates the cited solver while
the producer's registers and stream remain on their own tapes. -/
noncomputable def solverInTime (solver : KhachiyanBinarySolver) (s : RegisterState R) (lp : EncodedRationalLP)
    (feasible : ∃ x, lp.feasible x) (bounded : lp.objectiveBoundedBelow) :
    (solverRoutine solver).Runs (readyForSolver solver s lp) (withReply solver s lp) (solverTime solver lp) := by
  letI := solver.machine.tm.kDecidableEq
  have actual : (solverCallee solver).Runs (initList solver.machine.tm (lp.encode.map solver.machine.inputAlphabet.symm)).stk
      (haltList solver.machine.tm ((encodeRational (solver.solve lp)).map solver.machine.outputAlphabet.symm)).stk
      (solverTime solver lp) := solver.outputsInTime lp feasible bounded
  have shared := RoutineTapeEmbedding.inTime (solverWiring solver) (solverCallee solver) (readyForSolver solver s lp) actual
  rw [ready_compatible] at shared
  exact shared

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
