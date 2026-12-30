import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalSolver
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTimedRoutineHalt

/-! # A single finite stack machine on the original rational source word -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open StateTransition Turing TimedTransducer LPFieldProducer
open scoped BigOperators

abbrev originalOutput (solver : KhachiyanBinarySolver) (k l : ℕ) : SourceTrack solver k l :=
  .inr (solverTrack solver solver.machine.tm.k₁)

noncomputable def originalMachine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) : FinTM2 :=
  TimedRoutineHalt.machine (originalSolverRoutine solver k l ix iy) (sourceInput solver k l) (originalOutput solver k l)

/-- Reading the solver's output symbols as bits recovers exactly the rational
optimum, with no unread suffix. -/
theorem decodeOriginalOutput (solver : KhachiyanBinarySolver) (q : ℚ) :
    decodeRational (((encodeRational q).map solver.machine.outputAlphabet.symm).map solver.machine.outputAlphabet) =
      some (q, []) := by
  have words : (((encodeRational q).map solver.machine.outputAlphabet.symm).map solver.machine.outputAlphabet) =
      encodeRational q := by
    simp [List.map_map, Function.comp_def]
  rw [words]
  simpa only [List.append_nil] using decodeRational_encode q []

/-- The original source machine uses finite alphabets on every tape if
the cited binary LP machine does. -/
theorem originalMachine_finiteAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l)
    (finite : ∀ t, Finite (solver.machine.tm.Γ t)) (t : (originalMachine solver k l ix iy).K) :
    Finite ((originalMachine solver k l ix iy).Γ t) := by
  change SourceTrack solver k l at t
  rcases t with t | ((t | (r | ⟨⟩)) | b)
  · exact SourceCanonicalParsing.measuredFiniteAlphabet t
  · exact RationalPrimitiveTemplate.executionMachine_finiteAlphabet solver .add finite t
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Bool)

noncomputable def originalRunTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) : ℕ :=
  let r := originalSolverRoutine solver I.k I.l ix iy
  let coreTime := originalSetupTime solver I hk hl + originalMatrixTime solver I hk hl ix iy hn
  TimedRoutineHalt.time r (sourceInput solver I.k I.l) (originalOutput solver I.k I.l) I.binaryEncoding.length coreTime

private theorem originalSolverFinish_output (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) :
    originalSolverFinish solver I hk hl ix iy hn (originalOutput solver I.k I.l) =
      (encodeRational (solver.solve (originalMatrix I hk hl hn).toEncoded)).map solver.machine.outputAlphabet.symm := by
  rw [originalSolverFinish]
  exact (RoutineTapeEmbedding.tapes_at _ _ _ (solverTrack solver solver.machine.tm.k₁)).trans
    ((List.map_id _).trans (reply_word _ _ _))

/-- Binary input and output endpoints agree with the ordinary finite-machine
interface. The time includes removing every remaining working word and restoring
the initial local control state. -/
noncomputable def originalMachineInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) (hN : 0 < (originalBernsteinMesh I hk hl).N)
    (hD : 0 ≤ I.D) (hε : 0 < I.tolerance) (hp : ∀ z, 0 ≤ I.p z) (hp₁ : ∑ z, I.p z = 1)
    (hpWidth : ∀ z, BernsteinRatHeight (I.p z) (initialWidth I.k I.l I.binaryEncoding.length))
    (hεWidth : BernsteinRatHeight I.tolerance (initialWidth I.k I.l I.binaryEncoding.length))
    (feasible : ∃ c, (originalMatrix I hk hl hn).toEncoded.feasible c)
    (bounded : (originalMatrix I hk hl hn).toEncoded.objectiveBoundedBelow) :
    TM2OutputsInTime (originalMachine solver I.k I.l ix iy) I.binaryEncoding
      (some ((encodeRational (solver.solve (originalMatrix I hk hl hn).toEncoded)).map solver.machine.outputAlphabet.symm))
      (originalRunTime solver I hk hl ix iy hn) :=
  TimedRoutineHalt.outputsInTime _ _ _ _ _
    (sourceLoadStart_input solver I) (fun _ => sourceLoadStart_other solver I)
    (originalSolverFinish_output solver I hk hl ix iy hn)
    (originalSolverInTime solver I hk hl ix iy hn hN hD hε hp hp₁ hpWidth hεWidth feasible bounded)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
