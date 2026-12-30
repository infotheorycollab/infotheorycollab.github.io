import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyFromSource
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTimedRoutineHalt

/-! # The ordinary finite-stack binary rate-estimator machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource

open Turing RationalRegisters ReducerCanonicalLayout SourceCanonicalParsing
open scoped BigOperators

variable {k l : ℕ} {W : Type} [DecidableEq W] [Fintype W] {Ω : W → Type}

private instance : Fintype RateReplyClient.Tape :=
  ⟨{.word, .scratch, .metadata, .replies}, by intro t; cases t <;> simp⟩

instance trackFintype (solver : KhachiyanBinarySolver) (k l : ℕ) : Fintype (Track solver k l W) := by
  letI : Fintype (Stack solver (AxisBank k l)) := inferInstance
  letI : Fintype (Parser k l).K := (Parser k l).kFin
  letI : Fintype (SourceCanonicalParsing.Track k l) :=
    inferInstanceAs (Fintype ((Parser k l).K ⊕ SourceCanonicalParsing.Extra k l))
  letI : Fintype (MeasuredTrack k l) :=
    inferInstanceAs (Fintype (SourceCanonicalParsing.Track k l ⊕ EncodedInputLength.RationalTape))
  letI : Fintype (RateReducerController.Track solver) := (RateReducerController.seededMachine solver).kFin
  letI : Fintype (RateReplyPipeline.Core solver) :=
    inferInstanceAs (Fintype (RateReducerController.Track solver ⊕ RateReducerMachine.Track))
  letI : Fintype (Retained k l W) := inferInstanceAs (Fintype ((MeasuredTrack k l ⊕ Bool) ⊕ W))
  infer_instance

abbrev outputTape (solver : KhachiyanBinarySolver) : Track solver k l W :=
  RateReplyPipeline.outputTape (R := AxisBank k l) (E := Retained k l W) solver

noncomputable def machine (solver : KhachiyanBinarySolver) (k l : ℕ)
    (visit : Routine (Alphabet solver k l Ω)) : FinTM2 :=
  TimedRoutineHalt.machine (routine solver k l visit) inputTape (outputTape solver)

theorem machineFiniteAlphabet (solver : KhachiyanBinarySolver)
    (finiteSolver : ∀ t, Finite (solver.machine.tm.Γ t)) (finiteExtra : ∀ t, Finite (Ω t))
    (visit : Routine (Alphabet solver k l Ω)) (t : (machine solver k l visit).K) :
    Finite ((machine solver k l visit).Γ t) :=
  finiteAlphabet solver finiteSolver finiteExtra t

noncomputable def binaryMachine (solver : KhachiyanBinarySolver) (k l : ℕ)
    (visit : Routine (Alphabet solver k l Ω)) : TM2ComputableAux Bool Bool where
  tm := machine solver k l visit
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

noncomputable def outputTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (visit : Routine (Alphabet solver I.k I.l Ω)) (S H visitTime : ℕ) : ℕ :=
  TimedRoutineHalt.time (routine solver I.k I.l visit) inputTape (outputTape solver)
    I.binaryEncoding.length (time solver I S H visitTime)

/-- The clean standard output is the exact canonical code of the rate estimate. -/
noncomputable def outputsInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] {S H : ℕ}
    (visit : RateReplyClient.Visit solver I gridFields
      (RateReplyClient.outputTapes (RateReplyPipeline.gridExtra solver I (retained (Ω := Ω) solver I))
        RateReplyClient.Buffers.empty) (gridWidth solver I S))
    (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hγ : 0 < I.tolerance)
    (hD : 0 ≤ I.D) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (mesh : I.GridMeshBound S) (height : RateReplyReduce.Height solver I H) :
    TM2OutputsInTime (machine solver I.k I.l visit.routine) I.binaryEncoding
      (some (encodeRational (I.solve solver))) (outputTime solver I visit.routine S H visit.time) :=
  TimedRoutineHalt.outputsInTime (routine solver I.k I.l visit.routine) inputTape (outputTape solver)
    I.binaryEncoding (encodeRational (I.solve solver)) (inputStore_input solver I)
    (inputStore_other solver I) (result_output solver I)
    (inTime solver I visit hk hl hd hγ hD hP0 hP1 mesh height)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource
