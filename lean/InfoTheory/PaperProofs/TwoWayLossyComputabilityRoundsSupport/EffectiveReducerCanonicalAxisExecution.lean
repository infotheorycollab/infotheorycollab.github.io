import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalAxisBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalFramePipeline
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding

/-! # Run the two penalty-axis initializers after the exact framed metadata preamble -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer
open SourceCanonicalParsing (MeasuredTrack MeasuredAlphabet measuredSource)
open scoped BigOperators

variable {k l : ℕ}

abbrev AxisTape (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  (Stack solver (AxisBank k l) ⊕ MeasuredTrack k l) ⊕ FrameExtra

abbrev AxisAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (LPCallMachine.Alphabet (Alphabet solver (AxisBank k l)) (MeasuredAlphabet k l))
    FrameExtraAlphabet

instance axisTapeDecidableEq (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (AxisTape solver k l) := by
  letI : DecidableEq (Stack solver (AxisBank k l)) := axisStackDecidableEq solver k l
  letI : DecidableEq (MeasuredTrack k l) := inferInstance
  letI : DecidableEq (Stack solver (AxisBank k l) ⊕ MeasuredTrack k l) := instDecidableEqSum
  exact instDecidableEqSum

instance axisTapeFintype (solver : KhachiyanBinarySolver) (k l : ℕ) : Fintype (AxisTape solver k l) := by
  letI : Fintype (Stack solver (AxisBank k l)) := inferInstance
  letI : Fintype (SourceCanonicalParsing.Parser k l).K := (SourceCanonicalParsing.Parser k l).kFin
  letI : Fintype (SourceCanonicalParsing.Track k l) :=
    inferInstanceAs (Fintype ((SourceCanonicalParsing.Parser k l).K ⊕ SourceCanonicalParsing.Extra k l))
  letI : Fintype (MeasuredTrack k l) :=
    inferInstanceAs (Fintype (SourceCanonicalParsing.Track k l ⊕ EncodedInputLength.RationalTape))
  change Fintype ((Stack solver (AxisBank k l) ⊕ MeasuredTrack k l) ⊕ FrameExtra)
  infer_instance

theorem axisFiniteAlphabet (solver : KhachiyanBinarySolver)
    (finite : ∀ j, Finite (solver.machine.tm.Γ j)) (t : AxisTape solver k l) :
    Finite (AxisAlphabet solver k l t) := by
  rcases t with ((t | t) | t) | (b | ⟨⟩)
  · exact RationalPrimitiveTemplate.executionMachine_finiteAlphabet solver .add finite t
  · exact inferInstanceAs (Finite Bool)
  · exact SourceCanonicalParsing.measuredFiniteAlphabet t
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite (Option Bool))

/-- Share the previous register tapes, original bytes, and prepared frame with the axis machine. -/
def axisSourceWiring (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (FrameAlphabet solver k l) (AxisAlphabet solver k l) where
  tape := ((registerWiring solver (Function.Embedding.inl : Register k l ↪ AxisBank k l)).tape.sumMap
    (Function.Embedding.refl (MeasuredTrack k l))).sumMap (Function.Embedding.refl FrameExtra)
  alphabet
    | .inl (.inl t) => (registerWiring solver (Function.Embedding.inl : Register k l ↪ AxisBank k l)).alphabet t
    | .inl (.inr _) => Equiv.refl _
    | .inr _ => Equiv.refl _

private def axisBankWiring (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (Alphabet solver (AxisBank k l)) (AxisAlphabet solver k l) where
  tape := Function.Embedding.inl.trans Function.Embedding.inl
  alphabet _ := Equiv.refl _

abbrev axisInputTape (solver : KhachiyanBinarySolver) : AxisTape solver k l := .inl (.inr measuredSource)
abbrev axisFrameTape (solver : KhachiyanBinarySolver) : AxisTape solver k l := .inr (.inr ())

/-- The axis arithmetic changes only its selected numerical tapes. -/
noncomputable def axesStore (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : ∀ t, List (Alphabet solver (AxisBank I.k I.l) t)) : ∀ t, List (AxisAlphabet solver I.k I.l t)
  | .inl (.inl t) => s t
  | .inl (.inr t) => frameStore solver I (result I) I.reducerScalarFrame (.inl (.inr t))
  | .inr t => frameStore solver I (result I) I.reducerScalarFrame (.inr t)

private theorem axesStore_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (base s : ∀ t, List (Alphabet solver (AxisBank I.k I.l) t)) :
    RoutineTapeEmbedding.tapes (axisBankWiring solver) (axesStore solver I base) s = axesStore solver I s := by
  let w := axisBankWiring (k := I.k) (l := I.l) solver
  funext t
  rcases t with (t | t) | t
  · exact (RoutineTapeEmbedding.tapes_at w _ s t).trans (List.map_id _)
  · have h : ¬ ∃ j, w.tape j = .inl (.inr t) := by
      rintro ⟨j, e⟩
      change Sum.inl (Sum.inl j) = Sum.inl (Sum.inr t) at e
      cases e
    exact RoutineTapeEmbedding.tapes_other w _ s h
  · have h : ¬ ∃ j, w.tape j = .inr t := by
      rintro ⟨j, e⟩
      change Sum.inl (Sum.inl j) = Sum.inr t at e
      cases e
    exact RoutineTapeEmbedding.tapes_other w _ s h

theorem framedEndpoint_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    RoutineTapeEmbedding.tapes (axisSourceWiring solver) (fun _ => [])
      (frameStore solver I (result I) I.reducerScalarFrame) = axesStore solver I (paddedBank solver I) := by
  let w := axisSourceWiring (k := I.k) (l := I.l) solver
  let prev := frameStore solver I (result I) I.reducerScalarFrame
  funext t
  rcases t with ((a | ((r | f) | ⟨⟩)) | t) | t
  · exact (RoutineTapeEmbedding.tapes_at w (fun _ => []) prev (.inl (.inl (.inl a)))).trans (List.map_id _)
  · exact (RoutineTapeEmbedding.tapes_at w (fun _ => []) prev (.inl (.inl (slot r)))).trans (List.map_id _)
  · have h : ¬ ∃ j, w.tape j = .inl (.inl (slot (.inr f))) := by
      rintro ⟨((j | (r | ⟨⟩)) | t) | t, e⟩ <;> cases e
    exact RoutineTapeEmbedding.tapes_other w (fun _ => []) prev h
  · exact (RoutineTapeEmbedding.tapes_at w (fun _ => []) prev (.inl (.inl scratch))).trans (List.map_id _)
  · exact (RoutineTapeEmbedding.tapes_at w (fun _ => []) prev (.inl (.inr t))).trans (List.map_id _)
  · exact (RoutineTapeEmbedding.tapes_at w (fun _ => []) prev (.inr t)).trans (List.map_id _)

@[simp] theorem axesStore_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : ∀ t, List (Alphabet solver (AxisBank I.k I.l) t)) :
    axesStore solver I s (axisInputTape solver) = I.binaryEncoding :=
  frameStore_input solver I (result I) I.reducerScalarFrame

@[simp] theorem axesStore_frame (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : ∀ t, List (Alphabet solver (AxisBank I.k I.l) t)) :
    axesStore solver I s (axisFrameTape solver) = I.reducerScalarFrame := rfl

@[simp] theorem axesStore_register (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (AxisBank I.k I.l)) (r : AxisBank I.k I.l) :
    axesStore solver I (memory solver s) (.inl (.inl (slot r))) = encodeRational (s.bank r) := rfl

noncomputable def axisRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (AxisAlphabet solver k l) :=
  (RoutineTapeEmbedding.routine (axisBankWiring solver) (axisSeedRoutine solver k l)).followedBy
    (RoutineTapeEmbedding.routine (axisBankWiring solver) (RatePenaltyAxes.routine solver axisFields))

noncomputable def axisTime (solver : KhachiyanBinarySolver) (k l B S : ℕ) : ℕ :=
  ((axisLiterals k l).length + 1) + RatePenaltyAxes.budget solver B S

/-- Seed only the fresh traversal and work registers, then physically execute both exact axis initializers. -/
noncomputable def axesInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) {B S : ℕ}
    (fit : BankFits B (result I)) (words : ReducerSourceMetadata.ResultWords I layout (result I))
    (pos : RatePenaltyAxes.Positive I) (bound : I.GridMeshBound S) :
    (axisRoutine solver I.k I.l).Runs (axesStore solver I (paddedBank solver I))
      (axesStore solver I (memory solver (axesResult I))) (axisTime solver I.k I.l B S) ×
    PLift (RatePenaltyAxes.Ready axisFields (axesResult I) I (RatePenaltyAxes.resultHeight B S)) := by
  have seedRun := RoutineTapeEmbedding.inTime (axisBankWiring solver) (axisSeedRoutine solver I.k I.l)
    (axesStore solver I (paddedBank solver I)) (axisSeedInTime solver I)
  rw [axesStore_eq, axesStore_eq] at seedRun
  have axisRun := RatePenaltyAxes.inTime solver axisFields (axisInputs I words) pos bound (axesSeed_fits I fit)
  have wired := RoutineTapeEmbedding.inTime (axisBankWiring solver) (RatePenaltyAxes.routine solver axisFields)
    (axesStore solver I (paddedBank solver I)) axisRun
  rw [axesStore_eq, axesStore_eq] at wired
  exact ⟨Routine.followedByInTime _ _ seedRun wired, ⟨axesReady I fit words pos bound⟩⟩

/-- Run either stage independently using the concrete output store of the framed metadata preamble. -/
noncomputable def framedAxesInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) {B S : ℕ}
    (fit : BankFits B (result I)) (words : ReducerSourceMetadata.ResultWords I layout (result I))
    (pos : RatePenaltyAxes.Positive I) (bound : I.GridMeshBound S) :
    (axisRoutine solver I.k I.l).Runs
      (RoutineTapeEmbedding.tapes (axisSourceWiring solver) (fun _ => [])
        (frameStore solver I (result I) I.reducerScalarFrame))
      (axesStore solver I (memory solver (axesResult I))) (axisTime solver I.k I.l B S) ×
    PLift (RatePenaltyAxes.Ready axisFields (axesResult I) I (RatePenaltyAxes.resultHeight B S)) := by
  rw [framedEndpoint_eq]
  exact axesInTime solver I fit words pos bound

noncomputable def sourceAxesStart (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (AxisAlphabet solver I.k I.l t) :=
  RoutineTapeEmbedding.tapes (axisSourceWiring solver) (fun _ => []) (frameStart solver I)

@[simp] theorem sourceAxesStart_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    sourceAxesStart solver I (axisInputTape solver) = I.binaryEncoding := by
  have h := RoutineTapeEmbedding.tapes_at (axisSourceWiring solver) (fun _ => []) (frameStart solver I)
    (frameInputTape solver)
  change sourceAxesStart solver I (axisInputTape solver) = (frameStart solver I (frameInputTape solver)).map id at h
  rw [frameStart_input, List.map_id] at h
  exact h

theorem sourceAxesStart_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    {t : AxisTape solver I.k I.l} (h : t ≠ axisInputTape solver) :
    sourceAxesStart solver I t = [] := by
  let w := axisSourceWiring (k := I.k) (l := I.l) solver
  by_cases ht : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := ht
    change RoutineTapeEmbedding.tapes w (fun _ => []) (frameStart solver I) (w.tape j) = []
    rw [RoutineTapeEmbedding.tapes_at, frameStart_other solver I (fun e => h (by subst j; rfl)), List.map_nil]
  · exact RoutineTapeEmbedding.tapes_other w _ _ ht

noncomputable def sourceAxesRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (AxisAlphabet solver k l) :=
  (RoutineTapeEmbedding.routine (axisSourceWiring solver) (framedMetadataRoutine solver k l)).followedBy
    (axisRoutine solver k l)

abbrev metadataWidth (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : ℕ :=
  ReducerSourceMetadata.finalWidth solver I (seedHeight I)

noncomputable def sourceAxesTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  framedMetadataTime solver I + axisTime solver I.k I.l (metadataWidth solver I) S

/-- Start from one binary source tape and reach the starting configuration of
the ordered penalty controller. The reducer frame remains available. -/
noncomputable def sourceAxesInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) {S : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance) (hD : 0 ≤ I.D)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) (bound : I.GridMeshBound S) :
    (sourceAxesRoutine solver I.k I.l).Runs (sourceAxesStart solver I)
      (axesStore solver I (memory solver (axesResult I))) (sourceAxesTime solver I S) ×
    PLift (RatePenaltyAxes.Ready axisFields (axesResult I) I (RatePenaltyAxes.resultHeight (metadataWidth solver I) S) ∧
      ReducerSourceMetadata.ResultWords I layout (result I)) := by
  have prep := framedMetadataInTime solver I hk hl hγ hD.1 hD.2 hP0 hP1
  have wired := RoutineTapeEmbedding.inTime (axisSourceWiring solver) (framedMetadataRoutine solver I.k I.l)
    (fun _ => []) prep.1
  rw [framedEndpoint_eq] at wired
  have next := axesInTime solver I prep.2.down.2 prep.2.down.1
    (RatePenaltyAxes.Positive.ofInput I hk hl hD hγ) bound
  exact ⟨Routine.followedByInTime _ _ wired next.1, ⟨next.2.down, prep.2.down.1⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
