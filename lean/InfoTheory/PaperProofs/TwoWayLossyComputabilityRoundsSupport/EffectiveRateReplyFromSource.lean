import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyPipeline
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalAxisExecution

/-! # Compose the original binary source, dual-grid visits, and the exact rate fold -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource

open RationalRegisters ReducerCanonicalLayout RateReplyPipeline
open SourceCanonicalParsing (MeasuredTrack MeasuredAlphabet measuredSource)
open scoped BigOperators

variable {k l : ℕ} {W : Type} [DecidableEq W] {Ω : W → Type}

abbrev Retained (k l : ℕ) (W : Type) := (MeasuredTrack k l ⊕ Bool) ⊕ W

instance retainedDecidableEq (k l : ℕ) : DecidableEq (Retained k l W) := by
  letI : DecidableEq (MeasuredTrack k l) := inferInstance
  letI : DecidableEq (MeasuredTrack k l ⊕ Bool) := instDecidableEqSum
  exact instDecidableEqSum

abbrev Extra (k l : ℕ) {W : Type} (Ω : W → Type) :=
  LPCallMachine.Alphabet (LPCallMachine.Alphabet (MeasuredAlphabet k l) (fun _ : Bool => Bool)) Ω

abbrev Alphabet (solver : KhachiyanBinarySolver) (k l : ℕ) {W : Type} (Ω : W → Type) :=
  RateReplyPipeline.Alphabet solver (AxisBank k l) (Extra k l Ω)

abbrev Track (solver : KhachiyanBinarySolver) (k l : ℕ) (W : Type) :=
  Stack solver (AxisBank k l) ⊕
    (RateReplyClient.Tape ⊕ (Bool ⊕ (RateReplyPipeline.Core solver ⊕ Retained k l W)))

omit [DecidableEq W] in
theorem finiteAlphabet (solver : KhachiyanBinarySolver)
    (finiteSolver : ∀ t, Finite (solver.machine.tm.Γ t)) (finiteExtra : ∀ t, Finite (Ω t))
    (t : Track solver k l W) : Finite (Alphabet solver k l Ω t) := by
  rcases t with t | (t | (b | ((t | t) | ((m | b) | w))))
  · exact axisFiniteAlphabet solver finiteSolver (.inl (.inl t))
  · cases t <;> apply inferInstance
  · exact inferInstanceAs (Finite (Option Bool))
  · exact RateReducerController.seededMachine_finiteAlphabet solver finiteSolver t
  · exact RateReducerMachine.finiteAlphabet t
  · exact SourceCanonicalParsing.measuredFiniteAlphabet m
  · exact inferInstanceAs (Finite Bool)
  · exact finiteExtra w

private def sourceTape (solver : KhachiyanBinarySolver) : AxisTape solver k l → Track solver k l W
  | .inl (.inl t) => .inl t
  | .inl (.inr t) => extraTape (.inl (.inl t))
  | .inr (.inl b) => extraTape (.inl (.inr b))
  | .inr (.inr ()) => coreTape (RateReplyScalarLoad.scalarTape solver)

def sourceWire (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (AxisAlphabet solver k l) (Alphabet solver k l Ω) where
  tape := ⟨sourceTape solver, by
    rintro ((a | b) | (c | ⟨⟩)) ((d | e) | (f | ⟨⟩)) h <;> simp_all [sourceTape]⟩
  alphabet t := by rcases t with ((t | t) | (b | ⟨⟩)) <;> exact Equiv.refl _

abbrev inputTape {solver : KhachiyanBinarySolver} : Track solver k l W :=
  extraTape (.inl (.inl measuredSource))

noncomputable def retained (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (Extra I.k I.l Ω t)
  | .inl (.inl t) => axesStore solver I (memory solver (axesResult I)) (.inl (.inr t))
  | .inl (.inr b) => axesStore solver I (memory solver (axesResult I)) (.inr (.inl b))
  | .inr _ => []

noncomputable def inputStore (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (Alphabet solver I.k I.l Ω t) :=
  RoutineTapeEmbedding.tapes (sourceWire solver) (fun _ => []) (sourceAxesStart solver I)

omit [DecidableEq W] in
@[simp] theorem inputStore_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    inputStore (Ω := Ω) solver I inputTape = I.binaryEncoding := by
  have h := RoutineTapeEmbedding.tapes_at (sourceWire (Ω := Ω) solver) (fun _ => []) (sourceAxesStart solver I)
    (axisInputTape solver)
  change _ = (sourceAxesStart solver I (axisInputTape solver)).map id at h
  rwa [List.map_id, sourceAxesStart_input] at h

omit [DecidableEq W] in
theorem inputStore_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (t : Track solver I.k I.l W) (ht : t ≠ inputTape) : inputStore (Ω := Ω) solver I t = [] := by
  change RoutineTapeEmbedding.tapes (sourceWire (Ω := Ω) solver) (fun _ => []) (sourceAxesStart solver I) t = []
  by_cases h : ∃ j, (sourceWire (Ω := Ω) solver).tape j = t
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at, sourceAxesStart_other solver I (fun eq => ht (by subst j; rfl)), List.map_nil]
  · exact RoutineTapeEmbedding.tapes_other _ _ _ h

private theorem axesEndpoint (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    RoutineTapeEmbedding.tapes (sourceWire (Ω := Ω) solver) (fun _ => [])
      (axesStore solver I (memory solver (axesResult I))) =
    RateReplyPipeline.start solver I (retained (Ω := Ω) solver I) (axesResult I) := by
  funext t
  by_cases h : ∃ j, (sourceWire (Ω := Ω) solver).tape j = t
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    rcases j with ((t | t) | (b | ⟨⟩))
    · exact List.map_id _
    · exact List.map_id _
    · exact List.map_id _
    · exact (List.map_id _).trans (axesStore_frame solver I (memory solver (axesResult I)))
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ h]
    rcases t with t | (t | (b | (t | ((j | b) | w))))
    · exact (h ⟨.inl (.inl t), rfl⟩).elim
    · cases t <;> rfl
    · cases b <;> rfl
    · rcases t with t | t
      · rfl
      · cases t <;> first | rfl | exact (h ⟨.inr (.inr ()), rfl⟩).elim
    · exact (h ⟨.inl (.inr j), rfl⟩).elim
    · exact (h ⟨.inr (.inl b), rfl⟩).elim
    · rfl

abbrev gridWidth (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (S : ℕ) :=
  RatePenaltyAxes.resultHeight (metadataWidth solver I) S

noncomputable def routine (solver : KhachiyanBinarySolver) (k l : ℕ)
    (visit : Routine (Alphabet solver k l Ω)) : Routine (Alphabet solver k l Ω) :=
  (RoutineTapeEmbedding.routine (sourceWire solver) (sourceAxesRoutine solver k l)).followedBy
    (RateReplyPipeline.routine solver gridFields visit)

variable (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
variable [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]

noncomputable def time (S H visitTime : ℕ) : ℕ :=
  sourceAxesTime solver I S + RateReplyPipeline.time solver I (gridWidth solver I S) H visitTime

noncomputable def result :
    ∀ t, List (Alphabet solver I.k I.l Ω t) :=
  RateReplyPipeline.finish solver I (retained (Ω := Ω) solver I) gridFields (axesResult I)

/-- Start on the original binary source and reach the canonical rate estimate
using the one certified backend call for each grid visit. -/
noncomputable def inTime {S H : ℕ}
    (visit : RateReplyClient.Visit solver I gridFields
      (RateReplyClient.outputTapes (gridExtra solver I (retained (Ω := Ω) solver I)) RateReplyClient.Buffers.empty)
      (gridWidth solver I S))
    (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hγ : 0 < I.tolerance)
    (hD : 0 ≤ I.D) (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (mesh : I.GridMeshBound S) (height : RateReplyReduce.Height solver I H) :
    (routine solver I.k I.l visit.routine).Runs (inputStore (Ω := Ω) solver I)
      (result (Ω := Ω) solver I) (time solver I S H visit.time) := by
  have preamble := sourceAxesInTime solver I hk hl hγ hD hP0 hP1 mesh
  have beginRun := RoutineTapeEmbedding.inTime (sourceWire (Ω := Ω) solver) (sourceAxesRoutine solver I.k I.l)
    (fun _ => []) preamble.1
  rw [axesEndpoint] at beginRun
  have ready := preamble.2.down.1
  have mainRun := RateReplyPipeline.inTime solver I gridFields (retained (Ω := Ω) solver I) visit
    ready.gridFits ready.controller hk hl hd height
  exact Routine.followedByInTime _ _ beginRun mainRun

omit [DecidableEq W] in
@[simp] theorem result_output :
    result (Ω := Ω) solver I (RateReplyPipeline.outputTape (R := AxisBank I.k I.l) (E := Retained I.k I.l W) solver) =
      encodeRational (I.solve solver) :=
  RateReplyPipeline.finish_output solver I (retained (Ω := Ω) solver I) gridFields (axesResult I)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFromSource
