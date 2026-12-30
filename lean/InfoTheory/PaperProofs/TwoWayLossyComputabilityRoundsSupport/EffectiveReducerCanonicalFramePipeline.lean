import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalFrame

/-! # Execute the metadata frame preamble from the original binary source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer
open ReducerEntropyLayout.Timing
open scoped BigOperators

variable {k l : ℕ}

private def frameExtension (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (MemoryAlphabet solver k l) (FrameAlphabet solver k l) where
  tape := Function.Embedding.inl
  alphabet _ := Equiv.refl _

private def liftMemory (solver : KhachiyanBinarySolver) (s : ∀ t, List (MemoryAlphabet solver k l t)) :
    ∀ t, List (FrameAlphabet solver k l t) :=
  LPCallMachine.joinTapes s (fun _ => [])

private theorem liftMemory_eq (solver : KhachiyanBinarySolver) (s : ∀ t, List (MemoryAlphabet solver k l t)) :
    RoutineTapeEmbedding.tapes (frameExtension solver) (fun _ => []) s = liftMemory solver s := by
  funext t
  rcases t with t | t
  · exact (RoutineTapeEmbedding.tapes_at (frameExtension solver) _ s t).trans (List.map_id _)
  · have h : ¬ ∃ j, (frameExtension (k := k) (l := l) solver).tape j = .inr t := by
      rintro ⟨j, e⟩
      cases e
    exact RoutineTapeEmbedding.tapes_other (frameExtension solver) _ s h

private theorem liftFinal_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    liftMemory solver (storeWith solver I (memory solver (result I))) = frameStore solver I (result I) [] := by
  funext t
  rcases t with t | (b | ⟨⟩) <;> rfl

/-- The only populated tape is the original binary input, including tolerance. -/
noncomputable def frameStart (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (FrameAlphabet solver I.k I.l t) :=
  liftMemory solver (startMemory solver I)

abbrev frameInputTape (solver : KhachiyanBinarySolver) : FrameTape solver k l := .inl (inputTape solver)

@[simp] theorem frameStart_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    frameStart solver I (frameInputTape solver) = I.binaryEncoding := startMemory_source solver I

theorem frameStart_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    {t : FrameTape solver I.k I.l} (h : t ≠ frameInputTape solver) : frameStart solver I t = [] := by
  rcases t with t | t
  · exact startMemory_other solver I (fun e => h (congrArg Sum.inl e))
  · rfl

noncomputable def framedMetadataRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (FrameAlphabet solver k l) :=
  (RoutineTapeEmbedding.routine (frameExtension solver) (routine solver k l)).followedBy
    (frameRoutine solver k l)

noncomputable def framedMetadataTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : ℕ :=
  time solver I + frameTime I

/-- Execute the source-to-frame preamble and retain the numerical bank for the axes. -/
noncomputable def framedMetadataInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance) (hD₁ : 0 ≤ I.D.1) (hD₂ : 0 ≤ I.D.2)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    (framedMetadataRoutine solver I.k I.l).Runs (frameStart solver I)
      (frameStore solver I (result I) I.reducerScalarFrame) (framedMetadataTime solver I) ×
    PLift (ReducerSourceMetadata.ResultWords I layout (result I) ∧
      BankFits (ReducerSourceMetadata.finalWidth solver I (seedHeight I)) (result I)) := by
  have run := inTime solver I hk hl hγ hD₁ hD₂ hP0 hP1
  have lifted := RoutineTapeEmbedding.inTime (frameExtension solver) (routine solver I.k I.l)
    (fun _ => []) run.1
  rw [liftMemory_eq, liftMemory_eq, liftFinal_eq] at lifted
  exact ⟨Routine.followedByInTime _ _ lifted (frameInTime solver I run.2.down.1), run.2⟩

private theorem metadataWidth_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ReducerSourceMetadata.finalWidth solver I (seedHeight I) ≤ time solver I := by
  unfold time ReducerSourceMetadata.finalWidth ReducerSourceMetadata.time ReducerThresholdPreamble.completeTime
  dsimp only
  omega

noncomputable def framedClock (solver : KhachiyanBinarySolver) (k l : ℕ) : Poly (Fin 4) :=
  49 * fullClock solver k l + 101

/-- Framing adds a linear charge in the verified bank width. The total preamble
therefore has a polynomial deadline in the full encoded binary input length. -/
theorem framedMetadataTime_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance) (hD₁ : 0 ≤ I.D.1) (hD₂ : 0 ≤ I.D.2)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    framedMetadataTime solver I ≤
      MvPolynomial.eval (clockInput I.k I.l I.binaryEncoding.length) (framedClock solver I.k I.l) := by
  have fit := (inTime solver I hk hl hγ hD₁ hD₂ hP0 hP1).2.down.2
  have hFrame := frameTime_le I fit
  have hWidth := metadataWidth_le solver I
  have hTime := time_le solver I hγ
  simp only [framedClock, framedMetadataTime, map_add, map_mul, MvPolynomial.eval_ofNat]
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
