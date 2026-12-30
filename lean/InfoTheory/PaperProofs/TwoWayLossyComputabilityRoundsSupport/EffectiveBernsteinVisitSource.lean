import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalSolver
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyFromSource

/-! # Prepare a visit's private working bank from the retained original input -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram RateReplyFromSource RateReplyPipeline
open RatePenaltyProducer (Cursor)
open ReducerCanonicalLayout (AxisBank)

abbrev VisitTrack (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  RateReplyFromSource.Track solver k l (SourceTrack solver k l)

abbrev VisitAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  RateReplyFromSource.Alphabet solver k l (SourceAlphabet solver k l)

abbrev visitTape {solver : KhachiyanBinarySolver} {k l : ℕ} (t : SourceTrack solver k l) :
    VisitTrack solver k l := extraTape (.inr t)

def visitWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (SourceAlphabet solver k l) (VisitAlphabet solver k l) where
  tape := ⟨visitTape, fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))⟩
  alphabet _ := Equiv.refl _

noncomputable def visitExtra (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :=
  RateReplyClient.outputTapes (gridExtra solver I (retained (Ω := SourceAlphabet solver I.k I.l) solver I))
    RateReplyClient.Buffers.empty

noncomputable def initialTapes (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) : ∀ t, List (VisitAlphabet solver I.k I.l t) :=
  RateReplyClient.store solver (visitExtra solver I) v.registers [] v.payload

@[simp] theorem initialTapes_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) :
    initialTapes solver I v inputTape = I.binaryEncoding :=
  ReducerCanonicalLayout.axesStore_input solver I
    (memory solver (ReducerCanonicalLayout.axesResult I))

@[simp] theorem initialTapes_visit (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (t : SourceTrack solver I.k I.l) :
    initialTapes solver I v (visitTape t) = [] := rfl

private def inputCopy (solver : KhachiyanBinarySolver) (k l : ℕ) :
    SolverResultTransfer.Layout (VisitAlphabet solver k l) where
  source := inputTape
  destination := visitTape (sourceInput solver k l)
  scratch := visitTape (.inr (.inr true))
  source_ne_destination := by rintro ⟨⟩
  source_ne_scratch := by rintro ⟨⟩
  destination_ne_scratch := by rintro ⟨⟩
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private theorem tape_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) :
    SolverResultTransfer.tapes (inputCopy solver I.k I.l) (initialTapes solver I v) I.binaryEncoding [] [] =
      initialTapes solver I v := by
  let a := inputCopy solver I.k I.l
  funext t
  by_cases src : t = a.source
  · subst t
    rw [SolverResultTransfer.tapes_source]
    exact (List.map_id _).trans (initialTapes_input solver I v).symm
  by_cases dest : t = a.destination
  · subst t
    rw [SolverResultTransfer.tapes_destination]
    rfl
  by_cases tmp : t = a.scratch
  · subst t
    rw [SolverResultTransfer.tapes_scratch]
    rfl
  exact SolverResultTransfer.tapes_other a _ _ _ _ src dest tmp

private theorem copy_finish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) :
    SolverResultTransfer.tapes (inputCopy solver I.k I.l) (initialTapes solver I v) I.binaryEncoding I.binaryEncoding [] =
      RoutineTapeEmbedding.tapes (visitWiring solver I.k I.l) (initialTapes solver I v) (sourceLoadStart solver I) := by
  let a := inputCopy solver I.k I.l
  let w := visitWiring solver I.k I.l
  let base := initialTapes solver I v
  funext t
  by_cases h : ∃ j, w.tape j = t
  · obtain ⟨j, rfl⟩ := h
    refine Eq.trans ?_ (RoutineTapeEmbedding.tapes_at w base (sourceLoadStart solver I) j).symm
    change SolverResultTransfer.tapes a base I.binaryEncoding I.binaryEncoding [] (w.tape j) =
      (sourceLoadStart solver I j).map id
    by_cases jh : j = sourceInput solver I.k I.l
    · subst j
      change SolverResultTransfer.tapes a base I.binaryEncoding I.binaryEncoding [] a.destination =
        (sourceLoadStart solver I (sourceInput solver I.k I.l)).map id
      rw [sourceLoadStart_input]
      exact SolverResultTransfer.tapes_destination a base I.binaryEncoding I.binaryEncoding []
    · have src : w.tape j ≠ a.source := by rintro ⟨⟩
      have dest : w.tape j ≠ a.destination := fun eq => jh (w.tape.injective eq)
      rw [sourceLoadStart_other solver I jh, List.map_nil]
      by_cases tmp : w.tape j = a.scratch
      · have scratchTrack : j = .inr (.inr true) := w.tape.injective tmp
        subst j
        exact SolverResultTransfer.tapes_scratch a base I.binaryEncoding I.binaryEncoding []
      · exact (SolverResultTransfer.tapes_other a _ _ _ _ src dest tmp).trans (initialTapes_visit solver I v j)
  · change _ = RoutineTapeEmbedding.tapes w base (sourceLoadStart solver I) t
    rw [RoutineTapeEmbedding.tapes_other w _ _ h]
    by_cases src : t = a.source
    · subst t
      rw [SolverResultTransfer.tapes_source]
      exact (List.map_id _).trans (initialTapes_input solver I v).symm
    · have noDest : t ≠ a.destination := fun eq => h ⟨sourceInput solver I.k I.l, eq.symm⟩
      have noScratch : t ≠ a.scratch := fun eq => h ⟨.inr (.inr true), eq.symm⟩
      exact SolverResultTransfer.tapes_other a _ _ _ _ src noDest noScratch

noncomputable def visitSourceRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (VisitAlphabet solver k l) :=
  (copyRoutine (inputCopy solver k l)).followedBy
    (RoutineTapeEmbedding.routine (visitWiring solver k l) (originalSetupRoutine solver k l))

noncomputable def sourceFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l) :
    ∀ t, List (VisitAlphabet solver I.k I.l t) :=
  RoutineTapeEmbedding.tapes (visitWiring solver I.k I.l) (initialTapes solver I v) (initialBankFinish solver I hk hl)

/-- Each visit obtains its private canonical fields and the measured length
by reading the original input. The grid registers and the reply streams
are outside the private bank and remain available to the reducer. -/
noncomputable def visitSourceInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) :
    (visitSourceRoutine solver I.k I.l).Runs (initialTapes solver I v) (sourceFinish solver I v hk hl)
      (2 * I.binaryEncoding.length + 3 + originalSetupTime solver I hk hl) := by
  have first := copyInTime (inputCopy solver I.k I.l) (initialTapes solver I v) I.binaryEncoding []
  rw [tape_eq, copy_finish, List.length_nil, Nat.zero_add] at first
  have second := RoutineTapeEmbedding.inTime (visitWiring solver I.k I.l) _ (initialTapes solver I v)
    (originalSetupInTime solver I hk hl hD)
  exact Routine.followedByInTime _ _ first second

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
