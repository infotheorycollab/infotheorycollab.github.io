import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyScalarLoad

/-! # Compose scalar preparation, ordered grid delivery, and the exact final fold -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFold

open StateTransition Turing TimedTransducer RationalRegisters
open RateReplyReduce

abbrev Track := RateReplyScalarLoad.Track
abbrev Alphabet := RateReplyScalarLoad.Alphabet

def reducerWire (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (RateReducerController.Alphabet solver) (Alphabet solver) where
  tape := ⟨Sum.inl, Sum.inl_injective⟩
  alphabet _ := Equiv.refl _

variable (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
variable [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]

def streams : Bool → List (Option Bool) :=
  let out := RateReplyClient.reducerBuffers solver I
  RateReducerFieldLoader.inputStreams out.metadata out.replies

def start : ∀ t, List (Alphabet solver t) :=
  RateReplyScalarLoad.memory solver (fun _ => []) (streams solver I) I.reducerScalarFrame

def finish : ∀ t, List (Alphabet solver t) :=
  LPCallMachine.joinTapes (RateReplyReduce.finish solver I) (fun _ => [])

def routine : Routine (Alphabet solver) :=
  (RateReplyScalarLoad.scalarLoadRoutine solver).followedBy
    (RoutineTapeEmbedding.routine (reducerWire solver) (RateReplyReduce.routine solver))

def time (H : ℕ) : ℕ :=
  RateReplyScalarLoad.time I + RateReplyReduce.time solver I.solverRequestPoints.tail.length H

private theorem reducerStart :
    RoutineTapeEmbedding.tapes (reducerWire solver)
      (RateReplyScalarLoad.memory solver (RateReplyScalarLoad.words I) (streams solver I) [])
      (RateReplyReduce.start solver I) =
    RateReplyScalarLoad.memory solver (RateReplyScalarLoad.words I) (streams solver I) [] := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  change RateReplyScalarLoad.localMemory solver (RateReplyScalarLoad.words I) (streams solver I) t =
    (RateReplyReduce.start solver I t).map id
  rw [List.map_id]
  exact congrFun (RateReplyScalarLoad.localMemory_eq solver _ _) t

private theorem reducerFinish :
    RoutineTapeEmbedding.tapes (reducerWire solver)
      (RateReplyScalarLoad.memory solver (RateReplyScalarLoad.words I) (streams solver I) [])
      (RateReplyReduce.finish solver I) = finish solver I := by
  funext j
  rcases j with t | t
  · change RoutineTapeEmbedding.tapes (reducerWire solver) _ _ ((reducerWire solver).tape t) = _
    rw [RoutineTapeEmbedding.tapes_at]
    exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ (by
      rintro ⟨t', ht'⟩
      exact Sum.inl_ne_inr ht')]
    cases t <;> rfl

noncomputable def inTime (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1))
    {H : ℕ} (h : Height solver I H) :
    (routine solver).Runs (start solver I) (finish solver I) (time solver I H) := by
  letI := (RateReducerController.seededMachine solver).kDecidableEq
  have loaded := RateReplyScalarLoad.loadInTime solver I (streams solver I)
  have reduced := RoutineTapeEmbedding.inTime (reducerWire solver) (RateReplyReduce.routine solver)
    (RateReplyScalarLoad.memory solver (RateReplyScalarLoad.words I) (streams solver I) [])
    (RateReplyReduce.run solver I hk hl hd h)
  rw [reducerStart, reducerFinish] at reduced
  exact Routine.followedByInTime _ _ loaded reduced

omit [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] in
@[simp] theorem finish_output :
    finish solver I (RateReplyScalarLoad.outputTape solver) = encodeRational (I.solve solver) := by
  change (haltList (RateReducerController.seededMachine solver) (encodeRational (I.solve solver))).stk
    (RateReducerController.seededMachine solver).k₁ = _
  erw [TimedTransducer.halt_stacks]
  exact TimedTransducer.isolatedStack_at _ _ _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyFold
