import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyOrder

/-! # Deliver both completed tagged streams in reducer order -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient

open StateTransition Turing TimedTransducer RationalRegisters RatePenaltyProducer RateReducerController

private abbrev Streams (_ : Bool) := Option Bool

private def reverseCode : TM2.Stmt Streams Unit (Option (Option Bool)) :=
  .pop false (fun _ symbol => symbol)
    (.branch Option.isNone (.load (fun _ => none) .halt)
      (.push true (fun s => s.getD none) (.load (fun _ => none) (.goto fun _ => ()))))

private def reverseRoutine : Routine Streams where
  Label := Unit
  State := Option (Option Bool)
  entry := ()
  initialState := none
  finalState := none
  code _ := reverseCode

private def twoTapes (src dest : List (Option Bool)) : ∀ b, List (Streams b)
  | false => src
  | true => dest

private def reverseConfig (phase : Option Unit) (src dest : List (Option Bool)) :
    TM2.Cfg Streams Unit (Option (Option Bool)) := ⟨phase, none, twoTapes src dest⟩

private theorem reverseStep (b : Option Bool) (src dest : List (Option Bool)) :
    TM2.step (fun _ => reverseCode) (reverseConfig (some ()) (b :: src) dest) =
      some (reverseConfig (some ()) src (b :: dest)) := by
  simp [reverseCode, reverseConfig, TM2.step, TM2.stepAux, twoTapes]
  funext b
  cases b <;> rfl

private theorem reverseEnd (dest : List (Option Bool)) :
    TM2.step (fun _ => reverseCode) (reverseConfig (some ()) [] dest) =
      some (reverseConfig none [] dest) := by
  simp [reverseCode, reverseConfig, TM2.step, TM2.stepAux, twoTapes]

private def reverseInTime (src dest : List (Option Bool)) :
    reverseRoutine.Runs (twoTapes src dest) (twoTapes [] (src.reverse ++ dest)) (src.length + 1) := by
  change EvalsToInTime (TM2.step (fun _ => reverseCode)) (reverseConfig (some ()) src dest)
    (some (reverseConfig none [] (src.reverse ++ dest))) (src.length + 1)
  induction src generalizing dest with
  | nil => exact oneStep (reverseEnd dest)
  | cons b tail ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (tail.length + 1)] using
      thenRun (oneStep (reverseStep b tail dest)) (ih (b :: dest))

abbrev DeliveryExtra {E : Type} (Δ : E → Type) := LPCallMachine.Alphabet Streams Δ

variable {R E : Type} [DecidableEq R] [Fintype R] [DecidableEq E] {Δ : E → Type}

abbrev deliveredTape {solver : KhachiyanBinarySolver} (stream : Bool) :
    Stack solver R ⊕ (Tape ⊕ (Bool ⊕ E)) := .inr (.inr (.inl stream))

def outputTapes (extra : ∀ e, List (Δ e)) (b : Buffers) : ∀ t, List (DeliveryExtra Δ t) :=
  LPCallMachine.joinTapes (twoTapes b.metadata b.replies) extra

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
@[simp] theorem store_delivered (solver : KhachiyanBinarySolver) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (word : List Bool) (src dest : Buffers) (which : Bool) :
    store solver (outputTapes extra dest) s word src (deliveredTape which) =
      if which then dest.replies else dest.metadata := by
  cases which <;> rfl

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
@[simp] theorem store_retained (solver : KhachiyanBinarySolver) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (word : List Bool) (src dest : Buffers) (e : E) :
    store solver (outputTapes extra dest) s word src (.inr (.inr (.inr e))) = extra e := rfl

private def reversalWire (solver : KhachiyanBinarySolver) (which : Bool) :
    RoutineTapeEmbedding.Layout Streams (Ambient solver R (DeliveryExtra Δ)) where
  tape := ⟨fun b => if b then deliveredTape which
    else if which then repliesTape else metadataTape, by
      intro a b h
      cases a <;> cases b <;> cases which <;> first | rfl | cases h⟩
  alphabet b := by cases b <;> cases which <;> exact Equiv.refl _

private def takeStream (b : Buffers) (which : Bool) : List (Option Bool) :=
  if which then b.replies else b.metadata

private def clearStream (b : Buffers) (which : Bool) : Buffers :=
  if which then { b with replies := [] } else { b with metadata := [] }

private def replaceStream (b : Buffers) (which : Bool) (word : List (Option Bool)) : Buffers :=
  if which then { b with replies := word } else { b with metadata := word }

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
private theorem reversalStart (solver : KhachiyanBinarySolver) (which : Bool) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (src dest : Buffers) :
    RoutineTapeEmbedding.tapes (reversalWire solver which)
      (store solver (outputTapes extra dest) s [] src)
      (twoTapes (takeStream src which) (takeStream dest which)) =
      store solver (outputTapes extra dest) s [] src := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  cases which <;> cases t <;> exact (List.map_id _).symm

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
private theorem reversalFinish (solver : KhachiyanBinarySolver) (which : Bool) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (src dest : Buffers) :
    RoutineTapeEmbedding.tapes (reversalWire solver which)
      (store solver (outputTapes extra dest) s [] src)
      (twoTapes [] ((takeStream src which).reverse ++ takeStream dest which)) =
      store solver (outputTapes extra (replaceStream dest which
        ((takeStream src which).reverse ++ takeStream dest which))) s [] (clearStream src which) := by
  funext j
  by_cases h : ∃ t, (reversalWire (Δ := Δ) solver which).tape t = j
  · obtain ⟨t, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    cases which <;> cases t <;> exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ h]
    rcases j with t | (t | (b | e))
    · rfl
    · cases t <;> cases which <;> first | rfl | exact (h ⟨false, rfl⟩).elim
    · cases b <;> cases which <;> first | rfl | exact (h ⟨true, rfl⟩).elim
    · rfl

private def deliveryStage (solver : KhachiyanBinarySolver) (which : Bool) :
    Routine (Ambient solver R (DeliveryExtra Δ)) :=
  RoutineTapeEmbedding.routine (reversalWire solver which) reverseRoutine

private noncomputable def deliveryStageInTime (solver : KhachiyanBinarySolver) (which : Bool)
    (extra : ∀ e, List (Δ e)) (s : RegisterState R) (src dest : Buffers) :
    (deliveryStage solver which).Runs (store solver (outputTapes extra dest) s [] src)
      (store solver (outputTapes extra (replaceStream dest which
        ((takeStream src which).reverse ++ takeStream dest which))) s [] (clearStream src which))
      ((takeStream src which).length + 1) := by
  have h := RoutineTapeEmbedding.inTime (reversalWire solver which) reverseRoutine
    (store solver (outputTapes extra dest) s [] src)
    (reverseInTime (takeStream src which) (takeStream dest which))
  rw [reversalStart, reversalFinish] at h
  exact h

def deliveryRoutine (solver : KhachiyanBinarySolver) : Routine (Ambient solver R (DeliveryExtra Δ)) :=
  (deliveryStage solver false).followedBy (deliveryStage solver true)

def deliveryTime (b : Buffers) : ℕ := (b.metadata.length + 1) + (b.replies.length + 1)

noncomputable def deliveryInTime (solver : KhachiyanBinarySolver) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (b : Buffers) :
    (deliveryRoutine solver).Runs (store solver (outputTapes extra Buffers.empty) s [] b)
      (store solver (outputTapes extra ⟨b.metadata.reverse, b.replies.reverse⟩) s [] Buffers.empty)
      (deliveryTime b) := by
  have first := deliveryStageInTime solver false extra s b Buffers.empty
  have second := deliveryStageInTime solver true extra s ⟨[], b.replies⟩ ⟨b.metadata.reverse, []⟩
  simp only [takeStream, clearStream, replaceStream, Buffers.empty, Bool.false_eq_true, ite_false, ite_true,
    List.append_nil] at first second
  exact Routine.followedByInTime _ _ first second

def reducerBuffers (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] : Buffers :=
  ⟨metadataFrames (visits solver I), replyFrames (visits solver I)⟩

theorem deliveryTime_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (H : ℕ)
    (bounds : ∀ p ∈ (Grid.forInput I).points, (encodeRational p.1).length ≤ H ∧
      (encodeRational p.2).length ≤ H ∧ (encodeRational (solver.solve (I.programAt p))).length ≤ H) :
    deliveryTime (reducerBuffers solver I) ≤ 3 * I.solverRequestPoints.length * (H + 1) + 2 := by
  rw [Grid.forInput_points] at bounds
  have h := frames_height (fun p => solver.solve (I.programAt p)) I.solverRequestPoints H bounds
  dsimp only [deliveryTime, reducerBuffers, visits]
  dsimp only at h
  omega

def finalRegisters (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  (RatePenaltyProducer.result a (fun p b => append (solver.solve (I.programAt p)) p b)
    (Grid.forInput I) ⟨s, Buffers.empty⟩).registers

def gridDeliveryRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R)
    (solve : Routine (Ambient solver R (DeliveryExtra Δ))) : Routine (Ambient solver R (DeliveryExtra Δ)) :=
  (RatePenaltyProducer.routine solver (gridWire solver) a (solve.followedBy (emitRoutine solver a))).followedBy
    (deliveryRoutine solver)

def gridDeliveryTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (B H solveTime : ℕ) : ℕ :=
  RatePenaltyProducer.budget solver (Grid.forInput I) B (solveTime + emitTime H) +
    deliveryTime (reducerBuffers solver I)

/-- Starting from the prepared grid and empty streams, run one solved visit at
each solver request point and deliver both exact reducer tapes. -/
noncomputable def gridAndDeliverInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (a : Field ↪ R) (extra : ∀ e, List (Δ e)) {B H : ℕ}
    (solve : Visit solver I a (outputTapes extra Buffers.empty) B)
    (bounds : ∀ p ∈ (Grid.forInput I).points, (encodeRational p.1).length ≤ H ∧
      (encodeRational p.2).length ≤ H ∧ (encodeRational (solver.solve (I.programAt p))).length ≤ H)
    {s : RegisterState R} (fits : GridFits (Grid.forInput I) B) (ready : Outer a s (Grid.forInput I) B 0) :
    (gridDeliveryRoutine solver a solve.routine).Runs
      (store solver (outputTapes extra Buffers.empty) s [] Buffers.empty)
      (store solver (outputTapes extra (reducerBuffers solver I)) (finalRegisters solver I a s)
        [] Buffers.empty) (gridDeliveryTime solver I B H solve.time) := by
  let perform := fun p b => append (solver.solve (I.programAt p)) p b
  let start : Cursor R Buffers := ⟨s, Buffers.empty⟩
  let finish := RatePenaltyProducer.result a perform (Grid.forInput I) start
  have gridRun := RatePenaltyProducer.inTime (client solver I a
    (outputTapes extra Buffers.empty) solve bounds) fits (v := start) ready
  rw [grid_store, grid_store] at gridRun
  have delivery := deliveryInTime solver extra finish.registers finish.payload
  have h := result_buffers solver I a start
  have hMeta : finish.payload.metadata = (reducerBuffers solver I).metadata.reverse := by
    simpa [finish, start, reducerBuffers, Buffers.empty] using h.1
  have hReply : finish.payload.replies = (reducerBuffers solver I).replies.reverse := by
    simpa [finish, start, reducerBuffers, Buffers.empty] using h.2
  have hBuffers : finish.payload = ⟨(reducerBuffers solver I).metadata.reverse,
      (reducerBuffers solver I).replies.reverse⟩ := congrArg₂ Buffers.mk hMeta hReply
  have run := Routine.followedByInTime _ _ gridRun delivery
  have hEnd : (RatePenaltyProducer.result a perform (Grid.forInput I) start).payload =
      ⟨(reducerBuffers solver I).metadata.reverse, (reducerBuffers solver I).replies.reverse⟩ := hBuffers
  simpa only [gridDeliveryRoutine, gridDeliveryTime, client, finalRegisters, start, finish, perform,
    deliveryTime, hEnd, List.reverse_reverse, List.length_reverse] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient
