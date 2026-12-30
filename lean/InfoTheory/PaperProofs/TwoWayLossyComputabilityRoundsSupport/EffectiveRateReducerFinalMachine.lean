import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerRepetition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCleanup

/-! # The reducer's guard and final canonical output tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController

open StateTransition Turing RateReducerVisit

private abbrev outputTrack (solver : KhachiyanBinarySolver) : Track solver :=
  .inl (.inl (.inl .previous))

private abbrev replyTrack (solver : KhachiyanBinarySolver) : Track solver := .inl (.inr true)

private def cleanupFields : List RateVisitField :=
  [.multiplier, .cutSet, .targetOne, .targetTwo, .penaltyOne, .penaltyTwo, .reply]

private def cleanupTapes (solver : KhachiyanBinarySolver) : List (Track solver) :=
  cleanupFields.map (fun f => .inl (.inl (.inl f)))

abbrev TailLabel (solver : KhachiyanBinarySolver) :=
  Unit ⊕ ReducerCleanup.Label (cleanupTapes solver).length

abbrev LoopLabel (solver : KhachiyanBinarySolver) := Label true solver ⊕ TailLabel solver
abbrev LoopLocal (solver : KhachiyanBinarySolver) := Local true solver × Bool
abbrev LoopCommand (solver : KhachiyanBinarySolver) :=
  TM2.Stmt (Alphabet solver) (LoopLabel solver) (LoopLocal solver)

private abbrev guard (solver : KhachiyanBinarySolver) : TailLabel solver := .inl ()

private abbrev firstCleanup (solver : KhachiyanBinarySolver) : TailLabel solver :=
  .inr ⟨0, Nat.zero_lt_succ _⟩

private def goto (solver : KhachiyanBinarySolver) (label : LoopLabel solver) : LoopCommand solver :=
  .load (fun s => (s.1, false)) (.goto (fun _ => label))

/-- An empty reply stream selects cleanup. Otherwise the guard enters the
next visit without consuming a frame symbol. -/
def guardCommand (solver : KhachiyanBinarySolver) : LoopCommand solver :=
  .peek (replyTrack solver) (fun s tok => (s.1, tok.isNone))
    (.branch Prod.snd (goto solver (.inr (firstCleanup solver)))
      (goto solver (.inl (.inl (.penaltyOne, .clear)))))

def guardConfiguration (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) : TM2.Cfg (Alphabet solver) (LoopLabel solver) (LoopLocal solver) :=
  let ready := initial true solver words streams
  ⟨some (.inr (guard solver)), (ready.var, false), ready.stk⟩

private theorem cleanupFields_length : cleanupFields.length = 7 := rfl

private theorem output_not_erased (solver : KhachiyanBinarySolver) :
    outputTrack solver ∉ cleanupTapes solver := by
  simp [cleanupTapes, cleanupFields, outputTrack]

private theorem cleanupTapes_bound (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (B : ℕ) (h : ∀ f, (words f).length ≤ B) :
    ∀ k ∈ cleanupTapes solver, ((guardConfiguration solver words streams).stk k).length ≤ B := by
  intro k hk
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hk
  exact h f

private def dummyTail (solver : KhachiyanBinarySolver) :
    TailLabel solver → TM2.Stmt (Alphabet solver) (TailLabel solver) Bool :=
  fun _ => .halt

/-- The same visit runs on every reply, preceded by a guard and followed by
terminal cleanup when the framed reply stream is exhausted. -/
def guardedProgram (solver : KhachiyanBinarySolver) : LoopLabel solver → LoopCommand solver
  | .inl label => SharedTapeCall.program (program true solver false) (dummyTail solver)
      (some (guard solver)) none (.inl label)
  | .inr (.inl ()) => guardCommand solver
  | .inr (.inr i) =>
      SharedTapeCall.liftStatement Prod.snd (fun p s => (p.1, s))
        (fun l => .inr (.inr l)) none (ReducerCleanup.program (cleanupTapes solver) i)

private theorem guard_has_frame (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (h : streams true ≠ []) :
    letI := solver.machine.tm.kDecidableEq
    TM2.step (guardedProgram solver) (guardConfiguration solver words streams) =
      some (SharedTapeCall.firstConfig (some (guard solver)) false (initial true solver words streams)) := by
  have hstream : ((initial true solver words streams).stk (replyTrack solver)) = streams true := rfl
  simp [TM2.step, TM2.stepAux, guardedProgram, guardCommand, goto, guardConfiguration,
    SharedTapeCall.firstConfig, SharedTapeCall.embedConfig, hstream, h]
  rfl

private theorem guard_has_no_frame (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (h : streams true = []) :
    letI := solver.machine.tm.kDecidableEq
    TM2.step (guardedProgram solver) (guardConfiguration solver words streams) =
      some (SharedTapeCall.embedConfig (fun i => .inr (.inr i)) none
        (fun b => ((initial true solver words streams).var, b))
        (ReducerCleanup.configuration (some ⟨0, Nat.zero_lt_succ _⟩)
          (initial true solver words streams).stk)) := by
  have hstream : ((initial true solver words streams).stk (replyTrack solver)) = streams true := rfl
  simp [TM2.step, TM2.stepAux, guardedProgram, guardCommand, goto, guardConfiguration,
    SharedTapeCall.embedConfig, ReducerCleanup.configuration, hstream, h]

/-- On exhaustion, clear the seven working data tapes and preserve the
canonical maximum in the designated output field. -/
def finishGuardInTime (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (hEmpty : streams true = []) (B : ℕ)
    (h : ∀ f, (words f).length ≤ B) :
    letI := solver.machine.tm.kDecidableEq
    EvalsToInTime (TM2.step (guardedProgram solver)) (guardConfiguration solver words streams)
      (some (SharedTapeCall.embedConfig (fun i => .inr (.inr i)) none
        (fun b => ((initial true solver words streams).var, b))
        (ReducerCleanup.configuration (none : Option (ReducerCleanup.Label (cleanupTapes solver).length))
          (ReducerCleanup.clearTapes (cleanupTapes solver) (initial true solver words streams).stk))))
      (7 * (B + 1) + 2) := by
  letI := solver.machine.tm.kDecidableEq
  have start := TimedTransducer.oneStep (guard_has_no_frame solver words streams hEmpty)
  have clean := ReducerCleanup.clearInTime (cleanupTapes solver) (initial true solver words streams).stk
    B (cleanupTapes_bound solver words streams B h)
  have cleanRun := SharedTapeCall.liftInTime Prod.snd (fun p b => (p.1, b)) (fun i => .inr (.inr i)) none
    (fun b => ((initial true solver words streams).var, b)) (fun _ => rfl) (fun _ _ => rfl)
    (ReducerCleanup.program (cleanupTapes solver)) (guardedProgram solver) (fun _ => rfl) clean
  have run := TimedTransducer.thenRun start cleanRun
  have hlen : (cleanupTapes solver).length = 7 := by
    simp only [cleanupTapes, List.length_map, cleanupFields_length]
  exact TimedTransducer.enlargeTime run (by
    rw [hlen]
    omega)

/-- Read the next three framed words, update the running maximum, and return to
the end-of-stream guard. Only visits following the zero seed use this loop. -/
def guardedVisitInTime (solver : KhachiyanBinarySolver) (v : RateReducerVisit)
    (present : v.previous.isSome = true) (words : RateVisitField → List Bool)
    (metadataTail replyTail : List (Option Bool)) (B : ℕ)
    (hB : 7 ≤ B) (hOld : ∀ f, (words f).length ≤ B) (h : ∀ f, (v.encodedFields f).length ≤ B)
    (hResult : (encodeRational v.update).length ≤ B)
    (hFields : RateReducerFieldLoader.loadVisitWords words (v.encodedFields .penaltyOne)
      (v.encodedFields .penaltyTwo) (v.encodedFields .reply) = v.encodedFields) :
    letI := solver.machine.tm.kDecidableEq
    let streams := RateReducerFieldLoader.inputStreams
      ((v.encodedFields .penaltyOne).map some ++ none ::
        ((v.encodedFields .penaltyTwo).map some ++ none :: metadataTail))
      ((v.encodedFields .reply).map some ++ none :: replyTail)
    EvalsToInTime (TM2.step (guardedProgram solver)) (guardConfiguration solver words streams)
      (some (guardConfiguration solver (nextWords v)
        (RateReducerFieldLoader.inputStreams metadataTail replyTail)))
      (232 * B + 285 + solver.prefactor * (B + 13) ^ solver.degree) := by
  letI := solver.machine.tm.kDecidableEq
  rcases v with ⟨K, CP, D, lam, q, previous⟩
  cases previous with
  | none => cases present
  | some prev =>
    let v : RateReducerVisit := ⟨K, CP, D, lam, q, some prev⟩
    let streams := RateReducerFieldLoader.inputStreams
      ((v.encodedFields .penaltyOne).map some ++ none ::
        ((v.encodedFields .penaltyTwo).map some ++ none :: metadataTail))
      ((v.encodedFields .reply).map some ++ none :: replyTail)
    let rest := RateReducerFieldLoader.inputStreams metadataTail replyTail
    have start := TimedTransducer.oneStep (guard_has_frame solver words streams
      (by simp [streams, RateReducerFieldLoader.inputStreams]))
    have visit := loadAndVisitInTime v solver false words metadataTail replyTail B hB hOld h hResult hFields
    have moved := SharedTapeCall.firstInTimeOn (program true solver false) (dummyTail solver)
      (some (guard solver)) none false (guardedProgram solver) (fun _ => rfl) visit
    have e : SharedTapeCall.firstConfig (some (guard solver)) false (finished v solver rest false) =
        guardConfiguration solver (nextWords v) rest := by
      have hNext := nextInitial v solver rest
      have hVar := congrArg TM2.Cfg.var hNext
      have hTapes := congrArg TM2.Cfg.stk hNext
      change (finished v solver rest false).var = (initial true solver (nextWords v) rest).var at hVar
      change (finished v solver rest false).stk = (initial true solver (nextWords v) rest).stk at hTapes
      change (⟨some (.inr (guard solver)), ((finished v solver rest false).var, false),
        (finished v solver rest false).stk⟩ : TM2.Cfg (Alphabet solver) (LoopLabel solver) (LoopLocal solver)) = _
      rw [hVar, hTapes]
      rfl
    erw [e] at moved
    have run := TimedTransducer.thenRun start moved
    exact TimedTransducer.enlargeTime run (by omega)


def guardedVisitsInTime (solver : KhachiyanBinarySolver) (v : RateReducerVisit)
    (replies : List RationalDualReply) (H : ℕ)
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hReplies : ∀ r ∈ replies, BernsteinRatHeight r.1.1 H ∧ BernsteinRatHeight r.1.2 H ∧
      BernsteinRatHeight r.2 H) (hMaximum : BernsteinRatHeight v.update (7 * H + 3))
    (hWords : ∀ f, (nextWords v f).length ≤ 4 * (7 * H + 3) + 7) :
    letI := solver.machine.tm.kDecidableEq
    let B := 4 * (7 * H + 3) + 7
    EvalsToInTime (TM2.step (guardedProgram solver))
      (guardConfiguration solver (nextWords v) (RateReducerFieldLoader.inputStreams
        (metadataFrames replies) (replyFrames replies)))
      (some (guardConfiguration solver (nextWords (replies.foldl nextVisit v))
        (RateReducerFieldLoader.inputStreams [] [])))
      (replies.length * (232 * B + 285 + solver.prefactor * (B + 13) ^ solver.degree)) ×
        PLift (∀ f, (nextWords (replies.foldl nextVisit v) f).length ≤ B) := by
  letI := solver.machine.tm.kDecidableEq
  let B := 4 * (7 * H + 3) + 7
  induction replies generalizing v with
  | nil =>
    refine ⟨?_, ⟨hWords⟩⟩
    simpa [metadataFrames, replyFrames] using
      EvalsToInTime.refl (TM2.step (guardedProgram solver))
        (guardConfiguration solver (nextWords v) (RateReducerFieldLoader.inputStreams [] []))
  | cons reply more ih =>
    let new := nextVisit v reply
    obtain ⟨hPenalty₁, hPenalty₂, hReply⟩ := hReplies reply List.mem_cons_self
    have hPrevious : ∀ q ∈ new.previous, BernsteinRatHeight q (7 * H + 3) := by
      simpa [new, nextVisit] using hMaximum
    have hNew := update_height (score_height (v := new) hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hReply) hPrevious
    have hFields := fold_field_width (v := new) hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hReply hPrevious
    have hOutput : (encodeRational new.update).length ≤ B := by
      rw [encodeRational_length]
      exact hNew.bitLength_le
    have first := guardedVisitInTime solver new rfl (nextWords v) (metadataFrames more) (replyFrames more)
      B (by omega) hWords hFields hOutput (nextVisit_fields v reply)
    obtain ⟨rest, ⟨finalWidth⟩⟩ := ih new hK hCP hD₁ hD₂ (fun r hr => hReplies r (List.mem_cons_of_mem _ hr))
      hNew (nextWords_width new B hFields hOutput)
    refine ⟨?_, ⟨finalWidth⟩⟩
    let cost := 232 * B + 285 + solver.prefactor * (B + 13) ^ solver.degree
    have hMetadata : metadataFrames (reply :: more) =
        (new.encodedFields .penaltyOne).map some ++
          none :: ((new.encodedFields .penaltyTwo).map some ++ none :: metadataFrames more) := by
      simp [metadataFrames, new, nextVisit, RateReducerVisit.encodedFields, RateReducerVisit.field, List.append_assoc]
    have hReplyStream : replyFrames (reply :: more) =
        (new.encodedFields .reply).map some ++ none :: replyFrames more := by
      simp [replyFrames, new, nextVisit, RateReducerVisit.encodedFields, RateReducerVisit.field, List.append_assoc]
    change EvalsToInTime (TM2.step (guardedProgram solver))
      (guardConfiguration solver (nextWords v)
        (RateReducerFieldLoader.inputStreams (metadataFrames (reply :: more)) (replyFrames (reply :: more))))
      (some (guardConfiguration solver (nextWords (more.foldl nextVisit new))
        (RateReducerFieldLoader.inputStreams [] []))) ((more.length + 1) * cost)
    rw [hMetadata, hReplyStream]
    exact TimedTransducer.enlargeTime (TimedTransducer.thenRun first rest) (by
      change cost + more.length * cost ≤ (more.length + 1) * cost
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])

private theorem finalTapes (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool) :
    letI := solver.machine.tm.kDecidableEq
    ReducerCleanup.clearTapes (cleanupTapes solver)
      (initial true solver words (RateReducerFieldLoader.inputStreams [] [])).stk =
      Function.update (fun k => ([] : List (Alphabet solver k))) (outputTrack solver) (words .previous) := by
  funext k
  rw [ReducerCleanup.clearTapes_apply]
  rcases k with (((f | (b | ⟨⟩)) | s) | (solverTrack | ⟨⟩))
  · cases f <;> simp [cleanupTapes, cleanupFields, outputTrack, Function.update]
    rfl
  · cases b <;> simp [cleanupTapes, outputTrack, Function.update] <;> rfl
  · simp [cleanupTapes, outputTrack, Function.update]
    rfl
  · cases s <;> simp [cleanupTapes, outputTrack, Function.update] <;> rfl
  · simp [cleanupTapes, outputTrack, Function.update]
    rfl
  · simp [cleanupTapes, outputTrack, Function.update]
    rfl

/-- A finite guarded reducer for runs starting from loaded fields and framed
penalties and solver replies. Its output tape is the canonical maximum field. -/
def suffixMachine (solver : KhachiyanBinarySolver) : FinTM2 :=
  letI := solver.machine.tm.kFin
  letI := solver.machine.tm.kDecidableEq
  letI := (visitMachine true solver).ΛFin
  letI := (visitMachine true solver).σFin
  letI := (accumulatorMove true solver).ΛFin
  letI := (accumulatorMove true solver).σFin
  { K := Track solver
    k₀ := replyTrack solver
    k₁ := outputTrack solver
    Γ := Alphabet solver
    Λ := LoopLabel solver
    main := .inr (guard solver)
    σ := LoopLocal solver
    initialState := ((none, ((visitMachine true solver).initialState, none)), false)
    m := guardedProgram solver }

theorem suffixMachine_finiteAlphabet (solver : KhachiyanBinarySolver)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (suffixMachine solver).K) :
    Finite ((suffixMachine solver).Γ k) := by
  change Track solver at k
  rcases k with (k | stream) | (solverTrack | ⟨⟩)
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite (Option Bool))
  · exact finite solverTrack
  · exact inferInstanceAs (Finite Bool)

/-- On canonical preloaded data, the suffix machine halts on the exact
postprocessed binary maximum. The last guard, all field clears, every visit,
and both copies of every visit LP request are included in the time bound. -/
def suffixMachineInTime (solver : KhachiyanBinarySolver) (v : RateReducerVisit)
    (replies : List RationalDualReply) (H : ℕ)
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hReplies : ∀ r ∈ replies, BernsteinRatHeight r.1.1 H ∧ BernsteinRatHeight r.1.2 H ∧
      BernsteinRatHeight r.2 H) (hMaximum : BernsteinRatHeight v.update (7 * H + 3))
    (hWords : ∀ f, (nextWords v f).length ≤ 4 * (7 * H + 3) + 7) :
    let B := 4 * (7 * H + 3) + 7
    EvalsToInTime (suffixMachine solver).step
      (guardConfiguration solver (nextWords v) (RateReducerFieldLoader.inputStreams
        (metadataFrames replies) (replyFrames replies)))
      (some (haltList (suffixMachine solver) (encodeRational (replies.foldl nextVisit v).update)))
      (replies.length * (232 * B + 285 + solver.prefactor * (B + 13) ^ solver.degree) + (7 * (B + 1) + 2)) := by
  letI := solver.machine.tm.kDecidableEq
  let B := 4 * (7 * H + 3) + 7
  obtain ⟨visits, ⟨width⟩⟩ := guardedVisitsInTime solver v replies H hK hCP hD₁ hD₂ hReplies hMaximum hWords
  let final := replies.foldl nextVisit v
  let words := nextWords final
  let streams := RateReducerFieldLoader.inputStreams [] []
  have finish := finishGuardInTime solver words streams rfl B width
  have run := TimedTransducer.thenRun visits finish
  have endConfig : SharedTapeCall.embedConfig (fun i => .inr (.inr i)) none
      (fun b => ((initial true solver words streams).var, b))
      (ReducerCleanup.configuration (none : Option (ReducerCleanup.Label (cleanupTapes solver).length))
        (ReducerCleanup.clearTapes (cleanupTapes solver) (initial true solver words streams).stk)) =
      haltList (suffixMachine solver) (encodeRational final.update) := by
    change (⟨none, (suffixMachine solver).initialState,
      ReducerCleanup.clearTapes (cleanupTapes solver) (initial true solver words streams).stk⟩ :
        (suffixMachine solver).Cfg) =
        ⟨none, (suffixMachine solver).initialState,
          (haltList (suffixMachine solver) (encodeRational final.update)).stk⟩
    congr 1
    erw [TimedTransducer.halt_stacks, finalTapes]
    change Function.update (fun k => ([] : List (Alphabet solver k))) (outputTrack solver)
      (nextWords final .previous) =
        Function.update (fun k => ([] : List (Alphabet solver k))) (outputTrack solver)
          (encodeRational final.update)
    rw [nextWords, Function.update_self]
  erw [endConfig] at run
  exact run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController
