import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution

/-! # Retain the original input beside a certified transducer's output -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedTransducer

open StateTransition Turing

namespace Retain

inductive Track where
  | source | prepare | saved | reply | output
  deriving DecidableEq

instance : Fintype Track :=
  ⟨{.source, .prepare, .saved, .reply, .output}, by intro k; cases k <;> simp⟩

inductive Phase where
  | readSource | enter | readReply | writeReply | writeSource
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.readSource, .enter, .readReply, .writeReply, .writeSource}, by intro p; cases p <;> simp⟩

abbrev Alphabet (α β : Type) (track : Track) : Type :=
  match track with
  | .source | .prepare | .saved => α
  | .reply => β
  | .output => α ⊕ β

abbrev Statement (tm : FinTM2) (α β : Type) :=
  LPCallMachine.Statement tm (Alphabet α β) Phase (Option (α ⊕ β))

private def go {tm : FinTM2} {α β : Type} (next : Phase) : Statement tm α β :=
  .load (fun state => (state.1, none)) (.goto (fun _ => .inr next))

private def asSource {α β : Type} [Inhabited α] (token : Option (α ⊕ β)) : α :=
  match token with
  | some (.inl value) => value
  | _ => default

private def asReply {α β : Type} [Inhabited β] (token : Option (α ⊕ β)) : β :=
  match token with
  | some (.inr value) => value
  | _ => default

private def commands {α β : Type} [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) : Phase → Statement m.tm α β
  | .readSource => .pop (.inr .source) (fun state x => (state.1, x.map Sum.inl))
      (.branch (fun state => state.2.isNone) (go .enter)
        (.push (.inr .prepare) (fun state => asSource state.2)
          (.push (.inr .saved) (fun state => asSource state.2) (go .readSource))))
  | .enter => .pop (.inr .prepare) (fun state x => (state.1, x.map Sum.inl))
      (.branch (fun state => state.2.isNone)
        (.load (fun _ => (m.tm.initialState, none)) (.goto (fun _ => .inl m.tm.main)))
        (.push (.inl m.tm.k₀) (fun state => m.inputAlphabet.symm (asSource state.2)) (go .enter)))
  | .readReply => .pop (.inl m.tm.k₁) (fun state x => (state.1, x.map (fun y => .inr (m.outputAlphabet y))))
      (.branch (fun state => state.2.isNone) (go .writeReply)
        (.push (.inr .reply) (fun state => asReply state.2) (go .readReply)))
  | .writeReply => .pop (.inr .reply) (fun state x => (state.1, x.map Sum.inr))
      (.branch (fun state => state.2.isNone) (go .writeSource)
        (.push (.inr .output) (fun state => .inr (asReply state.2)) (go .writeReply)))
  | .writeSource => .pop (.inr .saved) (fun state x => (state.1, x.map Sum.inl))
      (.branch (fun state => state.2.isNone) (.load (fun _ => (m.tm.initialState, none)) .halt)
        (.push (.inr .output) (fun state => .inl (asSource state.2)) (go .writeSource)))

/-- Run the given machine, returning the original input followed by the output, tagged by origin. -/
def machine {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) : FinTM2 :=
  letI := m.tm.kFin
  letI := m.tm.ΛFin
  letI := m.tm.σFin
  { K := m.tm.K ⊕ Track
    k₀ := .inr .source
    k₁ := .inr .output
    Γ := LPCallMachine.Alphabet m.tm.Γ (Alphabet α β)
    Λ := m.tm.Λ ⊕ Phase
    main := .inr .readSource
    σ := m.tm.σ × Option (α ⊕ β)
    initialState := (m.tm.initialState, none)
    m := LPCallMachine.program m.tm .readReply (commands m) }

private def tracks {α β : Type} (source prepare saved : List α) (reply : List β) (output : List (α ⊕ β)) :
    ∀ k, List (Alphabet α β k)
  | .source => source
  | .prepare => prepare
  | .saved => saved
  | .reply => reply
  | .output => output

private def config {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (phase : Option Phase) (inner : ∀ k, List (m.tm.Γ k))
    (outer : ∀ k, List (Alphabet α β k)) : (machine m).Cfg where
  l := phase.map Sum.inr
  var := (m.tm.initialState, none)
  stk := LPCallMachine.joinTapes inner outer

private def readSourceCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (source prepare saved : List α) : (machine m).Cfg :=
  config m (some .readSource) (fun _ => []) (tracks source prepare saved [] [])

private def enterCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (prepare saved input : List α) : (machine m).Cfg :=
  config m (some .enter) (isolatedStack m.tm m.tm.k₀ (input.map m.inputAlphabet.symm))
    (tracks [] prepare saved [] [])

private def callCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved input : List α) : (machine m).Cfg where
  l := some (.inl m.tm.main)
  var := (m.tm.initialState, none)
  stk := LPCallMachine.joinTapes (isolatedStack m.tm m.tm.k₀ (input.map m.inputAlphabet.symm))
    (tracks [] [] saved [] [])

private def readReplyCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (reply output : List β) : (machine m).Cfg :=
  config m (some .readReply) (isolatedStack m.tm m.tm.k₁ (output.map m.outputAlphabet.symm))
    (tracks [] [] saved reply [])

private def writeReplyCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (reply : List β) (out : List (α ⊕ β)) : (machine m).Cfg :=
  config m (some .writeReply) (fun _ => []) (tracks [] [] saved reply out)

private def writeSourceCfg {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (out : List (α ⊕ β)) : (machine m).Cfg :=
  config m (some .writeSource) (fun _ => []) (tracks [] [] saved [] out)

private theorem callCfg_eq {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved input : List α) :
    callCfg m saved input = LPCallMachine.configuration .readReply
      (initList m.tm (input.map m.inputAlphabet.symm)) none (tracks [] [] saved [] []) := by
  unfold callCfg LPCallMachine.configuration
  rw [init_stacks]
  rfl

private theorem readReplyCfg_eq {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (output : List β) :
    readReplyCfg m saved [] output = LPCallMachine.configuration .readReply
      (haltList m.tm (output.map m.outputAlphabet.symm)) none (tracks [] [] saved [] []) := by
  unfold readReplyCfg config LPCallMachine.configuration
  rw [halt_stacks]
  rfl

private theorem init_eq {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (input : List α) :
    initList (machine m) input = readSourceCfg m input [] [] := by
  simp only [initList, readSourceCfg, config, machine]
  congr 1
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [LPCallMachine.joinTapes, tracks]
  rfl

private theorem halt_eq {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (out : List (α ⊕ β)) :
    haltList (machine m) out = config m none (fun _ => []) (tracks [] [] [] [] out) := by
  simp only [haltList, config, machine]
  congr 1
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [LPCallMachine.joinTapes, tracks]
  rfl

@[simp] private theorem join_inl {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (k : K) :
    LPCallMachine.joinTapes inner outer (.inl k) = inner k := rfl

@[simp] private theorem join_inr {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (j : J) :
    LPCallMachine.joinTapes inner outer (.inr j) = outer j := rfl

attribute [local simp] machine config LPCallMachine.program commands go asSource asReply

private theorem step_source {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (x : α) (source prepare saved : List α) :
    (machine m).step (readSourceCfg m (x :: source) prepare saved) =
      some (readSourceCfg m source (x :: prepare) (x :: saved)) := by
  simp [readSourceCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_source_end {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (prepare saved : List α) :
    (machine m).step (readSourceCfg m [] prepare saved) = some (enterCfg m prepare saved []) := by
  simp [readSourceCfg, enterCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_enter {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (x : α) (prepare saved input : List α) :
    (machine m).step (enterCfg m (x :: prepare) saved input) = some (enterCfg m prepare saved (x :: input)) := by
  simp [enterCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _)
  · by_cases hk : k = m.tm.k₀
    · subst k
      simp [Function.update, LPCallMachine.joinTapes, isolatedStack]
    · simp [Function.update, LPCallMachine.joinTapes, isolatedStack, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_enter_end {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved input : List α) :
    (machine m).step (enterCfg m [] saved input) = some (callCfg m saved input) := by
  simp [enterCfg, callCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_read_reply {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (x : β) (saved : List α) (reply output : List β) :
    (machine m).step (readReplyCfg m saved reply (x :: output)) = some (readReplyCfg m saved (x :: reply) output) := by
  simp [readReplyCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _)
  · by_cases hk : k = m.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes, isolatedStack]
    · simp [Function.update, LPCallMachine.joinTapes, isolatedStack, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_read_reply_end {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (reply : List β) :
    (machine m).step (readReplyCfg m saved reply []) = some (writeReplyCfg m saved reply []) := by
  simp [readReplyCfg, writeReplyCfg, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _)
  · by_cases hk : k = m.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes]
    · simp [Function.update, LPCallMachine.joinTapes, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_write_reply {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (x : β) (saved : List α) (reply : List β) (out : List (α ⊕ β)) :
    (machine m).step (writeReplyCfg m saved (x :: reply) out) = some (writeReplyCfg m saved reply (.inr x :: out)) := by
  simp [writeReplyCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_write_reply_end {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (out : List (α ⊕ β)) :
    (machine m).step (writeReplyCfg m saved [] out) = some (writeSourceCfg m saved out) := by
  simp [writeReplyCfg, writeSourceCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_write_source {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (x : α) (saved : List α) (out : List (α ⊕ β)) :
    (machine m).step (writeSourceCfg m (x :: saved) out) = some (writeSourceCfg m saved (.inl x :: out)) := by
  simp [writeSourceCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private theorem step_write_source_end {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (out : List (α ⊕ β)) :
    (machine m).step (writeSourceCfg m [] out) = some (haltList (machine m) out) := by
  rw [halt_eq]
  simp [writeSourceCfg, tracks, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, tracks]

private def readSourceInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (source prepare saved : List α) :
    EvalsToInTime (machine m).step (readSourceCfg m source prepare saved)
      (some (enterCfg m (source.reverse ++ prepare) (source.reverse ++ saved) [])) (source.length + 1) := by
  induction source generalizing prepare saved with
  | nil => exact oneStep (step_source_end m prepare saved)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_source m x xs prepare saved)) (ih (x :: prepare) (x :: saved))

private def enterInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (prepare saved input : List α) :
    EvalsToInTime (machine m).step (enterCfg m prepare saved input)
      (some (callCfg m saved (prepare.reverse ++ input))) (prepare.length + 1) := by
  induction prepare generalizing input with
  | nil => exact oneStep (step_enter_end m saved input)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_enter m x xs saved input)) (ih (x :: input))

private def readReplyInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (reply output : List β) :
    EvalsToInTime (machine m).step (readReplyCfg m saved reply output)
      (some (writeReplyCfg m saved (output.reverse ++ reply) [])) (output.length + 1) := by
  induction output generalizing reply with
  | nil => exact oneStep (step_read_reply_end m saved reply)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_read_reply m x saved reply xs)) (ih (x :: reply))

private def writeReplyInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (reply : List β) (out : List (α ⊕ β)) :
    EvalsToInTime (machine m).step (writeReplyCfg m saved reply out)
      (some (writeSourceCfg m saved (reply.reverse.map Sum.inr ++ out))) (reply.length + 1) := by
  induction reply generalizing out with
  | nil => exact oneStep (step_write_reply_end m saved out)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_write_reply m x saved xs out)) (ih (.inr x :: out))

private def writeSourceInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (saved : List α) (out : List (α ⊕ β)) :
    EvalsToInTime (machine m).step (writeSourceCfg m saved out)
      (some (haltList (machine m) (saved.reverse.map Sum.inl ++ out))) (saved.length + 1) := by
  induction saved generalizing out with
  | nil => exact oneStep (step_write_source_end m out)
  | cons x xs ih =>
    have hOut : (x :: xs).reverse.map Sum.inl ++ out = xs.reverse.map Sum.inl ++ Sum.inl x :: out := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hTime : 1 + (xs.length + 1) ≤ (x :: xs).length + 1 := by
      simp only [List.length_cons]
      omega
    have h := enlargeTime (thenRun (oneStep (step_write_source m x xs out)) (ih (.inl x :: out))) hTime
    exact cast (congrArg (fun tape : List (α ⊕ β) =>
      EvalsToInTime (machine m).step (writeSourceCfg m (x :: xs) out)
        (some (haltList (machine m) tape)) ((x :: xs).length + 1)) hOut.symm) h

end Retain

/-- Run a transducer and prefix its result with the unchanged original input.
The two parts use the left and right tags of the finite output alphabet. -/
def retainInput {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) : TM2ComputableAux α (α ⊕ β) where
  tm := Retain.machine m
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

/-- The retained input and result are exact, with an explicit linear tape-transfer cost. -/
def retainInputInTime {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (input : List α) (output : List β) {t : ℕ}
    (run : RunsInTime m input output t) :
    RunsInTime (retainInput m) input (input.map Sum.inl ++ output.map Sum.inr)
      (t + 3 * input.length + 2 * output.length + 5) := by
  have hRead := Retain.readSourceInTime m input [] []
  have hEnter := Retain.enterInTime m input.reverse input.reverse []
  have hBegin : EvalsToInTime (Retain.machine m).step (initList (Retain.machine m) input)
      (some (Retain.callCfg m input.reverse input)) ((input.length + 1) + (input.length + 1)) := by
    rw [Retain.init_eq]
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hRead hEnter
    exact thenRun hRead hEnter
  have hCall := LPCallMachine.callInTime m.tm .readReply (Retain.commands m) none
    (Retain.tracks [] [] input.reverse [] []) _ _ run
  have hCore : EvalsToInTime (Retain.machine m).step (Retain.callCfg m input.reverse input)
      (some (Retain.readReplyCfg m input.reverse [] output)) t := by
    rwa [Retain.callCfg_eq, Retain.readReplyCfg_eq]
  have hReadReply := Retain.readReplyInTime m input.reverse [] output
  have hWriteReply := Retain.writeReplyInTime m input.reverse output.reverse []
  have hWriteSource := Retain.writeSourceInTime m input.reverse (output.map Sum.inr)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hReadReply hWriteReply hWriteSource
  have h := thenRun (thenRun (thenRun (thenRun hBegin hCore) hReadReply) hWriteReply) hWriteSource
  change TM2OutputsInTime (Retain.machine m) (input.map id)
    (some ((input.map Sum.inl ++ output.map Sum.inr).map id)) _
  erw [List.map_id, List.map_id]
  exact enlargeTime h (by omega)

/-- The context wrapper only adds finite tagged alphabets. -/
theorem retainInput_finiteAlphabet {α β : Type} [Fintype α] [Fintype β] [Inhabited α] [Inhabited β]
    (m : TM2ComputableAux α β) (finite : ∀ k, Finite (m.tm.Γ k)) (k : (retainInput m).tm.K) :
    Finite ((retainInput m).tm.Γ k) := by
  change m.tm.K ⊕ Retain.Track at k
  rcases k with k | (_ | _ | _ | _ | _)
  · exact finite k
  · exact inferInstanceAs (Finite α)
  · exact inferInstanceAs (Finite α)
  · exact inferInstanceAs (Finite α)
  · exact inferInstanceAs (Finite β)
  · exact inferInstanceAs (Finite (α ⊕ β))

/-- Pass original input through a producer and dispatcher before running a reducer that
receives the unchanged original input and the replies. -/
def composeWithContext {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Inhabited α] [Inhabited β] [Inhabited γ]
    (producer : TM2ComputableAux α β) (dispatcher : TM2ComputableAux β γ)
    (reducer : TM2ComputableAux (α ⊕ γ) δ) : TM2ComputableAux α δ :=
  compose (retainInput (compose producer dispatcher)) reducer

/-- Compose the three actual stage runs. All additional time is charged explicitly
as linear tape work on original input, requests, and replies. -/
def composeWithContextInTime {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Inhabited α] [Inhabited β] [Inhabited γ]
    (producer : TM2ComputableAux α β) (dispatcher : TM2ComputableAux β γ)
    (reducer : TM2ComputableAux (α ⊕ γ) δ)
    (input : List α) (requests : List β) (replies : List γ) (output : List δ) {t₁ t₂ t₃ : ℕ}
    (produces : RunsInTime producer input requests t₁) (dispatches : RunsInTime dispatcher requests replies t₂)
    (reduces : RunsInTime reducer (input.map Sum.inl ++ replies.map Sum.inr) output t₃) :
    RunsInTime (composeWithContext producer dispatcher reducer) input output
      (t₁ + t₂ + t₃ + 2 * requests.length + 5 * input.length + 4 * replies.length + 9) := by
  let combined := compose producer dispatcher
  let tagged := input.map Sum.inl ++ replies.map Sum.inr
  have h₁ := composeInTime producer dispatcher input requests replies produces dispatches
  have h₂ := retainInputInTime combined input replies h₁
  have h₃ := composeInTime (retainInput combined) reducer input tagged output h₂ reduces
  exact enlargeTime h₃ (by simp only [tagged, List.length_append, List.length_map]; omega)

/-- The verified batch machine itself, viewed as a transducer on framed binary messages. -/
def lpDispatcher (solver : TM2ComputableAux Bool Bool) :
    TM2ComputableAux (Option Bool) (Option Bool) where
  tm := LPBatchMachine.machine solver
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

/-- Timing of the actual solver dispatcher on the given ordered requests. -/
def lpDispatcherInTime (solver : TM2ComputableAux Bool Bool) (calls : List (LPBatchMachine.Call solver)) :
    RunsInTime (lpDispatcher solver) (frameLPBitLists (calls.map LPBatchMachine.Call.request))
      (frameLPBitLists (calls.map LPBatchMachine.Call.reply)) (LPBatchMachine.callListTime calls) := by
  change TM2OutputsInTime (LPBatchMachine.machine solver)
    ((frameLPBitLists (calls.map LPBatchMachine.Call.request)).map id)
    (some ((frameLPBitLists (calls.map LPBatchMachine.Call.reply)).map id)) _
  erw [List.map_id, List.map_id]
  exact LPBatchMachine.outputsInTime solver calls

/-- Insert the actual framed LP dispatcher between a certified source-to-requests machine
and a certified reducer that receives the original source and the ordered replies. -/
def composeLPDispatcherInTime (producer : TM2ComputableAux Bool (Option Bool))
    (solver : TM2ComputableAux Bool Bool) (reducer : TM2ComputableAux (Bool ⊕ Option Bool) Bool)
    (calls : List (LPBatchMachine.Call solver)) (input output : List Bool)
    {producerTime reducerTime : ℕ}
    (produces : RunsInTime producer input (frameLPBitLists (calls.map LPBatchMachine.Call.request)) producerTime)
    (reduces : RunsInTime reducer
      (input.map Sum.inl ++ (frameLPBitLists (calls.map LPBatchMachine.Call.reply)).map Sum.inr) output reducerTime) :
    RunsInTime (composeWithContext producer (lpDispatcher solver) reducer) input output
      (producerTime + LPBatchMachine.callListTime calls + reducerTime +
        2 * (frameLPBitLists (calls.map LPBatchMachine.Call.request)).length +
        5 * input.length + 4 * (frameLPBitLists (calls.map LPBatchMachine.Call.reply)).length + 9) :=
  composeWithContextInTime producer (lpDispatcher solver) reducer input _ _ output produces
    (lpDispatcherInTime solver calls) reduces

/-- The composed producer, LP dispatcher, and reducer retain finite tape alphabets. -/
theorem composeLPDispatcher_finiteAlphabet (producer : TM2ComputableAux Bool (Option Bool))
    (solver : TM2ComputableAux Bool Bool) (reducer : TM2ComputableAux (Bool ⊕ Option Bool) Bool)
    (finiteProducer : ∀ k, Finite (producer.tm.Γ k)) (finiteSolver : ∀ k, Finite (solver.tm.Γ k))
    (finiteReducer : ∀ k, Finite (reducer.tm.Γ k))
    (k : (composeWithContext producer (lpDispatcher solver) reducer).tm.K) :
    Finite ((composeWithContext producer (lpDispatcher solver) reducer).tm.Γ k) := by
  have finiteDispatch := LPBatchMachine.finiteAlphabet solver finiteSolver
  have finiteCombined := compose_finiteAlphabet producer (lpDispatcher solver) finiteProducer finiteDispatch
  have finiteContext := retainInput_finiteAlphabet (compose producer (lpDispatcher solver)) finiteCombined
  exact compose_finiteAlphabet _ reducer finiteContext finiteReducer k

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedTransducer
