import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPCallComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSolverExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTM2OutputBound

/-! # Timed dispatch of already serialized binary LP requests -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open StateTransition Turing
open Turing.TM2.Stmt

/-- A finite-alphabet framing of binary messages, with one distinct delimiter per message. -/
def frameLPBitLists (messages : List (List Bool)) : List (Option Bool) :=
  messages.flatMap fun bits => bits.map some ++ [none]

namespace LPBatchMachine

inductive Track where
  | request | scratch | reply
  deriving DecidableEq

instance : Fintype Track :=
  ⟨{.request, .scratch, .reply}, by intro track; cases track <;> simp⟩

inductive Phase where
  | readFrame | loadRequest | readReply | emitFrames
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.readFrame, .loadRequest, .readReply, .emitFrames}, by intro phase; cases phase <;> simp⟩

abbrev Symbol := Option Bool
abbrev Local := Option Symbol
abbrev DriverCommand (machine : TM2ComputableAux Bool Bool) :=
  LPCallMachine.Statement machine.tm (fun _ : Track => Symbol) Phase Local

private def jump {machine : TM2ComputableAux Bool Bool} (next : Phase) : DriverCommand machine :=
  .load (fun state => (state.1, none)) (.goto (fun _ => .inr next))

private def readSymbol {machine : TM2ComputableAux Bool Bool} (track : Track)
    (next : DriverCommand machine) : DriverCommand machine :=
  .pop (.inr track) (fun state symbol => (state.1, symbol)) next

private def writeSymbol {machine : TM2ComputableAux Bool Bool} (track : Track)
    (next : DriverCommand machine) : DriverCommand machine :=
  .push (.inr track) (fun state => state.2.getD none) next

private def commands (machine : TM2ComputableAux Bool Bool) : Phase → DriverCommand machine
  | .readFrame => readSymbol .request
      (.branch (fun state => state.2.isNone) (jump .emitFrames)
        (.branch (fun state => (state.2.getD none).isNone) (jump .loadRequest)
          (writeSymbol .scratch (jump .readFrame))))
  | .loadRequest => readSymbol .scratch
      (.branch (fun state => state.2.isNone)
        (.load (fun _ => (machine.tm.initialState, none)) (.goto (fun _ => .inl machine.tm.main)))
        (.push (.inl machine.tm.k₀)
          (fun state => machine.inputAlphabet.symm ((state.2.getD none).getD false))
          (jump .loadRequest)))
  | .readReply => .pop (.inl machine.tm.k₁)
      (fun state letter => (state.1, letter.map fun bit => some (machine.outputAlphabet bit)))
      (.branch (fun state => state.2.isNone) (.push (.inr .reply) (fun _ => none) (jump .readFrame))
        (writeSymbol .reply (jump .readReply)))
  | .emitFrames => readSymbol .reply
      (.branch (fun state => state.2.isNone) (.load (fun _ => (machine.tm.initialState, none)) .halt)
        (writeSymbol .request (jump .emitFrames)))

/-- Call the given solver once per framed request and return its binary replies in order. -/
def machine (solver : TM2ComputableAux Bool Bool) : FinTM2 :=
  letI := solver.tm.kFin
  letI := solver.tm.ΛFin
  letI := solver.tm.σFin
  { K := solver.tm.K ⊕ Track
    k₀ := .inr .request
    k₁ := .inr .request
    Γ := LPCallMachine.Alphabet solver.tm.Γ (fun _ => Symbol)
    Λ := solver.tm.Λ ⊕ Phase
    main := .inr .readFrame
    σ := solver.tm.σ × Local
    initialState := (solver.tm.initialState, none)
    m := LPCallMachine.program solver.tm .readReply (commands solver) }

/-- The dispatcher uses finite alphabets whenever the cited solver does. -/
theorem finiteAlphabet (solver : TM2ComputableAux Bool Bool) (finite : ∀ k, Finite (solver.tm.Γ k))
    (k : (machine solver).K) : Finite ((machine solver).Γ k) := by
  change solver.tm.K ⊕ Track at k
  cases k with
  | inl i => exact finite i
  | inr i => exact inferInstanceAs (Finite Symbol)

private def buffers (request scratch reply : List Symbol) : Track → List Symbol
  | .request => request
  | .scratch => scratch
  | .reply => reply

@[simp] private theorem update_request (r s o v : List Symbol) :
    Function.update (buffers r s o) .request v = buffers v s o := by
  funext track
  cases track <;> simp [buffers]

@[simp] private theorem update_scratch (r s o v : List Symbol) :
    Function.update (buffers r s o) .scratch v = buffers r v o := by
  funext track
  cases track <;> simp [buffers]

@[simp] private theorem update_reply (r s o v : List Symbol) :
    Function.update (buffers r s o) .reply v = buffers r s v := by
  funext track
  cases track <;> simp [buffers]

private def onStack (tm : FinTM2) (k : tm.K) (words : List (tm.Γ k)) : ∀ j, List (tm.Γ j) :=
  Function.update (fun _ => []) k words

@[simp] private theorem onStack_same (tm : FinTM2) (k : tm.K) (words : List (tm.Γ k)) :
    onStack tm k words k = words := Function.update_self _ _ _

@[simp] private theorem onStack_nil (tm : FinTM2) (k : tm.K) :
    onStack tm k [] = fun _ => [] := Function.update_eq_self _ _

@[simp] private theorem update_onStack (tm : FinTM2) (k : tm.K) (words newWords : List (tm.Γ k)) :
    Function.update (onStack tm k words) k newWords = onStack tm k newWords := by
  funext j
  by_cases h : j = k
  · subst j
    simp
  · simp [onStack, h]

private theorem initList_stacks (tm : FinTM2) (input : List (tm.Γ tm.k₀)) :
    (initList tm input).stk = onStack tm tm.k₀ input := by
  funext j
  by_cases h : j = tm.k₀
  · subst j
    simp [initList]
  · simp [initList, onStack, h]

private theorem haltList_stacks (tm : FinTM2) (output : List (tm.Γ tm.k₁)) :
    (haltList tm output).stk = onStack tm tm.k₁ output := by
  funext j
  by_cases h : j = tm.k₁
  · subst j
    simp [haltList]
  · simp [haltList, onStack, h]

private def driverCfg (solver : TM2ComputableAux Bool Bool) (phase : Option Phase)
    (inner : ∀ k, List (solver.tm.Γ k)) (r s o : List Symbol) : (machine solver).Cfg where
  l := phase.map Sum.inr
  var := (solver.tm.initialState, none)
  stk := LPCallMachine.joinTapes inner (buffers r s o)

private def readCfg (solver : TM2ComputableAux Bool Bool) (r s o : List Symbol) : (machine solver).Cfg :=
  driverCfg solver (some .readFrame) (fun _ => []) r s o

private def loadCfg (solver : TM2ComputableAux Bool Bool) (r s o : List Symbol) (bits : List Bool) :
    (machine solver).Cfg :=
  driverCfg solver (some .loadRequest) (onStack solver.tm solver.tm.k₀ (bits.map solver.inputAlphabet.symm)) r s o

private def replyCfg (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (bits : List Bool) :
    (machine solver).Cfg :=
  driverCfg solver (some .readReply) (onStack solver.tm solver.tm.k₁ (bits.map solver.outputAlphabet.symm)) r [] o

private def emitCfg (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) : (machine solver).Cfg :=
  driverCfg solver (some .emitFrames) (fun _ => []) r [] o

private def callCfg (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (bits : List Bool) :
    (machine solver).Cfg where
  l := some (.inl solver.tm.main)
  var := (solver.tm.initialState, none)
  stk := LPCallMachine.joinTapes (onStack solver.tm solver.tm.k₀ (bits.map solver.inputAlphabet.symm))
    (buffers r [] o)

private theorem callCfg_eq (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (bits : List Bool) :
    callCfg solver r o bits =
      LPCallMachine.configuration .readReply (initList solver.tm (bits.map solver.inputAlphabet.symm))
        none (buffers r [] o) := by
  unfold callCfg LPCallMachine.configuration
  rw [initList_stacks]
  rfl

private theorem replyCfg_eq (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (bits : List Bool) :
    replyCfg solver r o bits =
      LPCallMachine.configuration .readReply (haltList solver.tm (bits.map solver.outputAlphabet.symm))
        none (buffers r [] o) := by
  unfold replyCfg driverCfg LPCallMachine.configuration
  rw [haltList_stacks]
  rfl

private theorem init_eq_read (solver : TM2ComputableAux Bool Bool) (bits : List Symbol) :
    initList (machine solver) bits = readCfg solver bits [] [] := by
  simp only [initList, readCfg, driverCfg, machine]
  congr 1
  funext k
  rcases k with k | (_ | _ | _) <;> simp [LPCallMachine.joinTapes, buffers]
  rfl

private theorem halt_eq_driver (solver : TM2ComputableAux Bool Bool) (bits : List Symbol) :
    haltList (machine solver) bits = driverCfg solver none (fun _ => []) bits [] [] := by
  simp only [haltList, driverCfg, machine]
  congr 1
  funext k
  rcases k with k | (_ | _ | _) <;> simp [LPCallMachine.joinTapes, buffers]
  rfl

private def timedStep {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

private def timedThen {C : Type} {step : C → Option C} {a b c : C} {m n : ℕ}
    (left : EvalsToInTime step a (some b) m) (right : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans step m n a b (some c) left right

private def timedOfLe {C : Type} {step : C → Option C} {a b : C} {m n : ℕ}
    (run : EvalsToInTime step a (some b) m) (h : m ≤ n) : EvalsToInTime step a (some b) n :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

@[simp] private theorem join_inner {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (k : K) :
    LPCallMachine.joinTapes inner outer (.inl k) = inner k := rfl

@[simp] private theorem join_outer {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (j : J) :
    LPCallMachine.joinTapes inner outer (.inr j) = outer j := rfl

attribute [local simp] machine LPCallMachine.program driverCfg commands jump readSymbol writeSymbol

private theorem step_read_bit (solver : TM2ComputableAux Bool Bool) (bits : List Symbol)
    (scratch out : List Symbol) (bit : Bool) :
    (machine solver).step (readCfg solver (some bit :: bits) scratch out) =
      some (readCfg solver bits (some bit :: scratch) out) := by
  simp [readCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_read_delimiter (solver : TM2ComputableAux Bool Bool) (r s o : List Symbol) :
    (machine solver).step (readCfg solver (none :: r) s o) = some (loadCfg solver r s o []) := by
  simp [readCfg, loadCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_read_end (solver : TM2ComputableAux Bool Bool) (out : List Symbol) :
    (machine solver).step (readCfg solver [] [] out) = some (emitCfg solver [] out) := by
  simp [readCfg, emitCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_load_bit (solver : TM2ComputableAux Bool Bool) (r s o : List Symbol)
    (input : List Bool) (bit : Bool) :
    (machine solver).step (loadCfg solver r (some bit :: s) o input) =
      some (loadCfg solver r s o (bit :: input)) := by
  simp [loadCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _)
  · by_cases hk : k = solver.tm.k₀
    · subst k
      simp [Function.update, LPCallMachine.joinTapes, onStack]
    · simp [Function.update, LPCallMachine.joinTapes, onStack, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_load_end (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (input : List Bool) :
    (machine solver).step (loadCfg solver r [] o input) = some (callCfg solver r o input) := by
  simp [loadCfg, callCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers, onStack]

private theorem step_reply_bit (solver : TM2ComputableAux Bool Bool) (r o : List Symbol)
    (bits : List Bool) (bit : Bool) :
    (machine solver).step (replyCfg solver r o (bit :: bits)) =
      some (replyCfg solver r (some bit :: o) bits) := by
  simp [replyCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _)
  · by_cases hk : k = solver.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes, onStack]
    · simp [Function.update, LPCallMachine.joinTapes, onStack, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_reply_end (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) :
    (machine solver).step (replyCfg solver r o []) = some (readCfg solver r [] (none :: o)) := by
  simp [replyCfg, readCfg, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _)
  · by_cases hk : k = solver.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes]
    · simp [Function.update, LPCallMachine.joinTapes, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_emit_symbol (solver : TM2ComputableAux Bool Bool) (r o : List Symbol) (symbol : Symbol) :
    (machine solver).step (emitCfg solver r (symbol :: o)) = some (emitCfg solver (symbol :: r) o) := by
  simp [emitCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers]

private theorem step_emit_end (solver : TM2ComputableAux Bool Bool) (output : List Symbol) :
    (machine solver).step (emitCfg solver output []) = some (haltList (machine solver) output) := by
  rw [halt_eq_driver]
  simp [emitCfg, buffers, TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext index
  rcases index with k | (_ | _ | _) <;> simp [Function.update, LPCallMachine.joinTapes, buffers]

private def readFrameInTime (solver : TM2ComputableAux Bool Bool) (bits : List Bool)
    (rest scratch out : List Symbol) :
    EvalsToInTime (machine solver).step
      (readCfg solver (bits.map some ++ none :: rest) scratch out)
      (some (loadCfg solver rest ((bits.map some).reverse ++ scratch) out [])) (bits.length + 1) := by
  induction bits generalizing scratch with
  | nil => exact timedStep (step_read_delimiter solver rest scratch out)
  | cons bit bits ih =>
    have h := timedThen (timedStep (step_read_bit solver (bits.map some ++ none :: rest) scratch out bit))
      (ih (some bit :: scratch))
    simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using h

private def loadRequestInTime (solver : TM2ComputableAux Bool Bool) (bits input : List Bool)
    (rest out : List Symbol) :
    EvalsToInTime (machine solver).step (loadCfg solver rest (bits.map some) out input)
      (some (callCfg solver rest out (bits.reverse ++ input))) (bits.length + 1) := by
  induction bits generalizing input with
  | nil => exact timedStep (step_load_end solver rest out input)
  | cons bit bits ih =>
    have h := timedThen (timedStep (step_load_bit solver rest (bits.map some) out input bit))
      (ih (bit :: input))
    simpa only [List.map_cons, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using h

private def readReplyInTime (solver : TM2ComputableAux Bool Bool) (bits : List Bool)
    (rest out : List Symbol) :
    EvalsToInTime (machine solver).step (replyCfg solver rest out bits)
      (some (readCfg solver rest [] (none :: (bits.map some).reverse ++ out))) (bits.length + 1) := by
  induction bits generalizing out with
  | nil => exact timedStep (step_reply_end solver rest out)
  | cons bit bits ih =>
    have h := timedThen (timedStep (step_reply_bit solver rest out bits bit)) (ih (some bit :: out))
    simpa only [List.map_cons, List.reverse_cons, List.singleton_append,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using h

private def emitFramesInTime (solver : TM2ComputableAux Bool Bool) (reply out : List Symbol) :
    EvalsToInTime (machine solver).step (emitCfg solver out reply)
      (some (haltList (machine solver) (reply.reverse ++ out))) (reply.length + 1) := by
  induction reply generalizing out with
  | nil => exact timedStep (step_emit_end solver out)
  | cons bit bits ih =>
    have h := timedThen (timedStep (step_emit_symbol solver out bits bit)) (ih (bit :: out))
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc,
      List.length_cons, Nat.add_comm 1 (bits.length + 1)] using h

/-- One already encoded request and its certified binary reply and step bound. -/
structure Call (solver : TM2ComputableAux Bool Bool) where
  request : List Bool
  reply : List Bool
  fuel : ℕ
  run : TM2OutputsInTime solver.tm (request.map solver.inputAlphabet.symm)
    (some (reply.map solver.outputAlphabet.symm)) fuel

private def oneCallInTime (solver : TM2ComputableAux Bool Bool) (call : Call solver)
    (rest out : List Symbol) :
    EvalsToInTime (machine solver).step
      (readCfg solver (call.request.map some ++ none :: rest) [] out)
      (some (readCfg solver rest [] (none :: (call.reply.map some).reverse ++ out)))
      (2 * call.request.length + call.fuel + call.reply.length + 3) := by
  have hRead := readFrameInTime solver call.request rest [] out
  have hLoad := loadRequestInTime solver call.request.reverse [] rest out
  simp only [List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hRead hLoad
  have hCall := LPCallMachine.callInTime solver.tm .readReply (commands solver) none
    (buffers rest [] out) _ _ call.run
  have hTimed : EvalsToInTime (machine solver).step (callCfg solver rest out call.request)
      (some (replyCfg solver rest out call.reply)) call.fuel := by
    rwa [callCfg_eq, replyCfg_eq]
  have hReply := readReplyInTime solver call.reply rest out
  exact timedOfLe (timedThen (timedThen (timedThen hRead hLoad) hTimed) hReply) (by omega)

private def callsInTime (solver : TM2ComputableAux Bool Bool) (calls : List (Call solver)) (out : List Symbol) :
    EvalsToInTime (machine solver).step (readCfg solver (frameLPBitLists (calls.map Call.request)) [] out)
      (some (readCfg solver [] [] ((frameLPBitLists (calls.map Call.reply)).reverse ++ out)))
      ((calls.map fun c => 2 * c.request.length + c.fuel + c.reply.length + 3).sum) := by
  induction calls generalizing out with
  | nil => exact EvalsToInTime.refl _ _
  | cons call calls ih =>
    have h := timedThen (oneCallInTime solver call (frameLPBitLists (calls.map Call.request)) out)
      (ih (none :: (call.reply.map some).reverse ++ out))
    simpa only [frameLPBitLists, List.map_cons, List.flatMap_cons, List.cons_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.append_assoc, List.sum_cons] using h

theorem frame_length (words : List (List Bool)) :
    (frameLPBitLists words).length = (words.map fun bits => bits.length + 1).sum := by
  induction words with
  | nil => rfl
  | cons bits words ih =>
    change ((bits.map some ++ [none]) ++ frameLPBitLists words).length =
      bits.length + 1 + (words.map fun bits => bits.length + 1).sum
    rw [List.length_append, List.length_append, List.length_map, List.length_singleton, ih]

/-- Total label transitions for framing, inlined solver calls, and output collection. -/
def callListTime {solver : TM2ComputableAux Bool Bool} (calls : List (Call solver)) : ℕ :=
  2 + (calls.map fun c => 2 * c.request.length + c.fuel + 2 * c.reply.length + 4).sum

/-- Execute a list of independently certified solver requests. Both endpoints below are
ordinary finite-alphabet tapes when the cited LP solver uses finite alphabets. -/
def outputsInTime (solver : TM2ComputableAux Bool Bool) (calls : List (Call solver)) :
    TM2OutputsInTime (machine solver) (frameLPBitLists (calls.map Call.request))
      (some (frameLPBitLists (calls.map Call.reply))) (callListTime calls) := by
  let output := frameLPBitLists (calls.map Call.reply)
  have hCalls := callsInTime solver calls []
  have hEmit := emitFramesInTime solver output.reverse []
  rw [List.append_nil] at hCalls
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hEmit
  have h := timedThen (timedThen hCalls (timedStep (step_read_end solver output.reverse))) hEmit
  have hSum :
      (calls.map fun c => 2 * c.request.length + c.fuel + 2 * c.reply.length + 4).sum =
        (calls.map fun c => 2 * c.request.length + c.fuel + c.reply.length + 3).sum + output.length := by
    dsimp only [output]
    rw [frame_length, List.map_map, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply]
    omega
  change EvalsToInTime (machine solver).step
    (initList (machine solver) (frameLPBitLists (calls.map Call.request)))
    (some (haltList (machine solver) output)) _
  rw [init_eq_read]
  exact timedOfLe h (by unfold callListTime; omega)

/-- The framed reply is bounded by the exact input length and the certified LP fuel. -/
theorem Call.reply_length_le {solver : TM2ComputableAux Bool Bool} (call : Call solver) :
    call.reply.length ≤ call.request.length + call.fuel * tm2PushBound solver.tm := by
  simpa only [List.length_map] using
    tm2_output_length_le_of_time solver.tm _ _ call.fuel call.run

/-- A common tape-size and per-call fuel cap bounds all dispatcher transitions. -/
theorem callListTime_le {solver : TM2ComputableAux Bool Bool} (calls : List (Call solver))
    {inputCap fuelCap : ℕ}
    (hCaps : ∀ c ∈ calls, c.request.length ≤ inputCap ∧ c.fuel ≤ fuelCap) :
    callListTime calls ≤ 2 + calls.length *
      (2 * inputCap + fuelCap + 2 * (inputCap + fuelCap * tm2PushBound solver.tm) + 4) := by
  let bound := 2 * inputCap + fuelCap + 2 * (inputCap + fuelCap * tm2PushBound solver.tm) + 4
  have hCost (c) (hc : c ∈ calls) : 2 * c.request.length + c.fuel + 2 * c.reply.length + 4 ≤ bound := by
    obtain ⟨hInput, hFuel⟩ := hCaps c hc
    have hReply := c.reply_length_le.trans
      (Nat.add_le_add hInput (Nat.mul_le_mul_right _ hFuel))
    dsimp only [bound]
    omega
  have hSum : (calls.map fun c => 2 * c.request.length + c.fuel + 2 * c.reply.length + 4).sum ≤
      calls.length * bound := by
    induction calls with
    | nil => simp
    | cons c rest ih =>
      have hc := hCost c (by simp)
      have hrest := ih (fun a ha => hCaps a (List.mem_cons_of_mem c ha))
        (fun a ha => hCost a (List.mem_cons_of_mem c ha))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      exact (Nat.add_le_add hc hrest).trans_eq (by rw [Nat.succ_mul, Nat.add_comm])
  exact Nat.add_le_add_left hSum _

end LPBatchMachine

/-- The exact request, output and time of the cited solver on a single feasible bounded LP. -/
def KhachiyanBinarySolver.batchCall (solver : KhachiyanBinarySolver) (P : EncodedRationalLP)
    (hF : ∃ x, P.feasible x) (hB : P.objectiveBoundedBelow) : LPBatchMachine.Call solver.machine where
  request := P.encode
  reply := encodeRational (solver.solve P)
  fuel := solver.prefactor * (P.numVariables + P.numConstraints + P.maxBitLength + 1) ^ solver.degree
  run := solver.outputsInTime P hF hB

/-- The framed reply is precisely the rational returned by the production LP adapter. -/
theorem KhachiyanBinarySolver.batchCall_reply_eq (solver : KhachiyanBinarySolver) (P : EncodedRationalLP)
    (hF : ∃ x, P.feasible x) (hB : P.objectiveBoundedBelow) :
    (solver.execute P).map encodeRational = some (solver.batchCall P hF hB).reply := by
  rw [solver.execute_eq P hF hB]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
