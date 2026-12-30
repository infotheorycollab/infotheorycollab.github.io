import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPCallComposition

/-! # Timed composition of finite-alphabet stack transducers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedTransducer

open StateTransition Turing

/-- A run uses the specified encodings of input and output symbols. -/
abbrev RunsInTime {α β : Type} (m : TM2ComputableAux α β) (input : List α) (output : List β) (time : ℕ) :=
  TM2OutputsInTime m.tm (input.map m.inputAlphabet.symm) (some (output.map m.outputAlphabet.symm)) time

/-- Chain two certified paths of one machine. -/
def thenRun {C : Type} {step : C → Option C} {a b c : C} {m n : ℕ}
    (left : EvalsToInTime step a (some b) m) (right : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans step m n a b (some c) left right

/-- A successful transition is a one-step timed path. -/
def oneStep {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    EvalsToInTime step a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

/-- Increase the bound on a timed path without changing the path. -/
def enlargeTime {C : Type} {step : C → Option C} {a b : C} {m n : ℕ}
    (run : EvalsToInTime step a (some b) m) (h : m ≤ n) : EvalsToInTime step a (some b) n :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

/-- Put a word on one stack of an otherwise empty family. -/
def isolatedStack (tm : FinTM2) (k : tm.K) (word : List (tm.Γ k)) : ∀ j, List (tm.Γ j) :=
  Function.update (fun _ => []) k word

@[simp] theorem isolatedStack_at (tm : FinTM2) (k : tm.K) (word : List (tm.Γ k)) :
    isolatedStack tm k word k = word := Function.update_self _ _ _

@[simp] theorem isolatedStack_nil (tm : FinTM2) (k : tm.K) :
    isolatedStack tm k [] = fun _ => [] := Function.update_eq_self _ _

theorem init_stacks (tm : FinTM2) (word : List (tm.Γ tm.k₀)) :
    (initList tm word).stk = isolatedStack tm tm.k₀ word := by
  funext j
  by_cases h : j = tm.k₀
  · subst j
    simp [initList]
  · simp [initList, isolatedStack, h]

theorem halt_stacks (tm : FinTM2) (word : List (tm.Γ tm.k₁)) :
    (haltList tm word).stk = isolatedStack tm tm.k₁ word := by
  funext j
  by_cases h : j = tm.k₁
  · subst j
    simp [haltList]
  · simp [haltList, isolatedStack, h]

/-- Map a path through an embedding which simulates every successful transition. -/
def transportRun {C D : Type} {step : C → Option C} {step' : D → Option D}
    (embed : C → D)
    (move : ∀ {a b}, step a = some b → step' (embed a) = some (embed b))
    {a b : C} {time : ℕ} (run : EvalsToInTime step a (some b) time) :
    EvalsToInTime step' (embed a) (some (embed b)) time := by
  refine ⟨⟨run.steps, ?_⟩, run.steps_le_m⟩
  have h := run.evals_in_steps
  generalize run.steps = n at h ⊢
  clear run
  induction n generalizing b with
  | zero =>
    have heq : a = b := Option.some.inj h
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hMid : (flip bind step)^[n] (some a) with
    | none =>
      rw [hMid] at h
      contradiction
    | some middle =>
      rw [hMid] at h
      change step middle = some b at h
      rw [ih hMid]
      exact move h

namespace Pair

inductive Phase where
  | unload | load
  deriving DecidableEq

instance : Fintype Phase := ⟨{.unload, .load}, by intro x; cases x <;> simp⟩

abbrev ExtraAlphabet (b : FinTM2) (β : Type) := LPCallMachine.Alphabet b.Γ (fun _ : Unit => β)
abbrev ExtraLabel (b : FinTM2) := b.Λ ⊕ Phase
abbrev ExtraState (b : FinTM2) (β : Type) := b.σ × Option β
abbrev Statement (a b : FinTM2) (β : Type) :=
  LPCallMachine.Statement a (ExtraAlphabet b β) (ExtraLabel b) (ExtraState b β)

private def embedSecond (a b : FinTM2) (β : Type) :
    TM2.Stmt b.Γ b.Λ b.σ → Statement a b β
  | .push k f next => .push (.inr (.inl k)) (fun state => f state.2.1) (embedSecond a b β next)
  | .peek k f next =>
      .peek (.inr (.inl k)) (fun state x => (state.1, (f state.2.1 x, state.2.2))) (embedSecond a b β next)
  | .pop k f next =>
      .pop (.inr (.inl k)) (fun state x => (state.1, (f state.2.1 x, state.2.2))) (embedSecond a b β next)
  | .load f next => .load (fun state => (state.1, (f state.2.1, state.2.2))) (embedSecond a b β next)
  | .branch f left right =>
      .branch (fun state => f state.2.1) (embedSecond a b β left) (embedSecond a b β right)
  | .goto f => .goto (fun state => .inr (.inl (f state.2.1)))
  | .halt => .halt

private def go {a b : FinTM2} {β : Type} (p : Phase) : Statement a b β :=
  .load (fun state => (state.1, (state.2.1, none))) (.goto (fun _ => .inr (.inr p)))

private def driver {α β γ : Type} [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) : ExtraLabel b.tm → Statement a.tm b.tm β
  | .inl label => embedSecond a.tm b.tm β (b.tm.m label)
  | .inr .unload => .pop (.inl a.tm.k₁)
      (fun state x => (state.1, (state.2.1, x.map a.outputAlphabet)))
      (.branch (fun state => state.2.2.isNone) (go .load)
        (.push (.inr (.inr ())) (fun state => state.2.2.getD default) (go .unload)))
  | .inr .load => .pop (.inr (.inr ())) (fun state x => (state.1, (state.2.1, x)))
      (.branch (fun state => state.2.2.isNone)
        (.load (fun _ => (a.tm.initialState, (b.tm.initialState, none)))
          (.goto (fun _ => .inr (.inl b.tm.main))))
        (.push (.inr (.inl b.tm.k₀)) (fun state => b.inputAlphabet.symm (state.2.2.getD default))
          (go .load)))

/-- The composed machine uses a single scratch stack to pass the first output in order. -/
def machine {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) : FinTM2 :=
  letI := a.tm.kFin
  letI := b.tm.kFin
  letI := a.tm.ΛFin
  letI := b.tm.ΛFin
  letI := a.tm.σFin
  letI := b.tm.σFin
  letI := a.tm.Γk₀Fin
  { K := a.tm.K ⊕ (b.tm.K ⊕ Unit)
    k₀ := .inl a.tm.k₀
    k₁ := .inr (.inl b.tm.k₁)
    Γ := LPCallMachine.Alphabet a.tm.Γ (ExtraAlphabet b.tm β)
    Λ := a.tm.Λ ⊕ ExtraLabel b.tm
    main := .inl a.tm.main
    σ := a.tm.σ × ExtraState b.tm β
    initialState := (a.tm.initialState, (b.tm.initialState, none))
    m := LPCallMachine.program a.tm (.inr .unload) (driver a b) }

private def stageTapes {α β γ : Type} (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ)
    (old scratch fresh : List β) (preserved : ∀ k, List (a.tm.Γ k)) :
    ∀ k : a.tm.K ⊕ (b.tm.K ⊕ Unit), List (LPCallMachine.Alphabet a.tm.Γ (ExtraAlphabet b.tm β) k) :=
  LPCallMachine.joinTapes (Function.update preserved a.tm.k₁ (old.map a.outputAlphabet.symm))
    (LPCallMachine.joinTapes (isolatedStack b.tm b.tm.k₀ (fresh.map b.inputAlphabet.symm)) (fun _ => scratch))

private def transferCfg {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (phase : Phase) (old scratch fresh : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) : (machine a b).Cfg where
  l := some (.inr (.inr phase))
  var := (a.tm.initialState, (b.tm.initialState, none))
  stk := stageTapes a b old scratch fresh preserved

private def secondCfg {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (cfg : b.tm.Cfg)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) : (machine a b).Cfg where
  l := cfg.l.map fun label => .inr (.inl label)
  var := (a.tm.initialState, (cfg.var, none))
  stk := LPCallMachine.joinTapes preserved (LPCallMachine.joinTapes cfg.stk (fun _ => []))

private theorem embedSecond_aux {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (statement : TM2.Stmt b.tm.Γ b.tm.Λ b.tm.σ)
    (state : b.tm.σ) (inner : ∀ k, List (b.tm.Γ k))
    (preserved : ∀ k, List (a.tm.Γ k)) :
    TM2.stepAux (embedSecond a.tm b.tm β statement) (a.tm.initialState, (state, none))
        (LPCallMachine.joinTapes preserved (LPCallMachine.joinTapes inner (fun _ => []))) =
      secondCfg a b (TM2.stepAux statement state inner) preserved := by
  induction statement generalizing state inner with
  | push k f next ih =>
    change TM2.stepAux (embedSecond a.tm b.tm β next) (a.tm.initialState, (state, none))
      (Function.update (LPCallMachine.joinTapes preserved (LPCallMachine.joinTapes inner (fun _ => [])))
        (.inr (.inl k)) (f state :: inner k)) = _
    rw [LPCallMachine.update_outer, LPCallMachine.update_inner]
    exact ih _ _
  | peek k f next ih => exact ih _ _
  | pop k f next ih =>
    change TM2.stepAux (embedSecond a.tm b.tm β next) (a.tm.initialState, (f state (inner k).head?, none))
      (Function.update (LPCallMachine.joinTapes preserved (LPCallMachine.joinTapes inner (fun _ => [])))
        (.inr (.inl k)) (inner k).tail) = _
    rw [LPCallMachine.update_outer, LPCallMachine.update_inner]
    exact ih _ _
  | load f next ih => exact ih _ _
  | branch f left right ihLeft ihRight =>
    cases h : f state <;> simp [embedSecond, h, ihLeft, ihRight]
    all_goals rfl
  | goto f => rfl
  | halt => rfl

private theorem stepSecond {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) {before after : b.tm.Cfg}
    (h : b.tm.step before = some after)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    (machine a b).step (secondCfg a b before preserved) = some (secondCfg a b after preserved) := by
  rcases before with ⟨label, state, inner⟩
  cases label with
  | none => simp at h
  | some label =>
    simp at h
    have heq := Option.some.inj h
    subst after
    exact congrArg some (embedSecond_aux a b (b.tm.m label) state inner preserved)

@[simp] private theorem join_left {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (i : K) :
    LPCallMachine.joinTapes inner outer (.inl i) = inner i := rfl

@[simp] private theorem join_right {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) (i : J) :
    LPCallMachine.joinTapes inner outer (.inr i) = outer i := rfl

attribute [local simp] machine LPCallMachine.program driver go transferCfg stageTapes

private theorem step_unload {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (x : β) (old scratch fresh : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    (machine a b).step (transferCfg a b .unload (x :: old) scratch fresh preserved) =
      some (transferCfg a b .unload old (x :: scratch) fresh preserved) := by
  simp [TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext position
  rcases position with k | (j | ⟨⟩)
  · by_cases hk : k = a.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes]
    · simp [Function.update, LPCallMachine.joinTapes, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes]

private theorem step_unload_end {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (scratch fresh : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    (machine a b).step (transferCfg a b .unload [] scratch fresh preserved) =
      some (transferCfg a b .load [] scratch fresh preserved) := by
  simp [TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext position
  rcases position with k | (j | ⟨⟩)
  · by_cases hk : k = a.tm.k₁
    · subst k
      simp [Function.update, LPCallMachine.joinTapes]
    · simp [Function.update, LPCallMachine.joinTapes, hk]
  all_goals simp [Function.update, LPCallMachine.joinTapes]

private theorem step_load {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (x : β) (scratch fresh : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    (machine a b).step (transferCfg a b .load [] (x :: scratch) fresh preserved) =
      some (transferCfg a b .load [] scratch (x :: fresh) preserved) := by
  simp [TM2.step, TM2.stepAux, Sum.elim]
  congr 2
  funext position
  rcases position with k | (j | ⟨⟩)
  case inr.inl =>
    by_cases hj : j = b.tm.k₀
    · subst j
      simp [Function.update, LPCallMachine.joinTapes, isolatedStack]
    · simp [Function.update, LPCallMachine.joinTapes, isolatedStack, hj]
  all_goals simp [Function.update, LPCallMachine.joinTapes]

private theorem step_enter_second {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (input : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    (machine a b).step (transferCfg a b .load [] [] input preserved) =
      some (secondCfg a b (initList b.tm (input.map b.inputAlphabet.symm))
        (Function.update preserved a.tm.k₁ [])) := by
  unfold secondCfg
  rw [init_stacks]
  simp [TM2.step, TM2.stepAux, Sum.elim, initList]
  congr 2
  funext position
  rcases position with k | (j | ⟨⟩) <;> simp [Function.update, LPCallMachine.joinTapes]

private def unloadInTime {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (old scratch : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    EvalsToInTime (machine a b).step (transferCfg a b .unload old scratch [] preserved)
      (some (transferCfg a b .load [] (old.reverse ++ scratch) [] preserved)) (old.length + 1) := by
  induction old generalizing scratch with
  | nil => exact oneStep (step_unload_end a b scratch [] preserved)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.singleton_append, List.cons_append, List.nil_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_unload a b x xs scratch [] preserved)) (ih (x :: scratch))

private def loadInTime {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (scratch fresh : List β)
    (preserved : ∀ k, List (a.tm.Γ k) := fun _ => []) :
    EvalsToInTime (machine a b).step (transferCfg a b .load [] scratch fresh preserved)
      (some (secondCfg a b (initList b.tm ((scratch.reverse ++ fresh).map b.inputAlphabet.symm))
        (Function.update preserved a.tm.k₁ [])))
      (scratch.length + 1) := by
  induction scratch generalizing fresh with
  | nil => exact oneStep (step_enter_second a b fresh preserved)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.singleton_append, List.cons_append, List.nil_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_load a b x xs fresh preserved)) (ih (x :: fresh))

private theorem init_eq {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (input : List α) :
    initList (machine a b) (input.map a.inputAlphabet.symm) =
      LPCallMachine.configuration (.inr .unload) (initList a.tm (input.map a.inputAlphabet.symm))
        (b.tm.initialState, none) (LPCallMachine.joinTapes (fun _ => []) (fun _ => [])) := by
  unfold LPCallMachine.configuration
  rw [init_stacks a.tm]
  simp only [initList, machine]
  congr 1
  funext i
  rcases i with k | (j | ⟨⟩)
  · by_cases hk : k = a.tm.k₀
    · subst k
      simp [isolatedStack, Function.update, LPCallMachine.joinTapes]
      rfl
    · simp [isolatedStack, Function.update, LPCallMachine.joinTapes, hk]
  all_goals simp [LPCallMachine.joinTapes]

private theorem unloaded_eq {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (middle : List β) :
    LPCallMachine.configuration (.inr .unload) (haltList a.tm (middle.map a.outputAlphabet.symm))
      (b.tm.initialState, none) (LPCallMachine.joinTapes (fun _ => []) (fun _ => [])) =
      transferCfg a b .unload middle [] [] := by
  unfold LPCallMachine.configuration transferCfg stageTapes
  rw [halt_stacks]
  simp only [haltList, List.map_nil, isolatedStack_nil]
  rfl

private theorem halt_eq {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (output : List γ) :
    secondCfg a b (haltList b.tm (output.map b.outputAlphabet.symm)) =
      haltList (machine a b) (output.map b.outputAlphabet.symm) := by
  unfold secondCfg
  rw [halt_stacks b.tm]
  simp only [haltList, machine]
  congr 1
  funext i
  rcases i with k | (j | ⟨⟩)
  case inr.inl =>
    by_cases hj : j = b.tm.k₁
    · subst j
      simp [isolatedStack, Function.update, LPCallMachine.joinTapes]
      rfl
    · simp [isolatedStack, Function.update, LPCallMachine.joinTapes, hj]
  all_goals simp [LPCallMachine.joinTapes]

end Pair

/-- Compose two transducers through a finite intermediate alphabet. -/
def compose {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) : TM2ComputableAux α γ where
  tm := Pair.machine a b
  inputAlphabet := a.inputAlphabet
  outputAlphabet := b.outputAlphabet

/-- Embed the second machine's final configuration, including its independent
working stacks, in the composed machine. -/
def composeFinalConfig {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (cfg : b.tm.Cfg) : (compose a b).tm.Cfg :=
  Pair.secondCfg a b cfg

@[simp] theorem composeFinalConfig_stack {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (cfg : b.tm.Cfg) (i : b.tm.K) :
    (composeFinalConfig a b cfg).stk (.inr (.inl i)) = cfg.stk i := rfl

/-- Transfer the first output and execute the second machine through the specified
configuration, preserving every one of its stacks. -/
def composeIntoInTime {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ)
    (input : List α) (middle : List β) (ending : b.tm.Cfg) {t₁ t₂ : ℕ}
    (runA : RunsInTime a input middle t₁)
    (runB : EvalsToInTime b.tm.step (initList b.tm (middle.map b.inputAlphabet.symm)) (some ending) t₂) :
    EvalsToInTime (compose a b).tm.step (initList (compose a b).tm (input.map a.inputAlphabet.symm))
      (some (composeFinalConfig a b ending)) (t₁ + t₂ + 2 * middle.length + 2) := by
  have hA := LPCallMachine.callInTime a.tm (.inr Pair.Phase.unload) (Pair.driver a b)
    (b.tm.initialState, none) (LPCallMachine.joinTapes (fun _ => []) (fun _ => [])) _ _ runA
  have hA' : EvalsToInTime (Pair.machine a b).step
      (initList (Pair.machine a b) (input.map a.inputAlphabet.symm))
      (some (Pair.transferCfg a b .unload middle [] [])) t₁ := by
    rw [Pair.init_eq, ← Pair.unloaded_eq]
    exact hA
  have hUn := Pair.unloadInTime a b middle []
  have hLoad := Pair.loadInTime a b middle.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, Function.update_eq_self] at hUn hLoad
  have hB := transportRun (Pair.secondCfg a b) (fun h => Pair.stepSecond a b h) runB
  exact enlargeTime (thenRun (thenRun (thenRun hA' hUn) hLoad) hB) (by omega)

/-- Embed the first-stage configuration with already loaded data tapes. -/
def composePreloadedInitial {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (initial : a.tm.Cfg) :
    (compose a b).tm.Cfg :=
  LPCallMachine.configuration (.inr Pair.Phase.unload) initial (b.tm.initialState, none)
    (LPCallMachine.joinTapes (fun _ => []) (fun _ => []))

/-- Embed the second endpoint and retain all first-stage tapes except the output
tape drained by the transfer. -/
def composePreloadedFinal {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (emitted : a.tm.Cfg) (ending : b.tm.Cfg) :
    (compose a b).tm.Cfg :=
  Pair.secondCfg a b ending (Function.update emitted.stk a.tm.k₁ [])

theorem composePreloadedFinal_preserved {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (emitted : a.tm.Cfg) (ending : b.tm.Cfg)
    (k : a.tm.K) (h : k ≠ a.tm.k₁) :
    (composePreloadedFinal a b emitted ending).stk (.inl k) = emitted.stk k := by
  change Function.update emitted.stk a.tm.k₁ [] k = emitted.stk k
  exact Function.update_of_ne h [] emitted.stk

@[simp] theorem composePreloadedFinal_second {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (emitted : a.tm.Cfg) (ending : b.tm.Cfg)
    (k : b.tm.K) :
    (composePreloadedFinal a b emitted ending).stk (.inr (.inl k)) = ending.stk k :=
  rfl

/-- Execute a preloaded first stage, move its emitted word to the second stage,
and run to the specified second endpoint. The bound charges both word transfers. -/
def composePreloadedIntoInTime {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ) (initial emitted : a.tm.Cfg)
    (middle : List β) (ending : b.tm.Cfg) {t₁ t₂ : ℕ}
    (halted : emitted.l = none) (reset : emitted.var = a.tm.initialState)
    (word : emitted.stk a.tm.k₁ = middle.map a.outputAlphabet.symm)
    (runA : EvalsToInTime a.tm.step initial (some emitted) t₁)
    (runB : EvalsToInTime b.tm.step (initList b.tm (middle.map b.inputAlphabet.symm)) (some ending) t₂) :
    EvalsToInTime (compose a b).tm.step (composePreloadedInitial a b initial)
      (some (composePreloadedFinal a b emitted ending)) (t₁ + t₂ + 2 * middle.length + 2) := by
  have hA := LPCallMachine.reachInTime a.tm (.inr Pair.Phase.unload) (Pair.driver a b)
    (b.tm.initialState, none) (LPCallMachine.joinTapes (fun _ => []) (fun _ => [])) _ _ runA
  have hcfg : composePreloadedInitial a b emitted =
      Pair.transferCfg a b .unload middle [] [] emitted.stk := by
    simp only [composePreloadedInitial, LPCallMachine.configuration, Pair.transferCfg, Pair.stageTapes,
      halted, reset, Option.elim, Function.update_eq_self, ← word, List.map_nil, isolatedStack_nil]
    rfl
  change EvalsToInTime (compose a b).tm.step (composePreloadedInitial a b initial)
    (some (composePreloadedInitial a b emitted)) t₁ at hA
  rw [hcfg] at hA
  have hUn := Pair.unloadInTime a b middle [] emitted.stk
  have hLoad := Pair.loadInTime a b middle.reverse [] emitted.stk
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hUn hLoad
  have hB := transportRun (fun cfg => composePreloadedFinal a b emitted cfg)
    (fun h => Pair.stepSecond a b h (Function.update emitted.stk a.tm.k₁ [])) runB
  exact enlargeTime (thenRun (thenRun (thenRun hA hUn) hLoad) hB) (by omega)

/-- Sequential execution charges the two runs and two transfers of the intermediate word. -/
def composeInTime {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ)
    (input : List α) (middle : List β) (output : List γ) {t₁ t₂ : ℕ}
    (runA : RunsInTime a input middle t₁) (runB : RunsInTime b middle output t₂) :
    RunsInTime (compose a b) input output (t₁ + t₂ + 2 * middle.length + 2) := by
  have h := composeIntoInTime a b input middle (haltList b.tm (output.map b.outputAlphabet.symm)) runA runB
  change EvalsToInTime (Pair.machine a b).step
    (initList (Pair.machine a b) (input.map a.inputAlphabet.symm))
    (some (haltList (Pair.machine a b) (output.map b.outputAlphabet.symm))) _
  rw [← Pair.halt_eq]
  exact h

/-- The composed machine inherits the finite alphabets of both machines. -/
theorem compose_finiteAlphabet {α β γ : Type} [Fintype β] [Inhabited β]
    (a : TM2ComputableAux α β) (b : TM2ComputableAux β γ)
    (finiteA : ∀ k, Finite (a.tm.Γ k)) (finiteB : ∀ k, Finite (b.tm.Γ k))
    (k : (compose a b).tm.K) : Finite ((compose a b).tm.Γ k) := by
  change a.tm.K ⊕ (b.tm.K ⊕ Unit) at k
  rcases k with k | (k | ⟨⟩)
  · exact finiteA k
  · exact finiteB k
  · exact inferInstanceAs (Finite β)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedTransducer
