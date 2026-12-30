import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! # An exact timed call to a TM2 subroutine with a driver continuation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPCallMachine

open StateTransition Turing

/-- The callee and its driver have disjoint stacks. -/
abbrev Alphabet {K J : Type} (Γ : K → Type) (Δ : J → Type) (index : K ⊕ J) : Type :=
  match index with
  | .inl k => Γ k
  | .inr j => Δ j

/-- Callee and driver labels share a machine while retaining separate local state. -/
abbrev Statement (tm : FinTM2) {J : Type} (Δ : J → Type) (L τ : Type) :=
  TM2.Stmt (Alphabet tm.Γ Δ) (tm.Λ ⊕ L) (tm.σ × τ)

private def embedStatement {K J Λ L σ τ : Type} {Γ : K → Type} {Δ : J → Type}
    (returnTo : L) : TM2.Stmt Γ Λ σ → TM2.Stmt (Alphabet Γ Δ) (Λ ⊕ L) (σ × τ)
  | .push k f next => .push (.inl k) (fun state => f state.1) (embedStatement returnTo next)
  | .peek k f next =>
      .peek (.inl k) (fun state bit => (f state.1 bit, state.2)) (embedStatement returnTo next)
  | .pop k f next =>
      .pop (.inl k) (fun state bit => (f state.1 bit, state.2)) (embedStatement returnTo next)
  | .load f next => .load (fun state => (f state.1, state.2)) (embedStatement returnTo next)
  | .branch f left right =>
      .branch (fun state => f state.1) (embedStatement returnTo left) (embedStatement returnTo right)
  | .goto f => .goto (fun state => .inl (f state.1))
  | .halt => .goto (fun _ => .inr returnTo)

/-- Execute the callee at inner labels and the driver at its own labels. A callee halt
returns to `returnTo` in the same transition. -/
def program (tm : FinTM2) {J L τ : Type} {Δ : J → Type} (returnTo : L)
    (driver : L → Statement tm Δ L τ) : tm.Λ ⊕ L → Statement tm Δ L τ :=
  Sum.elim (fun label => embedStatement returnTo (tm.m label)) driver

/-- Join the callee and driver stack contents using their disjoint indices. -/
def joinTapes {K J : Type} {Γ : K → Type} {Δ : J → Type}
    (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j)) :
    ∀ i, List (Alphabet Γ Δ i)
  | .inl k => inner k
  | .inr j => outer j

/-- A callee configuration embedded together with the untouched driver state and stacks. -/
def configuration {K J Λ L σ τ : Type} {Γ : K → Type} {Δ : J → Type} (returnTo : L)
    (cfg : TM2.Cfg Γ Λ σ) (driverState : τ) (driverStacks : ∀ j, List (Δ j)) :
    TM2.Cfg (Alphabet Γ Δ) (Λ ⊕ L) (σ × τ) where
  l := some (cfg.l.elim (.inr returnTo) .inl)
  var := (cfg.var, driverState)
  stk := joinTapes cfg.stk driverStacks

theorem update_inner {K J : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j))
    (k : K) (value : List (Γ k)) :
    Function.update (joinTapes inner outer) (.inl k) value = joinTapes (Function.update inner k value) outer := by
  funext i
  cases i with
  | inl a =>
    by_cases h : a = k
    · subst a
      simp only [Function.update_self, joinTapes]
    · have hsum : (Sum.inl a : K ⊕ J) ≠ Sum.inl k := by simpa using h
      simp only [Function.update_of_ne hsum, joinTapes, Function.update_of_ne h]
  | inr b => simp only [Function.update_of_ne Sum.inr_ne_inl, joinTapes]

/-- A driver-stack write preserves all callee stacks. -/
theorem update_outer {K J : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (inner : ∀ k, List (Γ k)) (outer : ∀ j, List (Δ j))
    (j : J) (value : List (Δ j)) :
    Function.update (joinTapes inner outer) (.inr j) value = joinTapes inner (Function.update outer j value) := by
  funext i
  cases i with
  | inl k => simp only [Function.update_of_ne Sum.inl_ne_inr, joinTapes]
  | inr b =>
    by_cases h : b = j
    · subst b
      simp only [Function.update_self, joinTapes]
    · have hsum : (Sum.inr b : K ⊕ J) ≠ Sum.inr j := by simpa using h
      simp only [Function.update_of_ne hsum, joinTapes, Function.update_of_ne h]

private theorem stepAux_embed {K J Λ L σ τ : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (returnTo : L) (statement : TM2.Stmt Γ Λ σ)
    (state : σ) (inner : ∀ k, List (Γ k)) (driverState : τ) (outer : ∀ j, List (Δ j)) :
    TM2.stepAux (embedStatement returnTo statement) (state, driverState)
        (joinTapes inner outer) =
      configuration returnTo (TM2.stepAux statement state inner) driverState outer := by
  induction statement generalizing state inner with
  | push k f next ih =>
    change TM2.stepAux (embedStatement returnTo next) (state, driverState)
      (Function.update (joinTapes inner outer) (.inl k) (f state :: inner k)) = _
    rw [update_inner]
    exact ih _ _
  | peek k f next ih =>
    exact ih (f state (inner k).head?) inner
  | pop k f next ih =>
    change TM2.stepAux (embedStatement returnTo next) (f state (inner k).head?, driverState)
      (Function.update (joinTapes inner outer) (.inl k) (inner k).tail) = _
    rw [update_inner]
    exact ih _ _
  | load f next ih =>
    simp only [embedStatement, TM2.stepAux.eq_4, ih]
  | branch p left right ihLeft ihRight =>
    cases h : p state <;> simp [embedStatement, h, ihLeft, ihRight]
  | goto f => rfl
  | halt => rfl

private theorem step_embed (tm : FinTM2) {J L τ : Type} [DecidableEq J] {Δ : J → Type}
    (returnTo : L) (driver : L → Statement tm Δ L τ) {a b : tm.Cfg}
    (driverState : τ) (driverStacks : ∀ j, List (Δ j)) (h : tm.step a = some b) :
    TM2.step (program tm returnTo driver) (configuration returnTo a driverState driverStacks) =
      some (configuration returnTo b driverState driverStacks) := by
  rcases a with ⟨label, state, inner⟩
  cases label with
  | none => simp at h
  | some label =>
    simp at h
    have hb := Option.some.inj h
    subst b
    exact congrArg some (stepAux_embed returnTo (tm.m label) state inner driverState driverStacks)

private theorem iterate_embed (tm : FinTM2) {J L τ : Type} [DecidableEq J] {Δ : J → Type}
    (returnTo : L) (driver : L → Statement tm Δ L τ) (driverState : τ)
    (driverStacks : ∀ j, List (Δ j)) (n : ℕ) {a b : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some a) = some b) :
    (flip bind (TM2.step (program tm returnTo driver)))^[n]
      (some (configuration returnTo a driverState driverStacks)) =
        some (configuration returnTo b driverState driverStacks) := by
  induction n generalizing b with
  | zero =>
    have hab : a = b := Option.some.inj h
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hMid : (flip bind tm.step)^[n] (some a) with
    | none =>
      rw [hMid] at h
      contradiction
    | some mid =>
      rw [hMid] at h
      change tm.step mid = some b at h
      rw [ih hMid]
      exact step_embed tm returnTo driver driverState driverStacks h

/-- Lift an exact timed callee run ending at any specified configuration. The driver
state and tapes remain available when the caller resumes from that configuration. -/
def reachInTime (tm : FinTM2) {J L τ : Type} [DecidableEq J] {Δ : J → Type}
    (returnTo : L) (driver : L → Statement tm Δ L τ) (driverState : τ)
    (driverStacks : ∀ j, List (Δ j)) (input output : tm.Cfg)
    {time : ℕ} (run : EvalsToInTime tm.step input (some output) time) :
    EvalsToInTime (TM2.step (program tm returnTo driver))
      (configuration returnTo input driverState driverStacks)
      (some (configuration returnTo output driverState driverStacks)) time :=
  ⟨⟨run.steps, iterate_embed tm returnTo driver driverState driverStacks _ run.evals_in_steps⟩,
    run.steps_le_m⟩

/-- Inlining an actual TM2 call into a driver preserves its input, output and step bound,
with all driver stacks and local state unchanged. -/
def callInTime (tm : FinTM2) {J L τ : Type} [DecidableEq J] {Δ : J → Type}
    (returnTo : L) (driver : L → Statement tm Δ L τ) (driverState : τ)
    (driverStacks : ∀ j, List (Δ j)) (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁))
    {time : ℕ} (run : TM2OutputsInTime tm input (some output) time) :
    EvalsToInTime (TM2.step (program tm returnTo driver))
      (configuration returnTo (initList tm input) driverState driverStacks)
      (some (configuration returnTo (haltList tm output) driverState driverStacks)) time :=
  ⟨⟨run.steps, iterate_embed tm returnTo driver driverState driverStacks _ run.evals_in_steps⟩,
    run.steps_le_m⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPCallMachine
