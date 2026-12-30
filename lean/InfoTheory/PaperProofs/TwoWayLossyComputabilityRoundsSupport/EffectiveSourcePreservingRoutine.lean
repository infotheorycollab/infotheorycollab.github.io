import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Continue from a halted source machine with its tapes still accessible -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourcePreservingRoutine

open StateTransition Turing TimedTransducer RationalRegisters

private def driver (a : FinTM2) {J : Type} {Δ : J → Type}
    (r : Routine (LPCallMachine.Alphabet a.Γ Δ)) : r.Label → LPCallMachine.Statement a Δ r.Label r.State :=
  fun label => SharedTapeCall.liftStatement Prod.snd (fun p s => (p.1, s)) Sum.inr none (r.code label)

/-- A first machine followed by a routine with access to both tape families. -/
def machine (a : FinTM2) {J : Type} [DecidableEq J] [Fintype J] {Δ : J → Type}
    (r : Routine (LPCallMachine.Alphabet a.Γ Δ)) (output : J) : FinTM2 :=
  letI := a.kFin
  letI := a.ΛFin
  letI := a.σFin
  letI := a.Γk₀Fin
  { K := a.K ⊕ J
    k₀ := .inl a.k₀
    k₁ := .inr output
    Γ := LPCallMachine.Alphabet a.Γ Δ
    Λ := a.Λ ⊕ r.Label
    main := .inl a.main
    σ := a.σ × r.State
    initialState := (a.initialState, r.initialState)
    m := LPCallMachine.program a r.entry (driver a r) }

private theorem initial_eq (a : FinTM2) {J : Type} [DecidableEq J] [Fintype J] {Δ : J → Type}
    (r : Routine (LPCallMachine.Alphabet a.Γ Δ)) (output : J) (input : List (a.Γ a.k₀)) :
    initList (machine a r output) input = LPCallMachine.configuration r.entry
      (initList a input) r.initialState (fun _ => []) := by
  simp only [machine, LPCallMachine.configuration, initList]
  congr 1
  funext j
  cases j with
  | inl i =>
    by_cases h : i = a.k₀
    · subst i
      simp [LPCallMachine.joinTapes] <;> rfl
    · have hn : (Sum.inl i : a.K ⊕ J) ≠ .inl a.k₀ := fun e => h (Sum.inl.inj e)
      simp only [LPCallMachine.joinTapes, dite_eq_right h]
      exact dite_eq_right hn
  | inr i =>
    have hn : (Sum.inr i : a.K ⊕ J) ≠ .inl a.k₀ := Sum.inr_ne_inl
    simp only [LPCallMachine.joinTapes]
    exact dite_eq_right hn

/-- The continuation's final tapes are the tapes of the composed machine. -/
def endpoint (a : FinTM2) {J : Type} [DecidableEq J] [Fintype J] {Δ : J → Type}
    (r : Routine (LPCallMachine.Alphabet a.Γ Δ)) (output : J) (aFinish : a.Cfg)
    (finish : ∀ i, List (LPCallMachine.Alphabet a.Γ Δ i)) : (machine a r output).Cfg :=
  ⟨none, (aFinish.var, r.finalState), finish⟩

/-- The source endpoint can be used directly by the continuation. Its tape state
is retained without an extra transfer between these two control phases. -/
def inTime (a : FinTM2) {J : Type} [DecidableEq J] [Fintype J] {Δ : J → Type}
    (r : Routine (LPCallMachine.Alphabet a.Γ Δ)) (output : J)
    (input : List (a.Γ a.k₀)) (aFinish : a.Cfg)
    (finish : ∀ i, List (LPCallMachine.Alphabet a.Γ Δ i)) {t₁ t₂ : ℕ}
    (halted : aFinish.l = none)
    (first : EvalsToInTime a.step (initList a input) (some aFinish) t₁)
    (second : r.Runs (LPCallMachine.joinTapes aFinish.stk (fun _ => [])) finish t₂) :
    EvalsToInTime (machine a r output).step (initList (machine a r output) input)
      (some (endpoint a r output aFinish finish)) (t₁ + t₂) := by
  have hA := LPCallMachine.reachInTime a r.entry (driver a r) r.initialState (fun _ => [])
    (initList a input) aFinish first
  have hB := SharedTapeCall.liftInTime Prod.snd (fun p s => (p.1, s)) Sum.inr none
    (fun s => (aFinish.var, s)) (fun _ => rfl) (fun _ _ => rfl)
    r.code (LPCallMachine.program a r.entry (driver a r)) (fun _ => rfl) second
  have hNext : LPCallMachine.configuration r.entry aFinish r.initialState (fun _ => []) =
      SharedTapeCall.embedConfig Sum.inr none (fun s => (aFinish.var, s))
        (r.initial (LPCallMachine.joinTapes aFinish.stk (fun _ => []))) := by
    simp [LPCallMachine.configuration, SharedTapeCall.embedConfig, Routine.initial, halted]
  rw [hNext] at hA
  rw [initial_eq]
  exact thenRun hA hB

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourcePreservingRoutine
