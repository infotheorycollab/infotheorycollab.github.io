import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinComputedFieldHeight

/-! # Prepare workspaces using the height physically computed after the header -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open LPFieldProducer

variable {k l : ℕ} {R : Type}

structure ComputedSetupLayout (k l : ℕ) (R : Type) where
  core : Register k l ↪ R
  height : HeightLayout R
  heightWrites_outside_core : ∀ r ∈ fieldHeightWrites height, r ∉ Set.range core

private theorem heightWord_outside_core (L : ComputedSetupLayout k l R) :
    heightWord L.height ∉ Set.range L.core :=
  L.heightWrites_outside_core _ (by simp [fieldHeightWrites, BernsteinAffineHeight.destinations])

variable [DecidableEq R]

structure SetupConstants (L : ComputedSetupLayout k l R) (s : RegisterState R) : Prop where
  zero : s.bank (persistent L.core .zero) = 0
  one : s.bank (persistent L.core .one) = 1
  two : s.bank (persistent L.core .two) = 2

def computedSetupResult (L : ComputedSetupLayout k l R) (terminalSteps extraSteps columnSteps : ℕ)
    (s : RegisterState R) : RegisterState R :=
  setupResult L.core (heightWord L.height) columnSteps
    (fieldHeightResult L.height k l terminalSteps extraSteps columnSteps s)

private theorem setup_loaded {L : ComputedSetupLayout k l R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L.height s B n N J) (constants : SetupConstants L s)
    (terminalSteps extraSteps columnSteps : ℕ) :
    SetupInputs L.core (heightWord L.height) (fieldHeightResult L.height k l terminalSteps extraSteps columnSteps s)
      (computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J)) := by
  have keep (p : Persistent) :
      (fieldHeightResult L.height k l terminalSteps extraSteps columnSteps s).bank (persistent L.core p) =
        s.bank (persistent L.core p) :=
    fieldHeight_preserves L.height k l terminalSteps extraSteps columnSteps s (fun hm => L.heightWrites_outside_core _ hm ⟨_, rfl⟩)
  exact ⟨fieldHeight_exact h _ _ _ _ _, outside_core_outside_setup L.core (heightWord_outside_core L),
    (keep _).trans constants.zero, (keep _).trans constants.one, (keep _).trans constants.two⟩

theorem computedSetup_fits {L : ComputedSetupLayout k l R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L.height s B n N J) (constants : SetupConstants L s)
    (terminalSteps extraSteps columnSteps : ℕ)
    (fit : BankFits (listHeight extraSteps (beforeHeightWidth k l terminalSteps B (n + N + J))) s) :
    BankFits (computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J))
      (computedSetupResult L terminalSteps extraSteps columnSteps s) :=
  setup_fits (setup_loaded h constants terminalSteps extraSteps columnSteps) columnSteps
    (minimumSetupHeight_le_computed ..) (fieldHeight_fits h _ _ _ _ _ fit)

theorem computedSetup_workspace_words {L : ComputedSetupLayout k l R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L.height s B n N J) (constants : SetupConstants L s)
    (terminalSteps extraSteps columnSteps : ℕ) (w : Workspace) :
    let H := computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J)
    WorkspaceWords L.core w (computedSetupResult L terminalSteps extraSteps columnSteps s)
      (evaluateWidth (widthStages columnSteps w) H) :=
  setup_workspace_words (setup_loaded h constants terminalSteps extraSteps columnSteps) columnSteps w

theorem computedSetup_validation {L : ComputedSetupLayout k l R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L.height s B n N J) (constants : SetupConstants L s)
    (terminalSteps extraSteps columnSteps : ℕ) :
    let t := computedSetupResult L terminalSteps extraSteps columnSteps s
    t.bank (persistent L.core .validationZero) = 0 ∧ t.bank (persistent L.core .validationOne) = 1 ∧
      t.bank (persistent L.core .validationTwo) = 2 :=
  setup_validation (setup_loaded h constants terminalSteps extraSteps columnSteps) columnSteps

theorem computedSetup_preserves (L : ComputedSetupLayout k l R) (terminalSteps extraSteps columnSteps : ℕ)
    (s : RegisterState R) {r : R} (hr : r ∉ fieldHeightWrites L.height) (hs : r ∉ setupWrites L.core) :
    (computedSetupResult L terminalSteps extraSteps columnSteps s).bank r = s.bank r :=
  (setup_preserves _ _ _ _ _ hs).trans (fieldHeight_preserves L.height k l terminalSteps extraSteps columnSteps s hr)

theorem computedSetup_height_word {L : ComputedSetupLayout k l R} {s : RegisterState R} {B n N J : ℕ}
    (h : FieldHeightWords L.height s B n N J) (terminalSteps extraSteps columnSteps : ℕ) :
    (computedSetupResult L terminalSteps extraSteps columnSteps s).bank (heightWord L.height) =
      (computedFieldHeight k l terminalSteps extraSteps columnSteps B (n + N + J) : ℚ) :=
  (setup_preserves _ _ _ _ _ (outside_core_outside_setup L.core (heightWord_outside_core L))).trans
    (fieldHeight_exact h _ _ _ _ _)

variable [Fintype R]

def computedSetupRoutine (solver : KhachiyanBinarySolver) (L : ComputedSetupLayout k l R)
    (terminalSteps extraSteps columnSteps : ℕ) : Routine (Alphabet solver R) :=
  (fieldHeightRoutine solver L.height k l terminalSteps extraSteps columnSteps).followedBy
    (setupRoutine solver L.core (heightWord L.height) columnSteps)

def computedSetupTime (solver : KhachiyanBinarySolver) (L : ComputedSetupLayout k l R)
    (terminalSteps extraSteps columnSteps B S : ℕ) : ℕ :=
  let C := listHeight extraSteps (beforeHeightWidth k l terminalSteps B S)
  let H := computedFieldHeight k l terminalSteps extraSteps columnSteps B S
  fieldHeightTime solver k l terminalSteps extraSteps columnSteps C +
    setupTime solver L.core (heightWord L.height) columnSteps H

def computedSetupInTime (solver : KhachiyanBinarySolver) {L : ComputedSetupLayout k l R}
    {s : RegisterState R} {B n N J : ℕ} (h : FieldHeightWords L.height s B n N J)
    (terminalSteps extraSteps columnSteps : ℕ)
    (fit : BankFits (listHeight extraSteps (beforeHeightWidth k l terminalSteps B (n + N + J))) s) :
    (computedSetupRoutine solver L terminalSteps extraSteps columnSteps).Runs (memory solver s)
      (memory solver (computedSetupResult L terminalSteps extraSteps columnSteps s))
      (computedSetupTime solver L terminalSteps extraSteps columnSteps B (n + N + J)) :=
  Routine.followedByInTime _ _ (fieldHeightInTime solver L.height s _ _ _ _ _ fit)
    (setupInTime solver L.core _ columnSteps _ (fieldHeight_fits h _ _ _ _ _ fit))

def computedSetupStreamInTime (solver : KhachiyanBinarySolver) {L : ComputedSetupLayout k l R}
    {s : RegisterState R} {B n N J : ℕ} (h : FieldHeightWords L.height s B n N J)
    (reversed : List Bool) (terminalSteps extraSteps columnSteps : ℕ)
    (fit : BankFits (listHeight extraSteps (beforeHeightWidth k l terminalSteps B (n + N + J))) s) :
    (withStream solver (computedSetupRoutine solver L terminalSteps extraSteps columnSteps)).Runs (store solver s reversed)
      (store solver (computedSetupResult L terminalSteps extraSteps columnSteps s) reversed)
      (computedSetupTime solver L terminalSteps extraSteps columnSteps B (n + N + J)) :=
  withStreamInTime solver _ _ _ _ (computedSetupInTime solver h terminalSteps extraSteps columnSteps fit)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
