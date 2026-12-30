import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSharedTapeComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveExecution

/-! # Fixed finite control for sequences of rational register instructions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open StateTransition Turing TimedTransducer

/-- The operands are read from the old bank, and only the named destination is replaced. -/
structure Instruction (R : Type) where
  op : AtanhOperation
  left : R
  right : R
  destination : R

def Instruction.execute {R : Type} [DecidableEq R] (i : Instruction R) (bank : R → ℚ) : R → ℚ :=
  Function.update bank i.destination (i.op.eval (bank i.left) (bank i.right))

@[simp] theorem Instruction.execute_destination {R : Type} [DecidableEq R] (i : Instruction R)
    (bank : R → ℚ) :
    i.execute bank i.destination = i.op.eval (bank i.left) (bank i.right) := by
  simp [Instruction.execute]

theorem Instruction.execute_other {R : Type} [DecidableEq R] (i : Instruction R)
    (bank : R → ℚ) {r : R} (hr : r ≠ i.destination) : i.execute bank r = bank r :=
  Function.update_of_ne hr _ _

/-- A routine uses the specified shared tapes and its own finite local state. -/
structure Routine {K : Type} (Γ : K → Type) where
  Label : Type
  State : Type
  [labelFinite : Fintype Label]
  [stateFinite : Fintype State]
  entry : Label
  initialState : State
  finalState : State
  code : Label → TM2.Stmt Γ Label State

attribute [instance] Routine.labelFinite Routine.stateFinite

namespace Routine

variable {K : Type} {Γ : K → Type}

abbrev Config (r : Routine Γ) := TM2.Cfg Γ r.Label r.State

def initial (r : Routine Γ) (storage : ∀ k, List (Γ k)) : r.Config :=
  ⟨some r.entry, r.initialState, storage⟩

def final (r : Routine Γ) (storage : ∀ k, List (Γ k)) : r.Config :=
  ⟨none, r.finalState, storage⟩

abbrev Runs [DecidableEq K] (r : Routine Γ) (start finish : ∀ k, List (Γ k)) (time : ℕ) :=
  EvalsToInTime (TM2.step r.code) (r.initial start) (some (r.final finish)) time

/-- Present a shared-tape routine as a finite stack machine. -/
def machine [DecidableEq K] [Fintype K] (r : Routine Γ) (input output : K) [Fintype (Γ input)] :
    FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := Γ
  Λ := r.Label
  main := r.entry
  σ := r.State
  initialState := r.initialState
  m := r.code

def idle (Γ : K → Type) : Routine Γ where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := .halt

def idleInTime [DecidableEq K] (storage : ∀ k, List (Γ k)) : (idle Γ).Runs storage storage 1 :=
  oneStep rfl

/-- Transfer control on halt while leaving the register tapes shared. -/
def followedBy (a b : Routine Γ) : Routine Γ where
  Label := a.Label ⊕ b.Label
  State := a.State × b.State
  entry := .inl a.entry
  initialState := (a.initialState, b.initialState)
  finalState := (a.finalState, b.finalState)
  code := SharedTapeCall.program a.code b.code (some b.entry) none

def followedByInTime [DecidableEq K] (a b : Routine Γ)
    {start middle finish : ∀ k, List (Γ k)} {m n : ℕ}
    (ha : a.Runs start middle m) (hb : b.Runs middle finish n) :
    (a.followedBy b).Runs start finish (m + n) :=
  SharedTapeCall.thenSharedInTime a.code b.code b.entry none b.initialState rfl ha hb

/-- Compile the fixed instruction list to one finite control with shared tapes. -/
def sequence {α : Type} (compile : α → Routine Γ) : List α → Routine Γ
  | [] => idle Γ
  | instruction :: tail => (compile instruction).followedBy (sequence compile tail)

/-- The number of transitions charges each instruction on its actual incoming store. -/
def sequenceCost {α M : Type} (update : α → M → M) (cost : α → M → ℕ) : List α → M → ℕ
  | [], _ => 1
  | instruction :: tail, storage => cost instruction storage + sequenceCost update cost tail (update instruction storage)

/-- Each instruction's hypotheses hold at its actual incoming register values. -/
def validTrace {α M : Type} (update : α → M → M) (valid : α → M → Prop) : List α → M → Prop
  | [], _ => True
  | instruction :: tail, storage => valid instruction storage ∧ validTrace update valid tail (update instruction storage)

/-- Link a finite list of exact instruction runs; intermediate banks are the next input tapes. -/
def sequenceInTime {α M : Type} [DecidableEq K] (compile : α → Routine Γ) (load : M → ∀ k, List (Γ k))
    (update : α → M → M) (cost : α → M → ℕ) (valid : α → M → Prop)
    (run : ∀ i state, valid i state → (compile i).Runs (load state) (load (update i state)) (cost i state))
    (code : List α) (storage : M) (h : validTrace update valid code storage) :
    (sequence compile code).Runs (load storage) (load (code.foldl (fun s i => update i s) storage))
      (sequenceCost update cost code storage) := by
  induction code generalizing storage with
  | nil => exact idleInTime (load storage)
  | cons i tail ih =>
    exact followedByInTime _ _ (run i storage h.1) (ih (update i storage) h.2)

theorem sequenceCost_le {α M : Type} (update : α → M → M) (cost : α → M → ℕ)
    (valid : α → M → Prop) (bound : ℕ) (stepBound : ∀ i state, valid i state → cost i state ≤ bound)
    (code : List α) (storage : M) (h : validTrace update valid code storage) :
    sequenceCost update cost code storage ≤ code.length * bound + 1 := by
  induction code generalizing storage with
  | nil => simp [sequenceCost]
  | cons i tail ih =>
    have hs := stepBound i storage h.1
    have ht := ih (update i storage) h.2
    simp only [sequenceCost, List.length_cons, Nat.succ_mul]
    omega

end Routine

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
