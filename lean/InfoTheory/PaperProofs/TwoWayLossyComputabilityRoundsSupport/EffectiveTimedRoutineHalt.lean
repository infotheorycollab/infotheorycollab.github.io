import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCleanup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTM2OutputBound

/-! # Standard clean halting configurations for a timed shared-tape routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedRoutineHalt

open Turing StateTransition TimedTransducer RationalRegisters

variable {K : Type} {Γ : K → Type}

private def normalizeCode (r : Routine Γ) :
    Unit ⊕ r.Label → TM2.Stmt Γ (Unit ⊕ r.Label) r.State
  | .inl _ => .load (fun _ => r.initialState) (.goto fun _ => .inr r.entry)
  | .inr l => SharedTapeCall.liftStatement id (fun _ s => s) Sum.inr none (r.code l)

/-- A fixed boot step initializes the body. The outer initial and final local
states coincide, as required by the standard machine input and output configurations. -/
def normalize (r : Routine Γ) : Routine Γ where
  Label := Unit ⊕ r.Label
  State := r.State
  entry := .inl ()
  initialState := r.finalState
  finalState := r.finalState
  code := normalizeCode r

variable [DecidableEq K]

def normalizeInTime (r : Routine Γ) {start finish : ∀ t, List (Γ t)} {time : ℕ}
    (run : r.Runs start finish time) : (normalize r).Runs start finish (1 + time) := by
  have body := SharedTapeCall.liftInTime id (fun _ s => s) Sum.inr none id (fun _ => rfl)
    (fun _ _ => rfl) r.code (normalizeCode r) (fun _ => rfl) run
  have boot : TM2.step (normalizeCode r) ((normalize r).initial start) =
      some (SharedTapeCall.embedConfig Sum.inr none id (r.initial start)) := rfl
  exact thenRun (oneStep boot) body

def clearRoutine (keys : List K) : Routine Γ where
  Label := ReducerCleanup.Label keys.length
  State := Bool
  entry := ⟨0, Nat.zero_lt_succ _⟩
  initialState := false
  finalState := false
  code := ReducerCleanup.program keys

def clearInTime (keys : List K) (start : ∀ t, List (Γ t)) {B : ℕ}
    (width : ∀ t ∈ keys, (start t).length ≤ B) :
    (clearRoutine keys).Runs start (ReducerCleanup.clearTapes keys start) (keys.length * (B + 1) + 1) :=
  ReducerCleanup.clearInTime keys start B width

variable [Fintype K]

/-- A static finite list of all tapes that are scratch at the final output. -/
noncomputable def keys (output : K) : List K := (Finset.univ.erase output).toList

@[simp] theorem mem_keys {output t : K} : t ∈ keys output ↔ t ≠ output := by
  simp [keys]

theorem keys_length_le (output : K) : (keys output).length ≤ Fintype.card K := by
  simpa only [keys, Finset.length_toList, Finset.card_univ] using
    (Finset.card_le_card (Finset.erase_subset output (Finset.univ : Finset K)))

def stackCap (r : Routine Γ) (input output : K) [Fintype (Γ input)] (length time : ℕ) : ℕ :=
  length + time * tm2PushBound (r.machine input output)

theorem stackCap_le (r : Routine Γ) (input output : K) [Fintype (Γ input)]
    {start finish : ∀ t, List (Γ t)} {length time : ℕ}
    (run : r.Runs start finish time) (inputWidth : ∀ t, (start t).length ≤ length) (t : K) :
    (finish t).length ≤ stackCap r input output length time := by
  let m := r.machine input output
  have body : EvalsToInTime m.step (r.initial start) (some (r.final finish)) time := run
  exact (tm2_stack_length_le_of_time m body t).trans (Nat.add_le_add_right (inputWidth t) _)

/-- The body may retain arbitrary work tapes. They are erased before halting. -/
noncomputable def closedRoutine (r : Routine Γ) (output : K) : Routine Γ :=
  normalize (r.followedBy (clearRoutine (keys output)))

noncomputable def machine (r : Routine Γ) (input output : K) [Fintype (Γ input)] : FinTM2 :=
  (closedRoutine r output).machine input output

noncomputable def time (r : Routine Γ) (input output : K) [Fintype (Γ input)]
    (length bodyTime : ℕ) : ℕ :=
  1 + (bodyTime + ((keys output).length * (stackCap r input output length bodyTime + 1) + 1))

/-- A one-input, one-output timed routine has the standard finite-machine
output certificate after normalizing the local state and clearing other tapes. -/
noncomputable def outputsInTime (r : Routine Γ) (input output : K) [Fintype (Γ input)]
    (word : List (Γ input)) (value : List (Γ output))
    {start finish : ∀ t, List (Γ t)} {bodyTime : ℕ}
    (input_eq : start input = word) (blank : ∀ t, t ≠ input → start t = [])
    (value_eq : finish output = value) (run : r.Runs start finish bodyTime) :
    TM2OutputsInTime (machine r input output) word (some value)
      (time r input output word.length bodyTime) := by
  have width (t : K) : (start t).length ≤ word.length := by
    by_cases h : t = input
    · subst t
      simp only [input_eq, le_refl]
    · simp [blank t h]
  have cleared := clearInTime (keys output) finish (fun t _ => stackCap_le r input output run width t)
  have norm := normalizeInTime _ (Routine.followedByInTime _ _ run cleared)
  let m := machine r input output
  have inputMemory : (initList m word).stk = start := by
    erw [TimedTransducer.init_stacks]
    funext t
    change K at t
    by_cases h : t = input
    · subst t
      exact (TimedTransducer.isolatedStack_at m input word).trans input_eq.symm
    · change Function.update (β := fun t => List (Γ t)) (fun _ => []) input word t = start t
      rw [Function.update_of_ne h, blank t h]
  have outputMemory : (haltList m value).stk = ReducerCleanup.clearTapes (keys output) finish := by
    erw [TimedTransducer.halt_stacks]
    funext t
    change K at t
    change Function.update (β := fun t => List (Γ t)) (fun _ => []) output value t = _
    rw [ReducerCleanup.clearTapes_apply]
    by_cases h : t = output
    · subst t
      have ho : output ∉ keys output := by simp
      rw [Function.update_self, ite_eq_right ho]
      exact value_eq.symm
    · rw [Function.update_of_ne h, ite_eq_left (mem_keys.mpr h)]
  change EvalsToInTime m.step (initList m word) (some (haltList m value)) _
  have hStart : initList m word = (closedRoutine r output).initial start :=
    congrArg (fun s => (⟨some m.main, m.initialState, s⟩ : m.Cfg)) inputMemory
  have hFinish : haltList m value =
      (closedRoutine r output).final (ReducerCleanup.clearTapes (keys output) finish) :=
    congrArg (fun s => (⟨none, m.initialState, s⟩ : m.Cfg)) outputMemory
  erw [hStart, hFinish]
  exact norm

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TimedRoutineHalt
