import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Reindex a timed routine into a shared typed tape layout -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeLayout

open StateTransition Turing TimedTransducer

/-- A routine accesses selected shared tape positions with equivalent alphabets. -/
structure Mapping {K J : Type} (Γ : K → Type) (Δ : J → Type) where
  index : K → J
  alphabet : (k : K) → Γ k ≃ Δ (index k)

/-- Relocate tape positions while preserving local states and labels. -/
def statement {K J L σ : Type} {Γ : K → Type} {Δ : J → Type} (m : Mapping Γ Δ) :
    TM2.Stmt Γ L σ → TM2.Stmt Δ L σ
  | .push k f body => .push (m.index k) (m.alphabet k ∘ f) (statement m body)
  | .peek k f body => .peek (m.index k)
      (fun s b => f s (b.map (m.alphabet k).symm)) (statement m body)
  | .pop k f body => .pop (m.index k)
      (fun s b => f s (b.map (m.alphabet k).symm)) (statement m body)
  | .load f body => .load f (statement m body)
  | .branch f yes no => .branch f (statement m yes) (statement m no)
  | .goto f => .goto f
  | .halt => .halt

/-- Embed just the tapes of a concrete machine configuration. -/
def configuration {K J L σ : Type} {Γ : K → Type} {Δ : J → Type}
    (place : ((k : K) → List (Γ k)) → (j : J) → List (Δ j)) (c : TM2.Cfg Γ L σ) :
    TM2.Cfg Δ L σ :=
  ⟨c.l, c.var, place c.stk⟩

private theorem head_decodes {A B : Type} (equivalence : A ≃ B) (bits : List A) :
    ((bits.map equivalence).head?).map equivalence.symm = bits.head? := by
  cases bits <;> simp

private theorem stepAux_statement {K J L σ : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (m : Mapping Γ Δ)
    (place : ((k : K) → List (Γ k)) → (j : J) → List (Δ j))
    (read : ∀ t k, place t (m.index k) = (t k).map (m.alphabet k))
    (write : ∀ t k (w : List (Γ k)), place (Function.update t k w) =
      Function.update (place t) (m.index k) (w.map (m.alphabet k)))
    (code : TM2.Stmt Γ L σ) (s : σ) (t : (k : K) → List (Γ k)) :
    TM2.stepAux (statement m code) s (place t) =
      configuration place (TM2.stepAux code s t) := by
  induction code generalizing s t with
  | push k f body ih =>
    simpa only [statement, TM2.stepAux.eq_1, Function.comp_apply, read, write, List.map_cons] using
      (ih s (Function.update t k (f s :: t k)))
  | peek k f body ih =>
    simpa only [statement, TM2.stepAux.eq_2, read, head_decodes] using (ih (f s (t k).head?) t)
  | pop k f body ih =>
    simpa only [statement, TM2.stepAux.eq_3, read, head_decodes, List.map_tail, write] using
      (ih (f s (t k).head?) (Function.update t k (t k).tail))
  | load f body ih => exact ih (f s) t
  | branch f yes no ihYes ihNo => cases h : f s <;> simp [statement, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

private theorem step_moves {K J L σ : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (m : Mapping Γ Δ)
    (place : ((k : K) → List (Γ k)) → (j : J) → List (Δ j))
    (read : ∀ t k, place t (m.index k) = (t k).map (m.alphabet k))
    (write : ∀ t k (w : List (Γ k)), place (Function.update t k w) =
      Function.update (place t) (m.index k) (w.map (m.alphabet k)))
    (program : L → TM2.Stmt Γ L σ) {a b : TM2.Cfg Γ L σ}
    (h : TM2.step program a = some b) :
    TM2.step (statement m ∘ program) (configuration place a) =
      some (configuration place b) := by
  obtain ⟨phase, state, tapes⟩ := a
  cases phase with
  | none => simp at h
  | some l =>
    have hb : TM2.stepAux (program l) state tapes = b := Option.some.inj h
    subst b
    exact congrArg some (stepAux_statement m place read write (program l) state tapes)

/-- Relocating a timed routine preserves its exact step bound. The read and write
equalities certify how the selected tapes are embedded in the shared tapes. -/
def moveRun {K J L σ : Type} [DecidableEq K] [DecidableEq J]
    {Γ : K → Type} {Δ : J → Type} (m : Mapping Γ Δ)
    (place : ((k : K) → List (Γ k)) → (j : J) → List (Δ j))
    (read : ∀ t k, place t (m.index k) = (t k).map (m.alphabet k))
    (write : ∀ t k (w : List (Γ k)), place (Function.update t k w) =
      Function.update (place t) (m.index k) (w.map (m.alphabet k)))
    (program : L → TM2.Stmt Γ L σ) {a b : TM2.Cfg Γ L σ} {time : ℕ}
    (run : EvalsToInTime (TM2.step program) a (some b) time) :
    EvalsToInTime (TM2.step (statement m ∘ program)) (configuration place a)
      (some (configuration place b)) time :=
  transportRun (configuration place) (step_moves m place read write program) run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeLayout
