import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Typed wiring for a shared-tape routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RoutineTapeEmbedding

open StateTransition Turing TimedTransducer RationalRegisters

/-- An injective wiring preserves independent tapes and their alphabet encodings. -/
structure Layout {K J : Type} (small : K → Type) (large : J → Type) where
  tape : K ↪ J
  alphabet : ∀ k, large (tape k) ≃ small k

variable {K J L σ : Type} {Γ : K → Type} {Δ : J → Type}

def statement (w : Layout Γ Δ) : TM2.Stmt Γ L σ → TM2.Stmt Δ L σ
  | .push k f next => .push (w.tape k) (fun s => (w.alphabet k).symm (f s)) (statement w next)
  | .peek k f next => .peek (w.tape k) (fun s v => f s (v.map (w.alphabet k))) (statement w next)
  | .pop k f next => .pop (w.tape k) (fun s v => f s (v.map (w.alphabet k))) (statement w next)
  | .load f next => .load f (statement w next)
  | .branch f yes no => .branch f (statement w yes) (statement w no)
  | .goto f => .goto f
  | .halt => .halt

/-- Install the selected tapes and retain all other ambient tapes. -/
noncomputable def tapes (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k))
    (j : J) : List (Δ j) := by
  classical
  exact if h : ∃ k, w.tape k = j then
    cast (congrArg (fun j => List (Δ j)) (Classical.choose_spec h))
      ((selected (Classical.choose h)).map (w.alphabet (Classical.choose h)).symm)
  else base j

@[simp] theorem tapes_at (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k)) (k : K) :
    tapes w base selected (w.tape k) = (selected k).map (w.alphabet k).symm := by
  classical
  let hk : ∃ i, w.tape i = w.tape k := ⟨k, rfl⟩
  unfold tapes
  rw [dite_eq_left hk]
  have hCast (i : K) (h : w.tape i = w.tape k) :
      cast (congrArg (fun j => List (Δ j)) h) ((selected i).map (w.alphabet i).symm) =
        (selected k).map (w.alphabet k).symm := by
    have hi := w.tape.injective h
    subst i
    rfl
  exact hCast (Classical.choose hk) (Classical.choose_spec hk)

theorem tapes_other (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k))
    {j : J} (h : ¬ ∃ k, w.tape k = j) : tapes w base selected j = base j := by
  classical
  unfold tapes
  exact dite_eq_right h

theorem tapes_eq_of_compatible (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k))
    (h : ∀ k, base (w.tape k) = (selected k).map (w.alphabet k).symm) :
    tapes w base selected = base := by
  funext j
  by_cases hj : ∃ k, w.tape k = j
  · obtain ⟨k, rfl⟩ := hj
    exact (tapes_at w base selected k).trans (h k).symm
  · exact tapes_other w base selected hj

variable [DecidableEq K] [DecidableEq J]

private theorem update_tapes (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k))
    (k : K) (v : List (Γ k)) :
    Function.update (tapes w base selected) (w.tape k) (v.map (w.alphabet k).symm) =
      tapes w base (Function.update selected k v) := by
  funext j
  by_cases hj : ∃ i, w.tape i = j
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i = k
    · subst i
      rw [Function.update_self, tapes_at, Function.update_self]
    · rw [Function.update_of_ne (fun e => hi (w.tape.injective e)), tapes_at, tapes_at,
        Function.update_of_ne hi]
  · rw [Function.update_of_ne (fun e => hj ⟨k, e.symm⟩), tapes_other w _ _ hj, tapes_other w _ _ hj]

omit [DecidableEq K] [DecidableEq J] in
private theorem head_tapes (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (selected : ∀ k, List (Γ k)) (k : K) :
    ((tapes w base selected (w.tape k)).head?).map (w.alphabet k) = (selected k).head? := by
  simp [tapes_at, List.head?_map, Option.map_map, Function.comp_def]

/-- Interpret a small endpoint while maintaining the untouched ambient tapes. -/
noncomputable def configuration (w : Layout Γ Δ) (base : ∀ j, List (Δ j)) (cfg : TM2.Cfg Γ L σ) :
    TM2.Cfg Δ L σ :=
  ⟨cfg.l, cfg.var, tapes w base cfg.stk⟩

private theorem stepAux_statement (w : Layout Γ Δ) (base : ∀ j, List (Δ j))
    (code : TM2.Stmt Γ L σ) (s : σ) (ts : ∀ k, List (Γ k)) :
    TM2.stepAux (statement w code) s (tapes w base ts) =
      configuration w base (TM2.stepAux code s ts) := by
  induction code generalizing s ts with
  | push k f next ih =>
    simp only [statement, TM2.stepAux.eq_1, tapes_at, ← List.map_cons, update_tapes, ih]
  | peek k f next ih =>
    simp only [statement, TM2.stepAux.eq_2, head_tapes, ih]
  | pop k f next ih =>
    change TM2.stepAux (statement w next) (f s (((tapes w base ts) (w.tape k)).head?.map (w.alphabet k)))
        (Function.update (tapes w base ts) (w.tape k) ((tapes w base ts) (w.tape k)).tail) =
      configuration w base (TM2.stepAux next (f s (ts k).head?) (Function.update ts k (ts k).tail))
    have hTail : ((ts k).map (w.alphabet k).symm).tail = ((ts k).tail).map (w.alphabet k).symm := by
      cases ts k <;> rfl
    rw [head_tapes, tapes_at, hTail, update_tapes]
    exact ih _ _
  | load f next ih => exact ih _ _
  | branch f yes no ihYes ihNo =>
    cases h : f s <;> simp [statement, TM2.stepAux, h, ihYes, ihNo]
  | goto f => rfl
  | halt => rfl

private theorem step_statement (w : Layout Γ Δ) (base : ∀ j, List (Δ j))
    (code : L → TM2.Stmt Γ L σ) {a b : TM2.Cfg Γ L σ} (h : TM2.step code a = some b) :
    TM2.step (statement w ∘ code) (configuration w base a) = some (configuration w base b) := by
  rcases a with ⟨label, state, ts⟩
  cases label with
  | none => simp at h
  | some label =>
    have hb : TM2.stepAux (code label) state ts = b := Option.some.inj h
    subst b
    exact congrArg some (stepAux_statement w base (code label) state ts)

/-- Compile a routine to the chosen physical tapes. -/
def routine (w : Layout Γ Δ) (r : Routine Γ) : Routine Δ where
  Label := r.Label
  State := r.State
  entry := r.entry
  initialState := r.initialState
  finalState := r.finalState
  code := statement w ∘ r.code

/-- The wiring introduces no transitions and leaves every unwired tape unchanged. -/
noncomputable def inTime (w : Layout Γ Δ) (r : Routine Γ) (base : ∀ j, List (Δ j))
    {start finish : ∀ k, List (Γ k)} {time : ℕ} (run : r.Runs start finish time) :
    (routine w r).Runs (tapes w base start) (tapes w base finish) time :=
  transportRun (configuration w base) (fun h => step_statement w base r.code h) run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RoutineTapeEmbedding
