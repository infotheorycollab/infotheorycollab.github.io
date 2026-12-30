import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterLayout

/-! # Compose rational routines through one ambient bank of canonical fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

variable {R S : Type}

/-- Reuse the solver tapes and scratch, renaming only the data fields of a routine. -/
def registerWiring (solver : KhachiyanBinarySolver) (register : R ↪ S) :
    RoutineTapeEmbedding.Layout (Alphabet solver R) (Alphabet solver S) where
  tape := (Function.Embedding.refl (ArithmeticStack solver)).sumMap
    (register.sumMap (Function.Embedding.refl Unit))
  alphabet
    | .inl t => Equiv.refl (ArithmeticAlphabet solver t)
    | .inr _ => Equiv.refl Bool

/-- A subroutine changes its designated data fields and leaves the rest of the bank available. -/
noncomputable def installed (register : R ↪ S) (base : S → ℚ) (selected : RegisterState R) :
    RegisterState S :=
  ⟨Function.extend register selected.bank base, selected.held⟩

@[simp] theorem installed_at (register : R ↪ S) (base : S → ℚ) (selected : RegisterState R) (r : R) :
    (installed register base selected).bank (register r) = selected.bank r :=
  register.injective.extend_apply _ _ r

@[simp] theorem installed_other (register : R ↪ S) (base : S → ℚ) (selected : RegisterState R)
    {s : S} (h : ¬ ∃ r, register r = s) : (installed register base selected).bank s = base s :=
  Function.extend_apply' _ _ _ h

private theorem memory_installed (solver : KhachiyanBinarySolver) (register : R ↪ S) (base : RegisterState S)
    (selected : RegisterState R) :
    RoutineTapeEmbedding.tapes (registerWiring solver register) (memory solver base) (memory solver selected) =
      memory solver (installed register base.bank selected) := by
  funext k
  by_cases h : ∃ j, (registerWiring solver register).tape j = k
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    rcases j with t | (r | u)
    · change (arithmeticStorage solver selected.held [] t).map id = arithmeticStorage solver selected.held [] t
      rw [List.map_id]
    · change (encodeRational (selected.bank r)).map id = encodeRational ((installed register base.bank selected).bank (register r))
      rw [List.map_id, installed_at]
    · cases u
      rfl
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ h]
    rcases k with t | (s | u)
    · exact (h ⟨Sum.inl t, rfl⟩).elim
    · have hs : ¬ ∃ r, register r = s := by
        rintro ⟨r, rfl⟩
        exact h ⟨Sum.inr (Sum.inl r), rfl⟩
      rw [memory_slot, memory_slot, installed_other register base.bank selected hs]
    · exact (h ⟨Sum.inr (Sum.inr u), rfl⟩).elim

/-- When the selected fields already agree with the ambient bank, activation
requires no data movement. -/
theorem installed_compatible (register : R ↪ S) (base : RegisterState S) (selected : RegisterState R)
    (bank : ∀ r, base.bank (register r) = selected.bank r) (held : selected.held = base.held) :
    installed register base.bank selected = base := by
  cases base with
  | mk ambient saved =>
    change RegisterState.mk _ _ = RegisterState.mk _ _
    rw [RegisterState.mk.injEq]
    constructor
    · funext s
      by_cases h : ∃ r, register r = s
      · obtain ⟨r, rfl⟩ := h
        exact (installed_at register ambient selected r).trans (bank r).symm
      · exact installed_other register ambient selected h
    · exact held

/-- Wiring an actual machine run into an ambient bank adds no transitions. -/
noncomputable def registerRunInTime [DecidableEq R] [DecidableEq S] (solver : KhachiyanBinarySolver) (register : R ↪ S)
    (routine : Routine (Alphabet solver R)) (base : RegisterState S) {start finish : RegisterState R}
    {time : ℕ} (run : routine.Runs (memory solver start) (memory solver finish) time) :
    (RoutineTapeEmbedding.routine (registerWiring solver register) routine).Runs
      (memory solver (installed register base.bank start)) (memory solver (installed register base.bank finish)) time := by
  have h := RoutineTapeEmbedding.inTime (registerWiring solver register) routine (memory solver base) run
  rwa [memory_installed, memory_installed] at h

/-- Use the current ambient store as the actual machine input when each wired
register contains its required canonical value. -/
noncomputable def registerRunFromInTime [DecidableEq R] [DecidableEq S] (solver : KhachiyanBinarySolver) (register : R ↪ S)
    (routine : Routine (Alphabet solver R)) (base : RegisterState S) {start finish : RegisterState R}
    {time : ℕ} (run : routine.Runs (memory solver start) (memory solver finish) time)
    (bank : ∀ r, base.bank (register r) = start.bank r) (held : start.held = base.held) :
    (RoutineTapeEmbedding.routine (registerWiring solver register) routine).Runs
      (memory solver base) (memory solver (installed register base.bank finish)) time := by
  have h := registerRunInTime solver register routine base run
  rwa [installed_compatible register base start bank held] at h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
