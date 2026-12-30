import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence

/-! # A shared register bank with additional canonical data fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterEmbedding

variable {R S : Type}

/-- Decidable equality for the actual solver and register tape addresses. -/
def stackDecidableEq (solver : KhachiyanBinarySolver) [DecidableEq R] : DecidableEq (Stack solver R) :=
  @instDecidableEqSum (ArithmeticStack solver) (R ⊕ Unit)
    (@instDecidableEqSum (TapeTemplate.Track Bool) (solver.machine.tm.K ⊕ Unit) inferInstance
      (@instDecidableEqSum solver.machine.tm.K Unit solver.machine.tm.kDecidableEq inferInstance))
    (@instDecidableEqSum R Unit inferInstance inferInstance)

private def inclusion : R ↪ R ⊕ S := ⟨Sum.inl, by intro _ _ h; exact Sum.inl.inj h⟩

/-- Extend the bank's data fields while sharing its original operand tapes. -/
def state (s : RegisterState R) (extra : S → ℚ) : RegisterState (R ⊕ S) :=
  ⟨Sum.elim s.bank extra, s.held⟩

private theorem installed_sum (start finish : RegisterState R) (extra : S → ℚ) :
    installed (inclusion (R := R) (S := S)) (state start extra).bank finish = state finish extra := by
  have bank : (installed inclusion (state start extra).bank finish).bank = (state finish extra).bank := by
    funext r
    cases r with
    | inl k => exact installed_at inclusion _ finish k
    | inr s =>
      apply installed_other inclusion _ finish
      rintro ⟨k, h⟩
      cases h
  change RegisterState.mk _ _ = RegisterState.mk _ _
  rw [RegisterState.mk.injEq]
  exact ⟨bank, rfl⟩

/-- Place the routine on the first part of a larger shared bank. -/
def routine (solver : KhachiyanBinarySolver) (base : Routine (Alphabet solver R)) :
    Routine (Alphabet solver (R ⊕ S)) :=
  RoutineTapeEmbedding.routine (registerWiring solver inclusion) base

/-- The original and extended routines take the same number of transitions. -/
noncomputable def inTime [DecidableEq R] [DecidableEq S] (solver : KhachiyanBinarySolver) (extra : S → ℚ)
    (base : Routine (Alphabet solver R)) (input output : RegisterState R) {time : ℕ}
    (run : base.Runs (memory solver input) (memory solver output) time) :
    (routine solver base).Runs (memory solver (state input extra)) (memory solver (state output extra)) time := by
  have lifted := registerRunFromInTime solver (inclusion (R := R) (S := S)) base (state input extra)
    run (fun _ => rfl) rfl
  rwa [installed_sum input output extra] at lifted

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterEmbedding
