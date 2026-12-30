import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerTape
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSharedTapeComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSolverResultTransfer

/-! # Store the reducer visit's exact solver reply as its next accumulator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerVisit

open StateTransition Turing

def accumulatorLayout (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :
    SolverResultTransfer.Layout (visitMachine hasPrevious solver).Γ where
  source := (visitMachine hasPrevious solver).k₁
  destination := .inl (.inl .previous)
  scratch := .inl TapeTemplate.scratchTape
  source_ne_destination := Sum.inr_ne_inl
  source_ne_scratch := Sum.inr_ne_inl
  destination_ne_scratch := fun h => Sum.inl_ne_inr (Sum.inl.inj h)
  sourceAlphabet := solver.machine.outputAlphabet
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

def accumulatorMove (hasPrevious : Bool) (solver : KhachiyanBinarySolver) : FinTM2 :=
  letI := (visitMachine hasPrevious solver).kFin
  SolverResultTransfer.machine (accumulatorLayout hasPrevious solver)

def savedConfiguration (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (accumulatorMove v.previous.isSome solver).Cfg :=
  letI := (visitMachine v.previous.isSome solver).kFin
  SolverResultTransfer.configuration (accumulatorLayout v.previous.isSome solver) none
    (v.visitFinal solver).stk [] (encodeRational v.update) []

def accumulatesProgram (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :
    (visitMachine hasPrevious solver).Λ ⊕ (accumulatorMove hasPrevious solver).Λ →
      TM2.Stmt (visitMachine hasPrevious solver).Γ
        ((visitMachine hasPrevious solver).Λ ⊕ (accumulatorMove hasPrevious solver).Λ)
        ((visitMachine hasPrevious solver).σ × (accumulatorMove hasPrevious solver).σ) :=
  SharedTapeCall.program (visitMachine hasPrevious solver).m (accumulatorMove hasPrevious solver).m
    (some .clear) none

theorem savedConfiguration_value (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (v.savedConfiguration solver).stk (.inl (.inl .previous)) = encodeRational v.update := by
  change SolverResultTransfer.tapes (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk [] (encodeRational v.update) [] (.inl (.inl .previous)) = _
  have h := SolverResultTransfer.tapes_destination (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk [] (encodeRational v.update) []
  change SolverResultTransfer.tapes (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk [] (encodeRational v.update) [] (.inl (.inl .previous)) =
      (encodeRational v.update).map id at h
  rwa [List.map_id] at h

theorem savedConfiguration_field (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (f : RateVisitField) (different : f ≠ .previous) :
    (v.savedConfiguration solver).stk (.inl (.inl f)) = v.encodedFields f := by
  let layout := accumulatorLayout v.previous.isSome solver
  change SolverResultTransfer.tapes layout (v.visitFinal solver).stk [] (encodeRational v.update) []
    (.inl (.inl f)) = _
  rw [SolverResultTransfer.tapes_other layout _ _ _ _
    Sum.inl_ne_inr (fun h => different (Sum.inl.inj (Sum.inl.inj h)))
    (fun h => Sum.inl_ne_inr (Sum.inl.inj h))]
  exact v.visitFinal_field solver f

@[simp] theorem savedConfiguration_output_empty (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (v.savedConfiguration solver).stk (visitMachine v.previous.isSome solver).k₁ = [] := by
  exact SolverResultTransfer.tapes_source (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk [] (encodeRational v.update) []

theorem savedConfiguration_solver_empty (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (k : solver.machine.tm.K) :
    (v.savedConfiguration solver).stk (.inr (.inl k)) = [] := by
  by_cases hk : k = solver.machine.tm.k₁
  · subst k
    exact v.savedConfiguration_output_empty solver
  · let layout := accumulatorLayout v.previous.isSome solver
    change SolverResultTransfer.tapes layout (v.visitFinal solver).stk [] (encodeRational v.update) []
      (.inr (.inl k)) = _
    rw [SolverResultTransfer.tapes_other layout _ _ _ _
      (fun h => hk (Sum.inl.inj (Sum.inr.inj h))) Sum.inr_ne_inl Sum.inr_ne_inl]
    change (haltList solver.machine.tm ((encodeRational v.update).map
      solver.machine.outputAlphabet.symm)).stk k = _
    rw [TimedTransducer.halt_stacks]
    exact Function.update_of_ne hk _ _

private theorem moveStartsOnReply (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    letI := (visitMachine v.previous.isSome solver).kFin
    (SolverResultTransfer.configuration (accumulatorLayout v.previous.isSome solver) (some .clear)
      (v.visitFinal solver).stk (encodeRational v.update) (v.encodedFields .previous) []).stk =
      (v.visitFinal solver).stk := by
  change SolverResultTransfer.tapes (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk (encodeRational v.update) (v.encodedFields .previous) [] =
      (v.visitFinal solver).stk
  have hSource := v.visitFinal_output solver
  have hPrevious := v.visitFinal_field solver .previous
  have hScratch : (v.visitFinal solver).stk (.inl TapeTemplate.scratchTape) = [] := rfl
  unfold SolverResultTransfer.tapes
  change Function.update
    (Function.update (Function.update (v.visitFinal solver).stk (visitMachine v.previous.isSome solver).k₁
      ((encodeRational v.update).map solver.machine.outputAlphabet.symm)) (.inl (.inl .previous))
        ((v.encodedFields .previous).map id)) (.inl TapeTemplate.scratchTape) [] = _
  erw [List.map_id, ← hSource, ← hPrevious, ← hScratch]
  repeat' erw [Function.update_eq_self]

/-- Run the emitter, exact solver, and canonical update on the same physical
register tapes. No decoded rational is needed to transfer the maximum. -/
def visitAndSaveInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver) (B : ℕ)
    (hB : 7 ≤ B) (h : ∀ s, (v.encodedFields s).length ≤ B)
    (hResult : (encodeRational v.update).length ≤ B) :
    EvalsToInTime (TM2.step (accumulatesProgram v.previous.isSome solver))
      (SharedTapeCall.firstConfig (some .clear) (none : Option Bool) (v.visitInitial solver))
      (some (SharedTapeCall.secondConfig none (v.visitFinal solver).var (v.savedConfiguration solver)))
      (223 * B + 275 + solver.prefactor * (B + 13) ^ solver.degree) := by
  let visit := visitMachine v.previous.isSome solver
  let mover := accumulatorMove v.previous.isSome solver
  letI := visit.kFin
  have move := SolverResultTransfer.moveInTime (accumulatorLayout v.previous.isSome solver)
    (v.visitFinal solver).stk (encodeRational v.update) (v.encodedFields .previous)
  have handoff : EvalsToInTime (TM2.step mover.m)
      ⟨some .clear, none, (v.visitFinal solver).stk⟩ (some (v.savedConfiguration solver))
      ((v.encodedFields .previous).length + 2 * (encodeRational v.update).length + 3) := by
    rw [← v.moveStartsOnReply solver]
    exact move
  have run := SharedTapeCall.thenSharedInTime visit.m mover.m .clear none (none : Option Bool)
    rfl (v.visitInTime solver B hB h) handoff
  have hOld := h .previous
  exact TimedTransducer.enlargeTime run (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerVisit
