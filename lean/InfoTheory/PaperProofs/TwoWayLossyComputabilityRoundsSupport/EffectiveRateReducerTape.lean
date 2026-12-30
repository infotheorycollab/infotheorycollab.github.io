import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerLPFold
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplate

/-! # Exact binary tape emitted for a reducer visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open StateTransition Turing

instance : Fintype RateVisitField :=
  ⟨{.multiplier, .cutSet, .targetOne, .targetTwo, .penaltyOne, .penaltyTwo, .reply, .previous},
    by intro f; cases f <;> simp⟩

namespace RateReducerVisit

def encodedFields (v : RateReducerVisit) (field : RateVisitField) : List Bool :=
  encodeRational (v.field field)

private def entryPiece : RateVisitEntry → TapeTemplate.Piece RateVisitField
  | .zero => .literal (encodeRational 0)
  | .one => .literal (encodeRational 1)
  | .negOne => .literal (encodeRational (-1))
  | .copy field false => TapeTemplate.Piece.copy field
  | .copy field true => TapeTemplate.Piece.copyNegated field

private theorem entryPiece_output (v : RateReducerVisit) (e : RateVisitEntry) :
    (entryPiece e).output v.encodedFields = encodeRational (e.value v.field) := by
  cases e with
  | zero | one | negOne => rfl
  | copy field sign =>
    cases sign
    · rfl
    · exact TapeTemplate.negateWord_encodeRational (v.field field)

/-- The literal dimension headers and exact ordered coefficient schedule form
the emitter's finite program. -/
def tapeTemplate (hasPrevious : Bool) : List (TapeTemplate.Piece RateVisitField) :=
  [.literal (encodeSizedNat 4), .literal (encodeSizedNat 8)] ++
    (entrySchedule hasPrevious).map entryPiece

theorem tapeTemplate_output (v : RateReducerVisit) :
    TapeTemplate.output (tapeTemplate v.previous.isSome) v.encodedFields = v.program.encode := by
  rw [v.program_encode]
  simp only [TapeTemplate.output, tapeTemplate, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    entryPiece_output]
  rfl

private theorem tapeTemplate_length (previous : Bool) : (tapeTemplate previous).length = 46 := by
  cases previous <;> decide

theorem tapeTemplate_steps (v : RateReducerVisit) (B : ℕ) (hB : 7 ≤ B)
    (h : ∀ s, (v.encodedFields s).length ≤ B) :
    TapeTemplate.stepBound (tapeTemplate v.previous.isSome) v.encodedFields ≤ 132 * B + 218 := by
  have hs := TapeTemplate.stepBound_le (tapeTemplate v.previous.isSome) v.encodedFields
  rw [tapeTemplate_length, v.tapeTemplate_output] at hs
  have hout := v.program_length B hB h
  omega

/-- The loaded canonical fields are preserved while the machine emits exactly the
binary input accepted by the certified LP solver. -/
def emitTapeInTime (v : RateReducerVisit) (B : ℕ) (hB : 7 ≤ B)
    (h : ∀ s, (v.encodedFields s).length ≤ B) :
    let t := tapeTemplate v.previous.isSome
    EvalsToInTime (TapeTemplate.machine t).step (TapeTemplate.initial t v.encodedFields)
      (some (TapeTemplate.finished t v.encodedFields v.program.encode)) (132 * B + 218) := by
  have run := TapeTemplate.outputsInTime (tapeTemplate v.previous.isSome) v.encodedFields
  rw [v.tapeTemplate_output] at run
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (v.tapeTemplate_steps B hB h)⟩

/-- The solver receives the exact word emitted by the field-preserving machine
and returns the canonical encoding of the updated running maximum. -/
def solveEmittedTapeInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (B : ℕ) (hB : 7 ≤ B) (h : ∀ s, (v.encodedFields s).length ≤ B) :
    TM2OutputsInTime solver.machine.tm
      ((TapeTemplate.output (tapeTemplate v.previous.isSome) v.encodedFields).map
        solver.machine.inputAlphabet.symm)
      (some ((encodeRational v.update).map solver.machine.outputAlphabet.symm))
      (solver.prefactor * (B + 13) ^ solver.degree) := by
  rw [v.tapeTemplate_output]
  exact v.solveProgramInTime solver B hB h

/-- A visit is the actual tape emitter followed by the same certified exact
rational LP machine, with the field tapes still available to the reducer. -/
def visitEmitter (hasPrevious : Bool) : TM2ComputableAux Bool Bool where
  tm := TapeTemplate.machine (tapeTemplate hasPrevious)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

def visitMachine (hasPrevious : Bool) (solver : KhachiyanBinarySolver) : FinTM2 :=
  (TimedTransducer.compose (visitEmitter hasPrevious) solver.machine).tm

def visitInitial (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (visitMachine v.previous.isSome solver).Cfg :=
  TimedTransducer.composePreloadedInitial (visitEmitter v.previous.isSome) solver.machine
    (TapeTemplate.initial (tapeTemplate v.previous.isSome) v.encodedFields)

def visitFinal (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (visitMachine v.previous.isSome solver).Cfg :=
  TimedTransducer.composePreloadedFinal (visitEmitter v.previous.isSome) solver.machine
    (TapeTemplate.finished (tapeTemplate v.previous.isSome) v.encodedFields v.program.encode)
    (haltList solver.machine.tm ((encodeRational v.update).map solver.machine.outputAlphabet.symm))

theorem visitFinal_field (v : RateReducerVisit) (solver : KhachiyanBinarySolver) (f : RateVisitField) :
    (v.visitFinal solver).stk (.inl (.inl f)) = v.encodedFields f :=
  TimedTransducer.composePreloadedFinal_preserved (visitEmitter v.previous.isSome) solver.machine
    _ _ (.inl f) Sum.inl_ne_inr

theorem visitFinal_output (v : RateReducerVisit) (solver : KhachiyanBinarySolver) :
    (v.visitFinal solver).stk (visitMachine v.previous.isSome solver).k₁ =
      (encodeRational v.update).map solver.machine.outputAlphabet.symm := by
  change (haltList solver.machine.tm ((encodeRational v.update).map
    solver.machine.outputAlphabet.symm)).stk solver.machine.tm.k₁ = _
  rw [TimedTransducer.halt_stacks, TimedTransducer.isolatedStack_at]

theorem visitMachine_finiteAlphabet (hasPrevious : Bool) (solver : KhachiyanBinarySolver)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (visitMachine hasPrevious solver).K) :
    Finite ((visitMachine hasPrevious solver).Γ k) :=
  TimedTransducer.compose_finiteAlphabet (visitEmitter hasPrevious) solver.machine
    (TapeTemplate.finiteAlphabet (tapeTemplate hasPrevious)) finite k

/-- One visit takes the loaded canonical fields to the exact updated maximum.
The time includes emission, both copies of the request, and the solver. -/
def visitInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (B : ℕ) (hB : 7 ≤ B) (h : ∀ s, (v.encodedFields s).length ≤ B) :
    EvalsToInTime (visitMachine v.previous.isSome solver).step (v.visitInitial solver)
      (some (v.visitFinal solver)) (220 * B + 272 + solver.prefactor * (B + 13) ^ solver.degree) := by
  let t := tapeTemplate v.previous.isSome
  let emitter := visitEmitter v.previous.isSome
  let start := TapeTemplate.initial t v.encodedFields
  let emitted := TapeTemplate.finished t v.encodedFields v.program.encode
  let last := haltList solver.machine.tm ((encodeRational v.update).map solver.machine.outputAlphabet.symm)
  have hWord : emitted.stk emitter.tm.k₁ = v.program.encode.map emitter.outputAlphabet.symm := by
    change v.program.encode = v.program.encode.map id
    rw [List.map_id]
  have run := TimedTransducer.composePreloadedIntoInTime emitter solver.machine start emitted
    v.program.encode last rfl rfl hWord (v.emitTapeInTime B hB h) (v.solveProgramInTime solver B hB h)
  have hLength := v.program_length B hB h
  exact TimedTransducer.enlargeTime run (by omega)

/-- Specialize the actual visit run to the common input height of the ordered
dual grid. The previous maximum is within the larger accumulator bound. -/
def boundedVisitInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver) (H : ℕ)
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hPenalty₁ : BernsteinRatHeight v.penalties.1 H) (hPenalty₂ : BernsteinRatHeight v.penalties.2 H)
    (hReply : BernsteinRatHeight v.reply H)
    (hPrevious : ∀ q ∈ v.previous, BernsteinRatHeight q (7 * H + 3)) :
    let B := 4 * (7 * H + 3) + 7
    EvalsToInTime (visitMachine v.previous.isSome solver).step (v.visitInitial solver)
      (some (v.visitFinal solver)) (220 * B + 272 + solver.prefactor * (B + 13) ^ solver.degree) :=
  v.visitInTime solver (4 * (7 * H + 3) + 7) (by omega)
    (fold_field_width hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hReply hPrevious)

end RateReducerVisit

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
