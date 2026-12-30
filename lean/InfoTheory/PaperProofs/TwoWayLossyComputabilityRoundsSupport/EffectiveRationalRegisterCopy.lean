import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSolverResultTransfer

/-! # Timed operand copies with the source register preserved -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open StateTransition Turing TimedTransducer SolverResultTransfer

private abbrev Code {K : Type} (Γ : K → Type) := TM2.Stmt Γ Phase (Option Bool)

private def go {K : Type} {Γ : K → Type} (phase : Phase) : Code Γ :=
  .load (fun _ => none) (.goto (fun _ => phase))

private def program {K : Type} {Γ : K → Type} (r : Layout Γ) : Phase → Code Γ
  | .clear =>
    .pop r.destination (fun _ symbol => symbol.map r.destinationAlphabet)
      (.branch Option.isNone (go .reverse) (go .clear))
  | .reverse =>
    .pop r.source (fun _ symbol => symbol.map r.sourceAlphabet)
      (.branch Option.isNone (go .write)
        (.push r.scratch (fun bit => r.scratchAlphabet.symm (bit.getD false)) (go .reverse)))
  | .write =>
    .pop r.scratch (fun _ symbol => symbol.map r.scratchAlphabet)
      (.branch Option.isNone (.load (fun _ => none) .halt)
        (.push r.source (fun bit => r.sourceAlphabet.symm (bit.getD false))
          (.push r.destination (fun bit => r.destinationAlphabet.symm (bit.getD false)) (go .write))))

def copyRoutine {K : Type} {Γ : K → Type} (r : Layout Γ) : Routine Γ where
  Label := Phase
  State := Option Bool
  entry := .clear
  initialState := none
  finalState := none
  code := program r

variable {K : Type} [DecidableEq K] {Γ : K → Type}

@[simp] private theorem updateSource (r : Layout Γ) (other : ∀ k, List (Γ k))
    (s d w s' : List Bool) :
    Function.update (tapes r other s d w) r.source (s'.map r.sourceAlphabet.symm) =
      tapes r other s' d w := by
  funext k
  by_cases h : k = r.source
  · subst k
    simp [Function.update]
  · simp [tapes, Function.update, h]

@[simp] private theorem updateDestination (r : Layout Γ) (other : ∀ k, List (Γ k))
    (s d w d' : List Bool) :
    Function.update (tapes r other s d w) r.destination (d'.map r.destinationAlphabet.symm) =
      tapes r other s d' w := by
  funext k
  by_cases h : k = r.destination
  · subst k
    simp [Function.update]
  · simp [tapes, Function.update, h]

@[simp] private theorem updateScratch (r : Layout Γ) (other : ∀ k, List (Γ k))
    (s d w w' : List Bool) :
    Function.update (tapes r other s d w) r.scratch (w'.map r.scratchAlphabet.symm) =
      tapes r other s d w' := by
  funext k
  by_cases h : k = r.scratch
  · subst k
    simp [Function.update]
  · simp [tapes, Function.update, h]

private def configuration (r : Layout Γ) (phase : Option Phase) (other : ∀ k, List (Γ k))
    (s d w : List Bool) : (copyRoutine r).Config :=
  ⟨phase, none, tapes r other s d w⟩

private theorem clear_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s d : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .clear) other s (b :: d) []) =
      some (configuration r (some .clear) other s d []) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program, go]

private theorem clear_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (s : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .clear) other s [] []) =
      some (configuration r (some .reverse) other s [] []) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program, go]

private theorem reverse_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s w : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .reverse) other (b :: s) [] w) =
      some (configuration r (some .reverse) other s [] (b :: w)) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program, go]
  simpa only [List.map_cons] using updateScratch r other s [] w (b :: w)

private theorem reverse_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (w : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .reverse) other [] [] w) =
      some (configuration r (some .write) other [] [] w) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program, go]

private theorem write_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (w s d : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .write) other s d (b :: w)) =
      some (configuration r (some .write) other (b :: s) (b :: d) w) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program, go]
  rw [Function.update_of_ne r.source_ne_destination.symm, tapes_destination]
  simp only [← List.map_cons, updateSource, updateDestination]

private theorem write_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d : List Bool) :
    TM2.step (copyRoutine r).code (configuration r (some .write) other s d []) =
      some (configuration r none other s d []) := by
  simp [copyRoutine, TM2.step, TM2.stepAux, configuration, program]

private def clearInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d : List Bool) :
    EvalsToInTime (TM2.step (copyRoutine r).code) (configuration r (some .clear) other s d [])
      (some (configuration r (some .reverse) other s [] [])) (d.length + 1) := by
  induction d with
  | nil => exact oneStep (clear_end r other s)
  | cons b d ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (d.length + 1)] using
      thenRun (oneStep (clear_bit r other b s d)) ih

private def reverseInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s w : List Bool) :
    EvalsToInTime (TM2.step (copyRoutine r).code) (configuration r (some .reverse) other s [] w)
      (some (configuration r (some .write) other [] [] (s.reverse ++ w))) (s.length + 1) := by
  induction s generalizing w with
  | nil => exact oneStep (reverse_end r other w)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using
      thenRun (oneStep (reverse_bit r other b s w)) (ih (b :: w))

private def writeInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (w s d : List Bool) :
    EvalsToInTime (TM2.step (copyRoutine r).code) (configuration r (some .write) other s d w)
      (some (configuration r none other (w.reverse ++ s) (w.reverse ++ d) [])) (w.length + 1) := by
  induction w generalizing s d with
  | nil => exact oneStep (write_end r other s d)
  | cons b w ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (w.length + 1)] using
      thenRun (oneStep (write_bit r other b w s d)) (ih (b :: s) (b :: d))

/-- Replace the destination with a copy, preserving its source and all other fields. -/
def copyInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (source oldDestination : List Bool) :
    (copyRoutine r).Runs (tapes r other source oldDestination []) (tapes r other source source [])
      (oldDestination.length + 2 * source.length + 3) := by
  have hReverse := reverseInTime r other source []
  have hWrite := writeInTime r other source.reverse [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hReverse hWrite
  exact enlargeTime (thenRun (thenRun (clearInTime r other source oldDestination) hReverse) hWrite) (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
