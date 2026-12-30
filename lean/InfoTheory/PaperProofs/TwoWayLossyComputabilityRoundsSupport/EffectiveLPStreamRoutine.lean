import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAppend

/-! # Write one LP field into an ambient tape store -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend

open SolverResultTransfer RationalRegisters

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}

omit [Fintype K] in
private theorem tapes_as_store (r : Layout Γ) (storage : ∀ k, List (Γ k)) (word reversed : List Bool)
    (hSource : storage r.source = word.map r.sourceAlphabet.symm)
    (hOutput : storage r.destination = reversed.map r.destinationAlphabet.symm)
    (hScratch : storage r.scratch = []) :
    tapes r storage word reversed [] = storage := by
  unfold tapes
  rw [← hSource, Function.update_eq_self, ← hOutput, Function.update_eq_self, List.map_nil,
    ← hScratch, Function.update_eq_self]

private theorem tapes_replace_output (r : Layout Γ) (storage : ∀ k, List (Γ k)) (word reversed : List Bool)
    (hSource : storage r.source = word.map r.sourceAlphabet.symm) (hScratch : storage r.scratch = []) :
    tapes r storage word reversed [] =
      Function.update storage r.destination (reversed.map r.destinationAlphabet.symm) := by
  unfold tapes
  rw [← hSource, Function.update_eq_self, List.map_nil]
  apply Function.update_eq_self_iff.mpr
  rw [Function.update_of_ne r.destination_ne_scratch.symm, hScratch]

/-- The coefficient routine shares the field, stream, and scratch tapes with its caller. -/
def coefficientRoutine (r : Layout Γ) : Routine Γ where
  Label := Phase
  State := Option Bool
  entry := .reverse
  initialState := none
  finalState := none
  code := (LPStreamAppend.machine r).m

/-- Append the loaded coefficient and change only the output stack. -/
def coefficientInTime (r : Layout Γ) (storage : ∀ k, List (Γ k)) (word reversed : List Bool)
    (hSource : storage r.source = word.map r.sourceAlphabet.symm)
    (hOutput : storage r.destination = reversed.map r.destinationAlphabet.symm)
    (hScratch : storage r.scratch = []) :
    (coefficientRoutine r).Runs storage
      (Function.update storage r.destination ((word.reverse ++ reversed).map r.destinationAlphabet.symm))
      (2 * word.length + 2) := by
  have run : (coefficientRoutine r).Runs (tapes r storage word reversed [])
      (tapes r storage word (word.reverse ++ reversed) []) (2 * word.length + 2) :=
    appendReversedInTime r storage word reversed
  rw [tapes_as_store r storage word reversed hSource hOutput hScratch,
    tapes_replace_output r storage word (word.reverse ++ reversed) hSource hScratch] at run
  exact run

/-- Append the sized-natural header and restore its canonical rational input. -/
def headerLoadedInTime (r : Layout Γ) (storage : ∀ k, List (Γ k)) (n : ℕ) (reversed : List Bool)
    (hSource : storage r.source = (encodeRational (n : ℚ)).map r.sourceAlphabet.symm)
    (hOutput : storage r.destination = reversed.map r.destinationAlphabet.symm)
    (hScratch : storage r.scratch = []) :
    (headerRoutine r).Runs storage
      (Function.update storage r.destination
        (((encodeSizedNat n).reverse ++ reversed).map r.destinationAlphabet.symm))
      (2 * (encodeSizedNat n).length + 10) := by
  have run := headerInTime r storage n reversed
  rw [tapes_as_store r storage (encodeRational (n : ℚ)) reversed hSource hOutput hScratch,
    tapes_replace_output r storage (encodeRational (n : ℚ)) ((encodeSizedNat n).reverse ++ reversed)
      hSource hScratch] at run
  exact run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend
