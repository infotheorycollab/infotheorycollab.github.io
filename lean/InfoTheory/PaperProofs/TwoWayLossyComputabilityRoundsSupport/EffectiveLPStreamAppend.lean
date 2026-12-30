import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSolverResultTransfer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Preserve a canonical LP field while appending it to the reversed output -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend

open StateTransition Turing TimedTransducer SolverResultTransfer

variable {K : Type} [DecidableEq K] {Γ : K → Type}

private def go (phase : Phase) : Code Γ :=
  .load (fun _ => none) (.goto (fun _ => phase))

private def program (r : Layout Γ) : Phase → Code Γ
  | .clear => .halt
  | .reverse =>
    .pop r.source (fun _ symbol => symbol.map r.sourceAlphabet)
      (.branch Option.isNone (go .write)
        (.push r.scratch (fun bit => r.scratchAlphabet.symm (bit.getD false))
          (.push r.destination (fun bit => r.destinationAlphabet.symm (bit.getD false)) (go .reverse))))
  | .write =>
    .pop r.scratch (fun _ symbol => symbol.map r.scratchAlphabet)
      (.branch Option.isNone (.load (fun _ => none) .halt)
        (.push r.source (fun bit => r.sourceAlphabet.symm (bit.getD false)) (go .write)))

@[simp] private theorem putSource (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w s' : List Bool) :
    Function.update (tapes r other s d w) r.source (s'.map r.sourceAlphabet.symm) =
      tapes r other s' d w := by
  funext k
  by_cases h : k = r.source
  · subst k
    simp
  · simp [tapes, Function.update, h]

@[simp] private theorem putDestination (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w d' : List Bool) :
    Function.update (tapes r other s d w) r.destination (d'.map r.destinationAlphabet.symm) =
      tapes r other s d' w := by
  funext k
  by_cases h : k = r.destination
  · subst k
    simp
  · simp [tapes, Function.update, h]

@[simp] private theorem putScratch (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w w' : List Bool) :
    Function.update (tapes r other s d w) r.scratch (w'.map r.scratchAlphabet.symm) =
      tapes r other s d w' := by
  funext k
  by_cases h : k = r.scratch
  · subst k
    simp
  · simp [tapes, Function.update, h]

variable [Fintype K]

/-- Append to the reversed output tape and restore the input register. -/
abbrev machine (r : Layout Γ) : FinTM2 :=
  { SolverResultTransfer.machine r with main := .reverse, m := program r }

private theorem append_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s d w : List Bool) :
    (machine r).step (configuration r (some .reverse) other (b :: s) d w) =
      some (configuration r (some .reverse) other s (b :: d) (b :: w)) := by
  simp [machine, SolverResultTransfer.machine, TM2.step, TM2.stepAux, configuration, program, go,
    r.destination_ne_scratch]
  congr 2
  change Function.update
    (Function.update (tapes r other s d w) r.scratch ((b :: w).map r.scratchAlphabet.symm))
    r.destination ((b :: d).map r.destinationAlphabet.symm) = tapes r other s (b :: d) (b :: w)
  rw [putScratch, putDestination]

private theorem append_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (d w : List Bool) :
    (machine r).step (configuration r (some .reverse) other [] d w) =
      some (configuration r (some .write) other [] d w) := by
  simp [machine, SolverResultTransfer.machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact putSource r other [] d w []

private theorem restore_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s d w : List Bool) :
    (machine r).step (configuration r (some .write) other s d (b :: w)) =
      some (configuration r (some .write) other (b :: s) d w) := by
  simp [machine, SolverResultTransfer.machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact putSource r other s d w (b :: s)

private theorem restore_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d : List Bool) :
    (machine r).step (configuration r (some .write) other s d []) =
      some (configuration r none other s d []) := by
  simp [machine, SolverResultTransfer.machine, TM2.step, TM2.stepAux, configuration, program]
  congr 2
  exact putScratch r other s d [] []

private def collectInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) :
    @EvalsToInTime (SolverResultTransfer.machine r).Cfg (machine r).step (configuration r (some .reverse) other s d w)
      (some (configuration r (some .write) other [] (s.reverse ++ d) (s.reverse ++ w))) (s.length + 1) := by
  induction s generalizing d w with
  | nil => exact oneStep (append_end r other d w)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using
      thenRun (oneStep (append_bit r other b s d w)) (ih (b :: d) (b :: w))

private def restoreInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) :
    @EvalsToInTime (SolverResultTransfer.machine r).Cfg (machine r).step (configuration r (some .write) other s d w)
      (some (configuration r none other (w.reverse ++ s) d [])) (w.length + 1) := by
  induction w generalizing s with
  | nil => exact oneStep (restore_end r other s d)
  | cons b w ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (w.length + 1)] using
      thenRun (oneStep (restore_bit r other b s d w)) (ih (b :: s))

/-- Appending one field costs two scans of its word. Per-field times add over the output stream. -/
def appendReversedInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (word reversed : List Bool) :
    @EvalsToInTime (SolverResultTransfer.machine r).Cfg (machine r).step (configuration r (some .reverse) other word reversed [])
      (some (configuration r none other word (word.reverse ++ reversed) [])) (2 * word.length + 2) := by
  have hRead := collectInTime r other word reversed []
  have hRestore := restoreInTime r other [] (word.reverse ++ reversed) word.reverse
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hRead hRestore
  exact enlargeTime (thenRun hRead hRestore) (by omega)


open RationalRegisters

private def stripSign (r : Layout Γ) : Routine Γ where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := .pop r.source (fun _ _ => ()) .halt

private def appendWord (r : Layout Γ) : Routine Γ where
  Label := Phase
  State := Option Bool
  entry := .reverse
  initialState := none
  finalState := none
  code := program r

private def restoreHeader (r : Layout Γ) : Routine Γ where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := .pop r.destination (fun _ _ => ())
    (.pop r.destination (fun _ _ => ()) (.pop r.destination (fun _ _ => ())
      (.push r.source (fun _ => r.sourceAlphabet.symm false) .halt)))

/-- An LP header expects a sized natural word. The loaded rational natural
has one sign bit and the fixed three-bit encoding of denominator one. -/
def headerRoutine (r : Layout Γ) : Routine Γ :=
  (stripSign r).followedBy ((appendWord r).followedBy (restoreHeader r))

private def stripSignInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (word reversed : List Bool) :
    (stripSign r).Runs (tapes r other (false :: word) reversed []) (tapes r other word reversed []) 1 := by
  apply oneStep
  simp [stripSign, Routine.initial, Routine.final, TM2.step, TM2.stepAux]

private def restoreHeaderInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (word reversed : List Bool) :
    (restoreHeader r).Runs (tapes r other word (true :: false :: true :: reversed) [])
      (tapes r other (false :: word) reversed []) 1 := by
  apply oneStep
  change some (TM2.stepAux ((restoreHeader r).code ()) ()
    (tapes r other word (true :: false :: true :: reversed) [])) =
      some (⟨none, (), tapes r other (false :: word) reversed []⟩ : TM2.Cfg Γ Unit Unit)
  simp only [restoreHeader, TM2.stepAux, List.map_cons, tapes_destination,
    Function.update_self, List.tail_cons, Function.update_idem,
    Function.update_of_ne r.source_ne_destination, tapes_source]
  exact congrArg some (congrArg (fun storage => (⟨none, (), storage⟩ : TM2.Cfg Γ Unit Unit))
    ((congrArg (fun storage => Function.update storage r.source ((false :: word).map r.sourceAlphabet.symm))
      (putDestination r other word (true :: false :: true :: reversed) [] reversed)).trans
      (putSource r other word reversed [] (false :: word))))

/-- Append the sized natural header in linear time while preserving its
canonical rational register and the rest of the store. -/
def headerInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (n : ℕ) (reversed : List Bool) :
    (headerRoutine r).Runs (tapes r other (encodeRational (n : ℚ)) reversed [])
      (tapes r other (encodeRational (n : ℚ)) ((encodeSizedNat n).reverse ++ reversed) [])
      (2 * (encodeSizedNat n).length + 10) := by
  let numerator := encodeSizedNat n
  let word := numerator ++ [true, false, true]
  have hOne : encodeSizedNat 1 = [true, false, true] := rfl
  have hEncoded : encodeRational (n : ℚ) = false :: word := by
    simp [encodeRational, word, numerator, hOne, not_lt.mpr (Int.natCast_nonneg n)]
  have hTail : word.reverse ++ reversed = true :: false :: true :: (numerator.reverse ++ reversed) := by
    simp [word, List.reverse_append]
  have append : (appendWord r).Runs (tapes r other word reversed [])
      (tapes r other word (word.reverse ++ reversed) []) (2 * word.length + 2) :=
    appendReversedInTime r other word reversed
  rw [hTail] at append
  have run := Routine.followedByInTime _ _ (stripSignInTime r other word reversed)
    (Routine.followedByInTime _ _ append (restoreHeaderInTime r other word (numerator.reverse ++ reversed)))
  have hTime : 1 + (2 * word.length + 2 + 1) = 2 * numerator.length + 10 := by
    simp [word]
    omega
  rw [hTime] at run
  simpa [headerRoutine, hEncoded] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend
