import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Timed transfer of a solver reply into a binary field register -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SolverResultTransfer

open StateTransition Turing TimedTransducer

/-- Three distinct binary tapes in a machine whose other tapes may use different alphabets. -/
structure Layout {K : Type} (Γ : K → Type) where
  source : K
  destination : K
  scratch : K
  source_ne_destination : source ≠ destination
  source_ne_scratch : source ≠ scratch
  destination_ne_scratch : destination ≠ scratch
  sourceAlphabet : Γ source ≃ Bool
  destinationAlphabet : Γ destination ≃ Bool
  scratchAlphabet : Γ scratch ≃ Bool

inductive Phase where
  | clear | reverse | write
  deriving DecidableEq

instance : Fintype Phase := ⟨{.clear, .reverse, .write}, by intro p; cases p <;> simp⟩

abbrev Code {K : Type} (Γ : K → Type) := TM2.Stmt Γ Phase (Option Bool)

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
        (.push r.destination (fun bit => r.destinationAlphabet.symm (bit.getD false)) (go .write)))

abbrev machine {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} (r : Layout Γ) : FinTM2 where
  K := K
  k₀ := r.source
  k₁ := r.destination
  Γ := Γ
  Λ := Phase
  main := .clear
  σ := Option Bool
  initialState := none
  Γk₀Fin := Fintype.ofEquiv Bool r.sourceAlphabet.symm
  m := program r

variable {K : Type} [DecidableEq K] {Γ : K → Type}

/-- The three working tapes override the corresponding values in the rest of memory. -/
def tapes (r : Layout Γ) (other : ∀ k, List (Γ k)) (source destination scratch : List Bool) :
    ∀ k, List (Γ k) :=
  Function.update
    (Function.update (Function.update other r.source (source.map r.sourceAlphabet.symm))
      r.destination (destination.map r.destinationAlphabet.symm))
    r.scratch (scratch.map r.scratchAlphabet.symm)

@[simp] theorem tapes_source (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) :
    tapes r other s d w r.source = s.map r.sourceAlphabet.symm := by
  simp [tapes, Function.update, r.source_ne_destination, r.source_ne_scratch]

@[simp] theorem tapes_destination (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) :
    tapes r other s d w r.destination = d.map r.destinationAlphabet.symm := by
  simp [tapes, Function.update, r.destination_ne_scratch]

@[simp] theorem tapes_scratch (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) :
    tapes r other s d w r.scratch = w.map r.scratchAlphabet.symm := by
  simp [tapes, Function.update]

theorem tapes_other (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d w : List Bool) {k : K}
    (hs : k ≠ r.source) (hd : k ≠ r.destination) (hw : k ≠ r.scratch) :
    tapes r other s d w k = other k := by
  simp [tapes, Function.update, hs, hd, hw]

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

variable [Fintype K]

theorem finiteAlphabet (r : Layout Γ) (h : ∀ k, Finite (Γ k)) (k : (machine r).K) :
    Finite ((machine r).Γ k) := h k

def configuration (r : Layout Γ) (phase : Option Phase) (other : ∀ k, List (Γ k))
    (s d w : List Bool) : (machine r).Cfg :=
  ⟨phase, none, tapes r other s d w⟩

private theorem clear_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s d : List Bool) :
    (machine r).step (configuration r (some .clear) other s (b :: d) []) =
      some (configuration r (some .clear) other s d []) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  rfl

private theorem clear_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (s : List Bool) :
    (machine r).step (configuration r (some .clear) other s [] []) =
      some (configuration r (some .reverse) other s [] []) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact updateDestination r other s [] [] []

private theorem reverse_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (s w : List Bool) :
    (machine r).step (configuration r (some .reverse) other (b :: s) [] w) =
      some (configuration r (some .reverse) other s [] (b :: w)) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact updateScratch r other s [] w (b :: w)

private theorem reverse_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (w : List Bool) :
    (machine r).step (configuration r (some .reverse) other [] [] w) =
      some (configuration r (some .write) other [] [] w) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact updateSource r other [] [] w []

private theorem write_bit (r : Layout Γ) (other : ∀ k, List (Γ k)) (b : Bool) (w d : List Bool) :
    (machine r).step (configuration r (some .write) other [] d (b :: w)) =
      some (configuration r (some .write) other [] (b :: d) w) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact updateDestination r other [] d w (b :: d)

private theorem write_end (r : Layout Γ) (other : ∀ k, List (Γ k)) (d : List Bool) :
    (machine r).step (configuration r (some .write) other [] d []) =
      some (configuration r none other [] d []) := by
  simp [machine, TM2.step, TM2.stepAux, configuration, program, go]
  congr 2
  exact updateScratch r other [] d [] []

private def clearInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s d : List Bool) :
    EvalsToInTime (machine r).step (configuration r (some .clear) other s d [])
      (some (configuration r (some .reverse) other s [] [])) (d.length + 1) := by
  induction d with
  | nil => exact oneStep (clear_end r other s)
  | cons b d ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (d.length + 1)] using
      thenRun (oneStep (clear_bit r other b s d)) ih

private def reverseInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (s w : List Bool) :
    EvalsToInTime (machine r).step (configuration r (some .reverse) other s [] w)
      (some (configuration r (some .write) other [] [] (s.reverse ++ w))) (s.length + 1) := by
  induction s generalizing w with
  | nil => exact oneStep (reverse_end r other w)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using
      thenRun (oneStep (reverse_bit r other b s w)) (ih (b :: w))

private def writeInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (w d : List Bool) :
    EvalsToInTime (machine r).step (configuration r (some .write) other [] d w)
      (some (configuration r none other [] (w.reverse ++ d) [])) (w.length + 1) := by
  induction w generalizing d with
  | nil => exact oneStep (write_end r other d)
  | cons b w ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (w.length + 1)] using
      thenRun (oneStep (write_bit r other b w d)) (ih (b :: d))

/-- Replace the destination with the exact canonical solver word and clear
both work tapes, leaving all other register values unchanged. -/
def moveInTime (r : Layout Γ) (other : ∀ k, List (Γ k)) (source oldDestination : List Bool) :
    EvalsToInTime (machine r).step (configuration r (some .clear) other source oldDestination [])
      (some (configuration r none other [] source []))
      (oldDestination.length + 2 * source.length + 3) := by
  have hReverse := reverseInTime r other source []
  have hWrite := writeInTime r other source.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hReverse hWrite
  exact enlargeTime (thenRun (thenRun (clearInTime r other source oldDestination) hReverse) hWrite) (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SolverResultTransfer
