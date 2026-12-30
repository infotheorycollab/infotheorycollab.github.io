import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamRoutine
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeLayout

/-! # Compose an exact coefficient evaluator with incremental LP serialization -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R]

abbrev StreamAlphabet (solver : KhachiyanBinarySolver) (R : Type) :=
  LPCallMachine.Alphabet (Alphabet solver R) (fun _ : Bool => Bool)

instance streamStackDecidableEq (solver : KhachiyanBinarySolver) :
    DecidableEq (Stack solver R ⊕ Bool) :=
  @instDecidableEqSum (Stack solver R) Bool (RegisterEmbedding.stackDecidableEq solver) inferInstance

private def buffer (reversed : List Bool) : Bool → List Bool
  | false => reversed
  | true => []

def store (solver : KhachiyanBinarySolver) (s : RegisterState R) (reversed : List Bool) :
    ∀ k, List (StreamAlphabet solver R k) :=
  LPCallMachine.joinTapes (memory solver s) (buffer reversed)

private def tapeMapping (solver : KhachiyanBinarySolver) :
    TapeLayout.Mapping (Alphabet solver R) (StreamAlphabet solver R) :=
  ⟨Sum.inl, fun _ => Equiv.refl _⟩

def withStream (solver : KhachiyanBinarySolver) (base : Routine (Alphabet solver R)) :
    Routine (StreamAlphabet solver R) where
  Label := base.Label
  State := base.State
  entry := base.entry
  initialState := base.initialState
  finalState := base.finalState
  code := TapeLayout.statement (tapeMapping solver) ∘ base.code

def withStreamInTime (solver : KhachiyanBinarySolver) (base : Routine (Alphabet solver R))
    (start finish : RegisterState R) (reversed : List Bool) {time : ℕ}
    (run : base.Runs (memory solver start) (memory solver finish) time) :
    (withStream solver base).Runs (store solver start reversed) (store solver finish reversed) time := by
  let place (tapes : ∀ k, List (Alphabet solver R k)) : ∀ k, List (StreamAlphabet solver R k) :=
    LPCallMachine.joinTapes tapes (buffer reversed)
  have hRead (tapes : ∀ k, List (Alphabet solver R k)) (k : Stack solver R) :
      place tapes ((tapeMapping solver).index k) = (tapes k).map ((tapeMapping solver).alphabet k) :=
    (List.map_id _).symm
  have hWrite (tapes : ∀ k, List (Alphabet solver R k)) (k : Stack solver R) (value : List (Alphabet solver R k)) :
      place (Function.update tapes k value) =
        Function.update (place tapes) ((tapeMapping solver).index k) (value.map ((tapeMapping solver).alphabet k)) := by
    change _ = Function.update (place tapes) (Sum.inl k) (value.map id)
    rw [List.map_id, LPCallMachine.update_inner]
    rfl
  have h := TapeLayout.moveRun (tapeMapping solver) place hRead hWrite base.code run
  simpa only [withStream, Routine.Runs, Routine.initial, Routine.final, TapeLayout.configuration, place, store] using h

private def layout (solver : KhachiyanBinarySolver) (field : R) : SolverResultTransfer.Layout (StreamAlphabet solver R) where
  source := .inl (slot field)
  destination := .inr false
  scratch := .inr true
  source_ne_destination := Sum.inl_ne_inr
  source_ne_scratch := Sum.inl_ne_inr
  destination_ne_scratch := fun h => Bool.false_ne_true (Sum.inr.inj h)
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

variable [Fintype R]

/-- Keep both the bank output and the serialized coefficient, enabling the
next matrix entry to reuse the same arithmetic registers. -/
def routine (solver : KhachiyanBinarySolver) (base : Routine (Alphabet solver R)) (field : R) :
    Routine (StreamAlphabet solver R) :=
  (withStream solver base).followedBy (LPStreamAppend.coefficientRoutine (layout solver field))

omit [Fintype R] in
private theorem store_output (solver : KhachiyanBinarySolver) (s : RegisterState R) (old next : List Bool) :
    Function.update (store solver s old) (Sum.inr false) next = store solver s next := by
  unfold store
  rw [LPCallMachine.update_outer]
  congr 1
  funext side
  cases side <;> simp [buffer]

def inTime (solver : KhachiyanBinarySolver) (base : Routine (Alphabet solver R)) (field : R)
    (start finish : RegisterState R) (reversed : List Bool) {time : ℕ}
    (run : base.Runs (memory solver start) (memory solver finish) time) :
    let word := encodeRational (finish.bank field)
    (routine solver base field).Runs (store solver start reversed)
      (store solver finish (word.reverse ++ reversed)) (time + (2 * word.length + 2)) := by
  let word := encodeRational (finish.bank field)
  have hSource : store solver finish reversed (layout solver field).source =
      word.map (layout solver field).sourceAlphabet.symm := (List.map_id _).symm
  have hOutput : store solver finish reversed (layout solver field).destination =
      reversed.map (layout solver field).destinationAlphabet.symm := (List.map_id _).symm
  have hScratch : store solver finish reversed (layout solver field).scratch = [] := rfl
  have append := LPStreamAppend.coefficientInTime (layout solver field) (store solver finish reversed)
    word reversed hSource hOutput hScratch
  have hStore : Function.update (store solver finish reversed) (layout solver field).destination
      ((word.reverse ++ reversed).map (layout solver field).destinationAlphabet.symm) =
        store solver finish (word.reverse ++ reversed) := by
    change Function.update (store solver finish reversed) (Sum.inr false) ((word.reverse ++ reversed).map id) = _
    rw [List.map_id]
    exact store_output solver finish reversed _
  rw [hStore] at append
  exact Routine.followedByInTime _ _ (withStreamInTime solver base start finish reversed run) append

def headerAt (solver : KhachiyanBinarySolver) (field : R) : Routine (StreamAlphabet solver R) :=
  LPStreamAppend.headerRoutine (layout solver field)

/-- Write a sized natural LP header from a canonical loaded register. -/
def headerAtInTime (solver : KhachiyanBinarySolver) (field : R) (s : RegisterState R)
    (n : ℕ) (reversed : List Bool) (h : s.bank field = (n : ℚ)) :
    (headerAt solver field).Runs (store solver s reversed)
      (store solver s ((encodeSizedNat n).reverse ++ reversed)) (2 * (encodeSizedNat n).length + 10) := by
  have hSource : store solver s reversed (layout solver field).source =
      (encodeRational (n : ℚ)).map (layout solver field).sourceAlphabet.symm := by
    change encodeRational (s.bank field) = (encodeRational (n : ℚ)).map id
    rw [h, List.map_id]
  have hOutput : store solver s reversed (layout solver field).destination =
      reversed.map (layout solver field).destinationAlphabet.symm := (List.map_id _).symm
  have hScratch : store solver s reversed (layout solver field).scratch = [] := rfl
  have run := LPStreamAppend.headerLoadedInTime (layout solver field) (store solver s reversed)
    n reversed hSource hOutput hScratch
  have hStore : Function.update (store solver s reversed) (layout solver field).destination
      (((encodeSizedNat n).reverse ++ reversed).map (layout solver field).destinationAlphabet.symm) =
        store solver s ((encodeSizedNat n).reverse ++ reversed) := by
    change Function.update (store solver s reversed) (Sum.inr false)
      (((encodeSizedNat n).reverse ++ reversed).map id) = _
    rw [List.map_id]
    exact store_output solver s reversed _
  rwa [hStore] at run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
