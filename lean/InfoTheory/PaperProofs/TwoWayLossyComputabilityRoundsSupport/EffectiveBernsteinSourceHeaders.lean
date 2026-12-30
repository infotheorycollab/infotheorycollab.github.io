import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshSource
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLPHeaders

/-! # Continue from the original binary input through the Bernstein LP headers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinSourceHeaders

open StateTransition Turing TimedTransducer RationalRegisters LPFieldProducer

abbrev Cell := BernsteinMeshRegisters.Cell
abbrev Header := BernsteinLPDimensions.Register
abbrev Previous (solver : KhachiyanBinarySolver) (k l : ℕ) := BernsteinMeshSource.machine solver k l
abbrev Track (solver : KhachiyanBinarySolver) (k l : ℕ) := (Previous solver k l).K ⊕ Bool
abbrev Ambient (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (Previous solver k l).Γ (fun _ : Bool => Bool)

private instance (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (Track solver k l) :=
  @instDecidableEqSum _ _ (Previous solver k l).kDecidableEq inferInstance

/-- Retain the mesh parameters and reuse scratch registers from the mesh calculation. -/
def headerCell : Header → Cell
  | .degree => .degree
  | .grid => .grid
  | .directions => .directions
  | .one => .one
  | .two => .degreeFactor
  | .columnBase => .slopeShift
  | .simplexBase => .etaFactor
  | .directionBase => .rhoFactor
  | .variables => .rewardFactor
  | .simplexPoints => .tauFactor
  | .leftDirections => .gridFactor
  | .rightDirections => .dimensionSquared
  | .directionsPerPoint => .dimensionCubed
  | .pointRows => .degreeTarget
  | .constraints => .gridTarget

private def fields : Header ↪ Cell := ⟨headerCell, by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl⟩

private def oldTracks (solver : KhachiyanBinarySolver) (k l : ℕ) : Stack solver Header ↪ (Previous solver k l).K :=
  (registerWiring solver fields).tape.trans ⟨BernsteinMeshSource.meshTrack, fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def wiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (StreamAlphabet solver Header) (Ambient solver k l) where
  tape := (oldTracks solver k l).sumMap (Function.Embedding.refl Bool)
  alphabet
    | .inl i => (registerWiring solver fields).alphabet i
    | .inr _ => Equiv.refl Bool

def headerInput (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : RegisterState Header :=
  let s := BernsteinMeshSource.meshRegisterState I hk hl
  ⟨fun r => s.bank (headerCell r), s.held⟩

private def setTwo : List (Instruction Header) := [⟨.add, .one, .one, .two⟩]

def headerBank (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : RegisterState Header :=
  sequenceResult (BernsteinLPDimensions.code I.k I.l) (sequenceResult setTwo (headerInput I hk hl))

private def localRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (StreamAlphabet solver Header) :=
  (withStream solver (RationalRegisters.routine solver setTwo)).followedBy (BernsteinLPDimensions.headersRoutine solver k l)

def stage (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Ambient solver k l) :=
  RoutineTapeEmbedding.routine (wiring solver k l) (localRoutine solver k l)

def machine (solver : KhachiyanBinarySolver) (k l : ℕ) : FinTM2 :=
  SourcePreservingRoutine.machine (Previous solver k l) (stage solver k l) false

private noncomputable def before (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : ∀ k, List (Ambient solver I.k I.l k) :=
  LPCallMachine.joinTapes (BernsteinMeshSource.endpoint solver I hk hl).stk (fun _ => [])

private theorem compatible (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    RoutineTapeEmbedding.tapes (wiring solver I.k I.l) (before solver I hk hl)
      (store solver (headerInput I hk hl) []) = before solver I hk hl := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  rcases t with i | b
  · change (BernsteinMeshSource.endpoint solver I hk hl).stk
      (BernsteinMeshSource.meshTrack ((registerWiring solver fields).tape i)) = _
    rw [BernsteinMeshSource.endpoint_mesh]
    rcases i with i | (r | u)
    · exact (List.map_id _).symm
    · exact (List.map_id _).symm
    · cases u
      rfl
  · cases b <;> rfl

private noncomputable def after (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (lp : EncodedRationalLP) : ∀ k, List (Ambient solver I.k I.l k) :=
  RoutineTapeEmbedding.tapes (wiring solver I.k I.l) (before solver I hk hl)
    (store solver (headerBank I hk hl) (LPStreamAppend.headerBuffer lp))

noncomputable def endpoint (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (lp : EncodedRationalLP) : (machine solver I.k I.l).Cfg :=
  SourcePreservingRoutine.endpoint (Previous solver I.k I.l) (stage solver I.k I.l) false
    (BernsteinMeshSource.endpoint solver I hk hl) (after solver I hk hl lp)

theorem output_exact (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (lp : EncodedRationalLP) :
    (endpoint solver I hk hl lp).stk (.inr false) = LPStreamAppend.headerBuffer lp := by
  have h := RoutineTapeEmbedding.tapes_at (wiring solver I.k I.l) (before solver I hk hl)
    (store solver (headerBank I hk hl) (LPStreamAppend.headerBuffer lp)) (.inr false)
  change _ = (LPStreamAppend.headerBuffer lp).map id at h
  exact h.trans (List.map_id _)

theorem header_register (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (lp : EncodedRationalLP) (r : Header) :
    (endpoint solver I hk hl lp).stk (.inl (BernsteinMeshSource.meshTrack (slot (headerCell r)))) =
      encodeRational ((headerBank I hk hl).bank r) := by
  have h := RoutineTapeEmbedding.tapes_at (wiring solver I.k I.l) (before solver I hk hl)
    (store solver (headerBank I hk hl) (LPStreamAppend.headerBuffer lp)) (.inl (slot r))
  change _ = (encodeRational ((headerBank I hk hl).bank r)).map id at h
  exact h.trans (List.map_id _)

theorem source_preserved (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (lp : EncodedRationalLP) (i : SourceRationalTemplate.RawField I.k I.l) :
    (endpoint solver I hk hl lp).stk (.inl (BernsteinMeshSource.sourceTrack i)) =
      (BernsteinMeshSource.endpoint solver I hk hl).stk (BernsteinMeshSource.sourceTrack i) := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨t, h⟩
  rcases t with j | b
  · exact Sum.inr_ne_inl (Sum.inl.inj h)
  · exact Sum.inr_ne_inl h

def headerTime (solver : KhachiyanBinarySolver) (k l B : ℕ) (lp : EncodedRationalLP) : ℕ :=
  (stepBudget solver (listHeight 1 B) + 1) +
    ((BernsteinLPDimensions.code k l).length *
      stepBudget solver (listHeight (BernsteinLPDimensions.code k l).length (listHeight 1 B)) + 1 +
        ((2 * (encodeSizedNat lp.numVariables).length + 10) + (2 * (encodeSizedNat lp.numConstraints).length + 10)))

/-- Compute and serialize the header from the original binary source using
the actual mesh and arithmetic machines on one shared set of tapes. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) {B S : ℕ} (lp : EncodedRationalLP)
    (fit : BankFits B (BernsteinMeshSource.meshRegisterState I hk hl))
    (one : (BernsteinMeshSource.meshRegisterState I hk hl).bank .one = 1)
    (meshBounds : let mesh := BernsteinMeshSource.sourceMeshes I hk hl; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S)
    (vars : lp.numVariables = ((BernsteinMeshSource.sourceMeshes I hk hl).n + 1) ^ ((I.k - 1) + (I.l - 1)))
    (rows : let mesh := BernsteinMeshSource.sourceMeshes I hk hl
      lp.numConstraints = paddedBernsteinRowCount I.k I.l mesh.n mesh.N mesh.J) :
    EvalsToInTime (machine solver I.k I.l).step (initList (machine solver I.k I.l) I.binaryEncoding)
      (some (endpoint solver I hk hl lp))
      (BernsteinMeshSource.sourceMeshStepBound solver I.k I.l I.binaryEncoding.length S + headerTime solver I.k I.l B lp) := by
  let initial := headerInput I hk hl
  let ready := sequenceResult setTwo initial
  let mesh := BernsteinMeshSource.sourceMeshes I hk hl
  have initialFits : BankFits B initial := ⟨fun r => fit.values (headerCell r), fit.held⟩
  have preparedFits : BankFits (listHeight 1 B) ready := (fixedList_bounds setTwo initial initialFits).2
  have setup := withStreamInTime solver (RationalRegisters.routine solver setTwo) initial ready []
    (fixedListInTime solver setTwo initial initialFits)
  have values := BernsteinMeshRegisters.stages_correct I.k I.l (SourceSlopeLP.slope I hk hl)
    (Nat.clog 2 (I.k * I.l)) I.tolerance
  have degree : ready.bank .degree = (mesh.n : ℚ) := by
    have eq : initial.bank .degree = (mesh.n : ℚ) := values.degree
    simpa [ready, setTwo, sequenceResult_bank, Instruction.execute] using eq
  have grid : ready.bank .grid = (mesh.N : ℚ) := by
    have eq : initial.bank .grid = (mesh.N : ℚ) := values.grid
    simpa [ready, setTwo, sequenceResult_bank, Instruction.execute] using eq
  have directions : ready.bank .directions = (mesh.J : ℚ) := by
    have eq : initial.bank .directions = (mesh.J : ℚ) := values.directions
    simpa [ready, setTwo, sequenceResult_bank, Instruction.execute] using eq
  have one' : ready.bank .one = 1 := by
    have eq : initial.bank .one = 1 := one
    simpa [ready, setTwo, sequenceResult_bank, Instruction.execute] using eq
  have two' : ready.bank .two = 2 := by
    have eq : initial.bank .one = 1 := one
    norm_num [ready, setTwo, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, eq]
  have write := BernsteinLPDimensions.headersInTime solver I.k I.l mesh.n mesh.N mesh.J lp ready degree grid
    directions one' two' preparedFits vars rows
  have together : (localRoutine solver I.k I.l).Runs (store solver initial [])
      (store solver (headerBank I hk hl) (LPStreamAppend.headerBuffer lp)) (headerTime solver I.k I.l B lp) := by
    simpa [localRoutine, headerTime, headerBank, ready, initial, setTwo] using Routine.followedByInTime _ _ setup write
  have lift := RoutineTapeEmbedding.inTime (wiring solver I.k I.l) (localRoutine solver I.k I.l) (before solver I hk hl) together
  rw [compatible] at lift
  exact SourcePreservingRoutine.inTime (Previous solver I.k I.l) (stage solver I.k I.l) false I.binaryEncoding
    (BernsteinMeshSource.endpoint solver I hk hl) (after solver I hk hl lp) (BernsteinMeshSource.endpoint_label solver I hk hl)
    (BernsteinMeshSource.sourceMeshInTime solver I hk hl hlam meshBounds) lift

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinSourceHeaders
