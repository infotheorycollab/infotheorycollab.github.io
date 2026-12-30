import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshLiterals
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding

/-! # Prepare canonical mesh registers from the halted slope machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource

open StateTransition Turing TimedTransducer RationalRegisters BernsteinMeshRegisters
open SourceRationalTemplate (RawField RationalField rawSlot sourceIndex)

abbrev Slope (solver : KhachiyanBinarySolver) (k l : ℕ) := (SourceSlopeLP.compiler solver k l).tm
abbrev Extra (solver : KhachiyanBinarySolver) := Stack solver Cell ⊕ Bool
private abbrev ExtraAlphabet (solver : KhachiyanBinarySolver) :=
  LPCallMachine.Alphabet (Alphabet solver Cell) (fun _ : Bool => Bool)
abbrev Track (solver : KhachiyanBinarySolver) (k l : ℕ) := (Slope solver k l).K ⊕ Extra solver
abbrev Ambient (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  LPCallMachine.Alphabet (Slope solver k l).Γ (ExtraAlphabet solver)
abbrev Tapes (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  ∀ i, List (Ambient solver k l i)

instance extraDecidableEq (solver : KhachiyanBinarySolver) : DecidableEq (Extra solver) := by
  let library : DecidableEq (solver.machine.tm.K ⊕ Unit) :=
    @instDecidableEqSum _ _ solver.machine.tm.kDecidableEq inferInstance
  let primitive : DecidableEq (TapeTemplate.Track Bool ⊕ (solver.machine.tm.K ⊕ Unit)) :=
    @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (Bool ⊕ Bool ⊕ Unit))) library
  let registers : DecidableEq (Stack solver Cell) :=
    @instDecidableEqSum _ _ primitive (inferInstanceAs (DecidableEq (Cell ⊕ Unit)))
  exact @instDecidableEqSum _ _ registers inferInstance

instance extraFintype (solver : KhachiyanBinarySolver) : Fintype (Extra solver) :=
  inferInstanceAs (Fintype (Stack solver Cell ⊕ Bool))

private instance (solver : KhachiyanBinarySolver) (k l : ℕ) : DecidableEq (Track solver k l) :=
  inferInstanceAs (DecidableEq ((Slope solver k l).K ⊕ Extra solver))

private instance (solver : KhachiyanBinarySolver) (k l : ℕ) : Fintype (Track solver k l) := by
  letI := (Slope solver k l).kFin
  infer_instance

abbrev meshTrack {solver : KhachiyanBinarySolver} {k l : ℕ} (i : Stack solver Cell) :
    Track solver k l := .inr (.inl i)

abbrev sourceTrack {solver : KhachiyanBinarySolver} {k l : ℕ} (i : RawField k l) :
    Track solver k l := .inl (.inl (.inl (sourceIndex i)))

private abbrev spareTrack {solver : KhachiyanBinarySolver} {k l : ℕ} (b : Bool) :
    Track solver k l := .inr (.inr b)

def meshWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (Alphabet solver Cell) (Ambient solver k l) where
  tape := ⟨meshTrack, fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  alphabet _ := Equiv.refl _

/-- The two penalty parameters immediately follow the three original tables. -/
def penaltyIndex (k l : ℕ) (i : Fin 2) : RationalField k l :=
  ⟨k * l + k * k + l * l + i.val, by unfold SourceRationalTemplate.payloadCount; have := i.isLt; omega⟩

theorem penalty_value (I : RationalTwoWayInput) (i : Fin 2) :
    SourceRationalTemplate.fieldValue I (penaltyIndex I.k I.l i) = if i = 0 then I.D.1 else I.D.2 := by
  have h : (ArithmeticWork.sourcePayload I)[(penaltyIndex I.k I.l i).val]? =
      some (if i = 0 then I.D.1 else I.D.2) := by
    simp only [ArithmeticWork.sourcePayload, penaltyIndex, List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
    have h₁ : I.k * I.l + I.k * I.k + I.l * I.l + i.val - I.k * I.l =
        I.k * I.k + I.l * I.l + i.val := by omega
    rw [h₁, List.getElem?_append_right (by simp; omega), List.length_ofFn]
    have h₂ : I.k * I.k + I.l * I.l + i.val - I.k * I.k = I.l * I.l + i.val := by omega
    rw [h₂, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    fin_cases i <;> rfl
  have hi : (penaltyIndex I.k I.l i).val < (ArithmeticWork.sourcePayload I).length := by
    rw [← SourceRationalTemplate.payloadCount_eq]
    exact (penaltyIndex I.k I.l i).isLt
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

def toleranceIndex (k l : ℕ) : RationalField k l :=
  ⟨k * l + k * k + l * l + 2, by unfold SourceRationalTemplate.payloadCount; omega⟩

theorem tolerance_value (I : RationalTwoWayInput) :
    SourceRationalTemplate.fieldValue I (toleranceIndex I.k I.l) = I.tolerance := by
  have h : (ArithmeticWork.sourcePayload I)[(toleranceIndex I.k I.l).val]? = some I.tolerance := by
    simp only [ArithmeticWork.sourcePayload, toleranceIndex, List.append_assoc]
    rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
    have h₁ : I.k * I.l + I.k * I.k + I.l * I.l + 2 - I.k * I.l = I.k * I.k + I.l * I.l + 2 := by omega
    rw [h₁, List.getElem?_append_right (by simp; omega), List.length_ofFn]
    have h₂ : I.k * I.k + I.l * I.l + 2 - I.k * I.k = I.l * I.l + 2 := by omega
    rw [h₂, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
    rfl
  have hi : (toleranceIndex I.k I.l).val < (ArithmeticWork.sourcePayload I).length := by
    rw [← SourceRationalTemplate.payloadCount_eq]
    exact (toleranceIndex I.k I.l).isLt
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private def toleranceTrack (solver : KhachiyanBinarySolver) (k l : ℕ) :
    TapeTemplate.Track (Fin 3) → Track solver k l
  | .inl i => sourceTrack (rawSlot (toleranceIndex k l) i)
  | .inr (.inl b) => spareTrack b
  | .inr (.inr _) => meshTrack (slot .tolerance)

private theorem toleranceTrack_injective (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Function.Injective (toleranceTrack solver k l) := by
  intro a b h
  rcases a with i | (p | u) <;> rcases b with j | (q | v)
  · have he : rawSlot (toleranceIndex k l) i = rawSlot (toleranceIndex k l) j :=
      Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))))
    exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  all_goals simp [toleranceTrack] at h ⊢ <;> exact h

private def toleranceWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (fun _ : TapeTemplate.Track (Fin 3) => Bool) (Ambient solver k l) where
  tape := ⟨toleranceTrack solver k l, toleranceTrack_injective solver k l⟩
  alphabet i := by
    rcases i with j | (b | u) <;> exact Equiv.refl Bool

def toleranceTemplate : List (TapeTemplate.Piece (Fin 3)) :=
  [.copy 0, .lengthPrefix 1, .copy 1, .lengthPrefix 2, .copy 2]

def toleranceWords (I : RationalTwoWayInput) (j : Fin 3) : List Bool :=
  SourceRationalTemplate.words I (rawSlot (toleranceIndex I.k I.l) j)

theorem tolerance_output (I : RationalTwoWayInput) :
    TapeTemplate.output toleranceTemplate (toleranceWords I) = encodeRational I.tolerance := by
  have raw (j : Fin 3) :
      toleranceWords I j = (SourceFixedStorage.rationalWords I.tolerance)[j.val]'(j.isLt) := by
    rw [← tolerance_value I]
    exact SourceRationalTemplate.rawSlot_word I (toleranceIndex I.k I.l) j
  have hs : toleranceWords I 0 = [decide (I.tolerance.num < 0)] := raw 0
  have hn : toleranceWords I 1 = Computability.encodeNat I.tolerance.num.natAbs := raw 1
  have hd : toleranceWords I 2 = Computability.encodeNat I.tolerance.den := raw 2
  simp only [toleranceTemplate, TapeTemplate.output, List.flatMap_cons, List.flatMap_nil, TapeTemplate.Piece.copy,
    TapeTemplate.Piece.lengthPrefix, TapeTemplate.Piece.output, hs, hn, hd, TapeTemplate.unaryLengthPrefix,
    List.map_const', List.append_nil, encodeRational, encodeSizedNat, List.append_assoc, List.cons_append,
    List.nil_append]

private def emitTolerance : Routine (fun _ : TapeTemplate.Track (Fin 3) => Bool) where
  Label := TapeTemplate.Label toleranceTemplate.length
  State := TapeTemplate.Local
  entry := (TapeTemplate.machine toleranceTemplate).main
  initialState := (none, false)
  finalState := (none, false)
  code := (TapeTemplate.machine toleranceTemplate).m

private def slopeCopy (solver : KhachiyanBinarySolver) (k l : ℕ) :
    SolverResultTransfer.Layout (Ambient solver k l) where
  source := .inl (Slope solver k l).k₁
  destination := meshTrack (slot .slope)
  scratch := spareTrack false
  source_ne_destination := Sum.inl_ne_inr
  source_ne_scratch := Sum.inl_ne_inr
  destination_ne_scratch := fun h => Sum.inl_ne_inr (Sum.inr.inj h)
  sourceAlphabet := solver.machine.outputAlphabet
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

abbrev slopeWord (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :=
  encodeRational (SourceSlopeLP.slope I hk hl)

def fromSlope (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : Tapes solver I.k I.l :=
  LPCallMachine.joinTapes (SourceSlopeLP.endpoint solver I hk hl).stk (fun _ => [])

private noncomputable def seeded (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : Tapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (meshWiring solver I.k I.l) (fromSlope solver I hk hl)
    (literalTapes solver I.k I.l)

private noncomputable def withSlope (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : Tapes solver I.k I.l :=
  SolverResultTransfer.tapes (slopeCopy solver I.k I.l) (seeded solver I hk hl)
    (slopeWord I hk hl) (slopeWord I hk hl) []

noncomputable def ready (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : Tapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (toleranceWiring solver I.k I.l) (withSlope solver I hk hl)
    (TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk

private theorem seeded_mesh (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : Stack solver Cell) :
    seeded solver I hk hl (meshTrack i) = literalTapes solver I.k I.l i := by
  have h := RoutineTapeEmbedding.tapes_at (meshWiring solver I.k I.l) (fromSlope solver I hk hl)
    (literalTapes solver I.k I.l) i
  change seeded solver I hk hl (meshTrack i) = (literalTapes solver I.k I.l i).map id at h
  simpa only [List.map_id] using h

private theorem seeded_source (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : (Slope solver I.k I.l).K) :
    seeded solver I hk hl (.inl i) = (SourceSlopeLP.endpoint solver I hk hl).stk i :=
  RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨_, h⟩ => Sum.inr_ne_inl h)

private theorem seeded_spare (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (b : Bool) : seeded solver I hk hl (spareTrack b) = [] :=
  RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨_, h⟩ => Sum.inl_ne_inr (Sum.inr.inj h))

private theorem copied_source (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : (Slope solver I.k I.l).K) :
    withSlope solver I hk hl (.inl i) = (SourceSlopeLP.endpoint solver I hk hl).stk i := by
  by_cases hi : i = (Slope solver I.k I.l).k₁
  · subst i
    have h : (SourceSlopeLP.endpoint solver I hk hl).stk (Slope solver I.k I.l).k₁ =
        (slopeWord I hk hl).map solver.machine.outputAlphabet.symm := by
      change (haltList solver.machine.tm ((slopeWord I hk hl).map solver.machine.outputAlphabet.symm)).stk
        solver.machine.tm.k₁ = _
      rw [TimedTransducer.halt_stacks, TimedTransducer.isolatedStack_at]
    rw [h]
    exact SolverResultTransfer.tapes_source (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) (slopeWord I hk hl) []
  · exact (SolverResultTransfer.tapes_other (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) (slopeWord I hk hl) [] (fun h => hi (Sum.inl.inj h))
      Sum.inl_ne_inr Sum.inl_ne_inr).trans (seeded_source solver I hk hl i)

private theorem copied_spare (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (b : Bool) : withSlope solver I hk hl (spareTrack b) = [] := by
  cases b
  · exact SolverResultTransfer.tapes_scratch (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) (slopeWord I hk hl) []
  · exact (SolverResultTransfer.tapes_other (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) (slopeWord I hk hl) [] Sum.inr_ne_inl
      (fun h => Sum.inr_ne_inl (Sum.inr.inj h))
      (fun h => (by decide : true ≠ false) (Sum.inr.inj (Sum.inr.inj h)))).trans (seeded_spare solver I hk hl true)

private theorem copied_mesh_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) {i : Stack solver Cell} (h : i ≠ slot .slope) :
    withSlope solver I hk hl (meshTrack i) = literalTapes solver I.k I.l i :=
  (SolverResultTransfer.tapes_other (slopeCopy solver I.k I.l) (seeded solver I hk hl)
    (slopeWord I hk hl) (slopeWord I hk hl) [] Sum.inr_ne_inl (fun he => h (Sum.inl.inj (Sum.inr.inj he))) (fun he => Sum.inl_ne_inr (Sum.inr.inj he))).trans
      (seeded_mesh solver I hk hl i)

private theorem copied_raw (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : RawField I.k I.l) :
    withSlope solver I hk hl (sourceTrack i) = SourceRationalTemplate.words I i :=
  (copied_source solver I hk hl (.inl (.inl (sourceIndex i)))).trans
    (SourceSlopeLP.endpoint_source solver I hk hl i)

private theorem seed_compatible (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    RoutineTapeEmbedding.tapes (meshWiring solver I.k I.l) (fromSlope solver I hk hl)
      (blank solver) = fromSlope solver I hk hl :=
  RoutineTapeEmbedding.tapes_eq_of_compatible _ _ _ (fun _ => rfl)

private theorem beforeCopy_eq_seeded (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    SolverResultTransfer.tapes (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) [] [] = seeded solver I hk hl := by
  have hSource : seeded solver I hk hl (slopeCopy solver I.k I.l).source =
      (slopeWord I hk hl).map (slopeCopy solver I.k I.l).sourceAlphabet.symm := by
    change seeded solver I hk hl (.inl (Slope solver I.k I.l).k₁) =
      (slopeWord I hk hl).map solver.machine.outputAlphabet.symm
    rw [seeded_source]
    change (haltList solver.machine.tm ((slopeWord I hk hl).map solver.machine.outputAlphabet.symm)).stk
      solver.machine.tm.k₁ = _
    rw [TimedTransducer.halt_stacks, TimedTransducer.isolatedStack_at]
  have hTarget : seeded solver I hk hl (slopeCopy solver I.k I.l).destination = [] := by
    change seeded solver I hk hl (meshTrack (slot .slope)) = []
    rw [seeded_mesh, literalTapes_slot]
    simp [literalWord]
  have hSpare : seeded solver I hk hl (slopeCopy solver I.k I.l).scratch = [] := seeded_spare solver I hk hl false
  funext i
  by_cases hs : i = (slopeCopy solver I.k I.l).source
  · subst i
    exact (SolverResultTransfer.tapes_source (slopeCopy solver I.k I.l) (seeded solver I hk hl)
      (slopeWord I hk hl) [] []).trans hSource.symm
  · by_cases ht : i = (slopeCopy solver I.k I.l).destination
    · subst i
      exact (SolverResultTransfer.tapes_destination (slopeCopy solver I.k I.l) (seeded solver I hk hl)
        (slopeWord I hk hl) [] []).trans hTarget.symm
    · by_cases hw : i = (slopeCopy solver I.k I.l).scratch
      · subst i
        exact (SolverResultTransfer.tapes_scratch (slopeCopy solver I.k I.l) (seeded solver I hk hl)
          (slopeWord I hk hl) [] []).trans hSpare.symm
      · exact SolverResultTransfer.tapes_other (slopeCopy solver I.k I.l) (seeded solver I hk hl)
          (slopeWord I hk hl) [] [] hs ht hw

private theorem beforeTolerance_eq_copied (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    RoutineTapeEmbedding.tapes (toleranceWiring solver I.k I.l) (withSlope solver I hk hl)
      (TapeTemplate.initial toleranceTemplate (toleranceWords I)).stk = withSlope solver I hk hl := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro key
  rcases key with i | (b | u)
  · change withSlope solver I hk hl (sourceTrack (rawSlot (toleranceIndex I.k I.l) i)) =
      (toleranceWords I i).map id
    rw [List.map_id]
    exact copied_raw solver I hk hl (rawSlot (toleranceIndex I.k I.l) i)
  · cases b
    · exact copied_spare solver I hk hl false
    · exact copied_spare solver I hk hl true
  · have h : withSlope solver I hk hl (meshTrack (slot .tolerance)) = [] := by
      rw [copied_mesh_other solver I hk hl
        (fun h => Cell.noConfusion (Sum.inl.inj (Sum.inr.inj h))), literalTapes_slot]
      simp [literalWord]
    exact h

theorem ready_source (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : RawField I.k I.l) :
    ready solver I hk hl (sourceTrack i) = SourceRationalTemplate.words I i := by
  by_cases hi : ∃ j : Fin 3, rawSlot (toleranceIndex I.k I.l) j = i
  · obtain ⟨j, rfl⟩ := hi
    have h := RoutineTapeEmbedding.tapes_at (toleranceWiring solver I.k I.l) (withSlope solver I hk hl)
      (TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk (.inl j)
    change ready solver I hk hl (sourceTrack (rawSlot (toleranceIndex I.k I.l) j)) =
      ((TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk
        (.inl j)).map id at h
    rw [TapeTemplate.finished_field] at h
    exact h.trans (List.map_id _)
  · have hn : ¬ ∃ j, (toleranceWiring solver I.k I.l).tape j = sourceTrack i := by
      rintro ⟨j, h⟩
      rcases j with j | (b | u)
      · apply hi
        refine ⟨j, ?_⟩
        exact Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))))
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
    exact (RoutineTapeEmbedding.tapes_other _ _ _ hn).trans (copied_raw solver I hk hl i)

private theorem ready_mesh_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) {i : Stack solver Cell} (hi : i ≠ slot .tolerance) :
    ready solver I hk hl (meshTrack i) = withSlope solver I hk hl (meshTrack i) := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨j, h⟩
  rcases j with j | (b | u)
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl (Sum.inr.inj h)
  · exact hi (Sum.inl.inj (Sum.inr.inj h.symm))

def loaded (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    RegisterState Cell :=
  RegisterState.loaded (initialBank I.k I.l (SourceSlopeLP.slope I hk hl)
    (Nat.clog 2 (I.k * I.l) : ℚ) I.tolerance)

private theorem ready_registers (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : Stack solver Cell) :
    ready solver I hk hl (meshTrack i) = memory solver (loaded I hk hl) i := by
  rcases i with j | (r | u)
  · rw [ready_mesh_other solver I hk hl Sum.inl_ne_inr, copied_mesh_other solver I hk hl Sum.inl_ne_inr,
      literalTapes_arithmetic]
    rcases j with (side | extra) | (j | u)
    · rfl
    · rfl
    · simp [memory, storage, arithmeticStorage, TimedTransducer.isolatedStack, loaded, RegisterState.loaded]
    · rfl
  · by_cases hTol : r = .tolerance
    · subst r
      have h := RoutineTapeEmbedding.tapes_at (toleranceWiring solver I.k I.l) (withSlope solver I hk hl)
        (TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk
        (.inr (.inr ()))
      change ready solver I hk hl (meshTrack (slot .tolerance)) =
        ((TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk
          TapeTemplate.outputTape).map id at h
      rw [TapeTemplate.finished_output] at h
      exact h.trans (List.map_id _)
    · rw [ready_mesh_other solver I hk hl (fun e => hTol (Sum.inl.inj (Sum.inr.inj e)))]
      by_cases hSlope : r = .slope
      · subst r
        have h := SolverResultTransfer.tapes_destination (slopeCopy solver I.k I.l) (seeded solver I hk hl)
          (slopeWord I hk hl) (slopeWord I hk hl) []
        change withSlope solver I hk hl (meshTrack (slot .slope)) = (slopeWord I hk hl).map id at h
        simpa only [List.map_id, memory, storage_slot, loaded, RegisterState.loaded, initialBank] using h
      · rw [copied_mesh_other solver I hk hl (fun e => hSlope (Sum.inl.inj (Sum.inr.inj e))),
          literalTapes_slot, literalBankValues _ _ _ _ hSlope hTol]
        rfl
  · rw [ready_mesh_other solver I hk hl (fun e => Sum.inr_ne_inl (Sum.inr.inj e)),
      copied_mesh_other solver I hk hl (fun e => Sum.inr_ne_inl (Sum.inr.inj e))]
    rfl

/-- Write the fixed mesh constants, copy the returned slope, and encode the original
tolerance without consuming the stored source data. -/
def prepareRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Ambient solver k l) :=
  (RoutineTapeEmbedding.routine (meshWiring solver k l) (literalRoutine solver k l)).followedBy
    ((copyRoutine (slopeCopy solver k l)).followedBy
      (RoutineTapeEmbedding.routine (toleranceWiring solver k l) emitTolerance))

def prepSteps (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : ℕ :=
  1 + ((2 * (slopeWord I hk hl).length + 3) + TapeTemplate.stepBound toleranceTemplate (toleranceWords I))

noncomputable def prepInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (prepareRoutine solver I.k I.l).Runs (fromSlope solver I hk hl) (ready solver I hk hl) (prepSteps I hk hl) := by
  have hLiterals := RoutineTapeEmbedding.inTime (meshWiring solver I.k I.l)
    (literalRoutine solver I.k I.l) (fromSlope solver I hk hl) (literalInTime solver I.k I.l)
  rw [seed_compatible] at hLiterals
  have hCopy := copyInTime (slopeCopy solver I.k I.l) (seeded solver I hk hl) (slopeWord I hk hl) []
  rw [beforeCopy_eq_seeded] at hCopy
  simp only [List.length_nil, Nat.zero_add] at hCopy
  have hEmit := TapeTemplate.outputsInTime toleranceTemplate (toleranceWords I)
  rw [tolerance_output] at hEmit
  have hR : emitTolerance.Runs (TapeTemplate.initial toleranceTemplate (toleranceWords I)).stk
      (TapeTemplate.finished toleranceTemplate (toleranceWords I) (encodeRational I.tolerance)).stk
      (TapeTemplate.stepBound toleranceTemplate (toleranceWords I)) := hEmit
  have hEncode := RoutineTapeEmbedding.inTime (toleranceWiring solver I.k I.l) emitTolerance
    (withSlope solver I hk hl) hR
  rw [beforeTolerance_eq_copied] at hEncode
  exact Routine.followedByInTime _ _ hLiterals (Routine.followedByInTime _ _ hCopy hEncode)

/-- The preparation routine writes exactly the canonical initial mesh bank. -/
theorem ready_compatible (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    RoutineTapeEmbedding.tapes (meshWiring solver I.k I.l) (ready solver I hk hl)
      (memory solver (loaded I hk hl)) = ready solver I hk hl := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro i
  change ready solver I hk hl (meshTrack i) = (memory solver (loaded I hk hl) i).map id
  rw [List.map_id]
  exact ready_registers solver I hk hl i

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource
