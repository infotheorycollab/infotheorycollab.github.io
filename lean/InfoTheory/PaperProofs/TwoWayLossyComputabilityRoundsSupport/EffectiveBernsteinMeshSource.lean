import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshSourceSetup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourcePreservingRoutine
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinTapeOperandHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInputHeight

/-! # Timed canonical Bernstein meshes from the original source tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource

open StateTransition Turing TimedTransducer RationalRegisters BernsteinMeshRegisters
open SourceRationalTemplate (RawField rawSlot)

private def afterSlope (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Ambient solver k l) :=
  (prepareRoutine solver k l).followedBy (RoutineTapeEmbedding.routine (meshWiring solver k l) (meshRoutine solver))

/-- Source parsing, the exact slope LP, and all three mesh ceilings in one finite machine. -/
def machine (solver : KhachiyanBinarySolver) (k l : ℕ) : FinTM2 :=
  SourcePreservingRoutine.machine (Slope solver k l) (afterSlope solver k l) (.inl (slot .degree))

/-- The final canonical register state used by the next producer stage. -/
def meshRegisterState (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : RegisterState Cell :=
  (stages (loaded I hk hl)).finalBank

theorem machine_finiteAlphabet (solver : KhachiyanBinarySolver) (k l : ℕ)
    (finite : ∀ i, Finite (solver.machine.tm.Γ i)) (i : (machine solver k l).K) :
    Finite ((machine solver k l).Γ i) := by
  rcases i with i | (i | b)
  · exact SourceSlopeLP.compiler_finiteAlphabet solver k l finite i
  · exact sequenceMachine_finiteAlphabet solver ([] : List (Instruction Cell)) .degree finite i
  · exact inferInstanceAs (Finite Bool)

private noncomputable def finalTapes (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : Tapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (meshWiring solver I.k I.l) (ready solver I hk hl)
    (memory solver (meshRegisterState I hk hl))

noncomputable def endpoint (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : (machine solver I.k I.l).Cfg :=
  SourcePreservingRoutine.endpoint (Slope solver I.k I.l) (afterSlope solver I.k I.l)
    (.inl (slot .degree)) (SourceSlopeLP.endpoint solver I hk hl) (finalTapes solver I hk hl)

@[simp] theorem endpoint_label (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : (endpoint solver I hk hl).l = none := rfl

@[simp] theorem endpoint_source (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : RawField I.k I.l) :
    (endpoint solver I hk hl).stk (sourceTrack i) = SourceRationalTemplate.words I i :=
  (RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨_, h⟩ => Sum.inr_ne_inl h)).trans (ready_source solver I hk hl i)

theorem endpoint_mesh (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : Stack solver Cell) :
    (endpoint solver I hk hl).stk (meshTrack i) = memory solver (meshRegisterState I hk hl) i := by
  have h := RoutineTapeEmbedding.tapes_at (meshWiring solver I.k I.l) (ready solver I hk hl)
    (memory solver (meshRegisterState I hk hl)) i
  change (endpoint solver I hk hl).stk (meshTrack i) =
    (memory solver (meshRegisterState I hk hl) i).map id at h
  exact h.trans (List.map_id _)

def sourceMeshes (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : RationalBernsteinMeshes :=
  straightLineBernsteinMeshes I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance

/-- Position of the sign, numerator or denominator of an original penalty. -/
abbrev penaltyTrack {solver : KhachiyanBinarySolver} {k l : ℕ} (i : Fin 2) (j : Fin 3) :
    Track solver k l :=
  sourceTrack (rawSlot (penaltyIndex k l i) j)

theorem endpoint_penalty (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : Fin 2) (j : Fin 3) :
    (endpoint solver I hk hl).stk (penaltyTrack i j) =
      (SourceFixedStorage.rationalWords (if i = 0 then I.D.1 else I.D.2))[j.val]'(j.isLt) := by
  have h := SourceRationalTemplate.rawSlot_word I (penaltyIndex I.k I.l i) j
  rw [penalty_value I i] at h
  exact (endpoint_source solver I hk hl (rawSlot (penaltyIndex I.k I.l i) j)).trans h

/-- The four mesh values are available as canonical encoded words on distinct tapes. -/
theorem endpoint_words (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    let mesh := sourceMeshes I hk hl
    (endpoint solver I hk hl).stk (meshTrack (slot .eta)) = encodeRational mesh.eta ∧
    (endpoint solver I hk hl).stk (meshTrack (slot .degree)) = encodeRational (mesh.n : ℚ) ∧
    (endpoint solver I hk hl).stk (meshTrack (slot .grid)) = encodeRational (mesh.N : ℚ) ∧
    (endpoint solver I hk hl).stk (meshTrack (slot .directions)) = encodeRational (mesh.J : ℚ) := by
  dsimp only
  have h := stages_correct I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance
  simp only [endpoint_mesh, memory, storage_slot]
  exact ⟨congrArg encodeRational h.eta, congrArg encodeRational h.degree,
    congrArg encodeRational h.grid, congrArg encodeRational h.directions⟩

theorem endpoint_degree_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (endpoint solver I hk hl).stk (meshTrack (slot .degree)) =
      encodeRational ((sourceMeshes I hk hl).n : ℚ) :=
  (endpoint_words solver I hk hl).2.1

theorem endpoint_grid_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (endpoint solver I hk hl).stk (meshTrack (slot .grid)) =
      encodeRational ((sourceMeshes I hk hl).N : ℚ) :=
  (endpoint_words solver I hk hl).2.2.1

theorem endpoint_directions_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (endpoint solver I hk hl).stk (meshTrack (slot .directions)) =
      encodeRational ((sourceMeshes I hk hl).J : ℚ) :=
  (endpoint_words solver I hk hl).2.2.2

private def sourceHeight (k l B : ℕ) : ℕ := k * l + 4 * B + 2

private theorem slope_height (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    BernsteinRatHeight (SourceSlopeLP.slope I hk hl) (sourceHeight I.k I.l I.binaryEncoding.length) := by
  obtain ⟨_, hd₁, hd₂, hlam₁, hlam₂, _⟩ := I.binaryInput_heights
  exact rationalBernsteinSourceSlope_height hk hl I.d₁ hd₁ I.d₂ hd₂ I.D hlam₁ hlam₂

private theorem loaded_fits (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    BankFits (sourceHeight I.k I.l I.binaryEncoding.length + literalHeight I.k I.l) (loaded I hk hl) := by
  obtain ⟨_, _, _, _, _, hε⟩ := I.binaryInput_heights
  have hM : BernsteinRatHeight (Nat.clog 2 (I.k * I.l) : ℚ) (I.k * I.l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := I.k * I.l)).le).trans
      (Nat.lt_two_pow_self (n := I.k * I.l)).le
  exact initialBank_fits (slope_height I hk hl) (hM.mono (by unfold sourceHeight; omega))
    (hε.mono (by unfold sourceHeight; omega))

private def prepBound (k l B : ℕ) : ℕ :=
  1 + ((2 * (4 * sourceHeight k l B + 7) + 3) + (3 * B + 17))

private theorem prepSteps_le (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    prepSteps I hk hl ≤ prepBound I.k I.l I.binaryEncoding.length := by
  have hSlope : (slopeWord I hk hl).length ≤ 4 * sourceHeight I.k I.l I.binaryEncoding.length + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (slope_height I hk hl).bitLength_le
  have hTol : (encodeRational I.tolerance).length ≤ I.binaryEncoding.length := by
    rw [← tolerance_value I]
    exact SourceRationalTemplate.fieldValue_word_length I (toleranceIndex I.k I.l)
  have hEmit := TapeTemplate.stepBound_le toleranceTemplate (toleranceWords I)
  rw [tolerance_output, show toleranceTemplate.length = 5 from rfl] at hEmit
  unfold prepSteps prepBound
  omega

/-- The source slope phase, physical field preparation, and mesh arithmetic are
charged to the original input size and the common numeric mesh cap. -/
def sourceMeshStepBound (solver : KhachiyanBinarySolver) (k l B S : ℕ) : ℕ :=
  SourceSlopeLP.stepBound solver k l B +
    (prepBound k l B + meshStepBound solver (sourceHeight k l B + literalHeight k l) S)

set_option maxHeartbeats 1400000 in
/-- Run the actual source-to-mesh machine from the original binary encoding. -/
noncomputable def sourceMeshInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) {S : ℕ}
    (hMesh : let mesh := sourceMeshes I hk hl
      mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    EvalsToInTime (machine solver I.k I.l).step (initList (machine solver I.k I.l) I.binaryEncoding)
      (some (endpoint solver I hk hl)) (sourceMeshStepBound solver I.k I.l I.binaryEncoding.length S) := by
  let B := sourceHeight I.k I.l I.binaryEncoding.length + literalHeight I.k I.l
  let wiring := meshWiring solver I.k I.l
  let evalMesh := RoutineTapeEmbedding.routine wiring (meshRoutine solver)
  have hLoaded : (meshRoutine solver).Runs (memory solver (loaded I hk hl))
      (memory solver (meshRegisterState I hk hl)) (meshStepBound solver B S) :=
    meshInTime solver I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance
      (loaded_fits I hk hl) hMesh
  have hMeshRun : evalMesh.Runs (ready solver I hk hl) (finalTapes solver I hk hl) (meshStepBound solver B S) := by
    have h := RoutineTapeEmbedding.inTime wiring (meshRoutine solver) (ready solver I hk hl) hLoaded
    rw [ready_compatible] at h
    exact h
  have hAfter : (afterSlope solver I.k I.l).Runs (fromSlope solver I hk hl) (finalTapes solver I hk hl)
      (prepSteps I hk hl + meshStepBound solver B S) :=
    Routine.followedByInTime (prepareRoutine solver I.k I.l) evalMesh (prepInTime solver I hk hl) hMeshRun
  have h := SourcePreservingRoutine.inTime (Slope solver I.k I.l) (afterSlope solver I.k I.l)
    (.inl (slot .degree)) I.binaryEncoding (SourceSlopeLP.endpoint solver I hk hl)
    (finalTapes solver I hk hl) (SourceSlopeLP.endpoint_label solver I hk hl)
    (SourceSlopeLP.runInPolynomialTime solver I hk hl hlam) hAfter
  exact enlargeTime h (Nat.add_le_add_left (Nat.add_le_add_right (prepSteps_le I hk hl) _) _)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource
