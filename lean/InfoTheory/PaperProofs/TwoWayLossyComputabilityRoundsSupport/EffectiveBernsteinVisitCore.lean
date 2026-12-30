import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitLoaded
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitMatrix
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalMachine

/-! # Compose the physical preamble and LP solver for an ordered dual-grid visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram TimedTransducer LPFieldProducer
open BernsteinFieldBank.Prefix (dualSourceWidth dualSourceWidth_eq)
open RatePenaltyProducer (Cursor Grid)
open ReducerCanonicalLayout (AxisBank gridFields)
open scoped BigOperators

noncomputable def visitCoreRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    Routine (VisitAlphabet solver k l) :=
  (visitPreambleRoutine solver k l).followedBy
    (RoutineTapeEmbedding.routine (visitBankWiring solver k l) (visitMatrixRoutine solver k l ix iy))

noncomputable def visitCoreTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ) : ℕ :=
  visitPreambleTime solver I (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) +
    visitMatrixTime solver I p (visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I)) ix iy

noncomputable def visitCoreFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    ∀ t, List (VisitAlphabet solver I.k I.l t) :=
  RoutineTapeEmbedding.tapes (visitBankWiring solver I.k I.l)
    (sourceFinish solver I v (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)) (withReply solver s (I.programAt p))

private theorem baseWidth_le_visit (I : RationalTwoWayInput) :
    dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (visitAxisCap I) ≤
      visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I) := by
  let B := dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (visitAxisCap I)
  have size : B ≤ listHeight 1 (RateEnvelopeInput.width (2 * B + 1)) := by
    have grow := le_listHeight RateEnvelopeInput.code.length (2 * B + 1)
    have grow' := le_listHeight 1 (RateEnvelopeInput.width (2 * B + 1))
    exact (show B ≤ 2 * B + 1 by omega).trans (grow.trans grow')
  exact size.trans (visitWidth_dominatesScalars I.k I.l I.binaryEncoding.length (visitAxisCap I))

/-- The exact grid program is generated and solved from the retained binary
source and the loaded grid coordinates. Only the privately wired matrix
registers can be changed by the call. -/
noncomputable def visitCoreInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (hd : 1 ≤ (I.k - 1) + (I.l - 1)) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ₁ : I.tolerance ≤ 1)
    (hp : ∀ z, 0 ≤ I.p z) (hp₁ : ∑ z, I.p z = 1)
    (hx : ∀ x y, 0 ≤ I.d₁ x y) (hy : ∀ x y, 0 ≤ I.d₂ x y)
    (hdiagx : ∀ x, I.d₁ x x = 0) (hdiagy : ∀ y, I.d₂ y y = 0)
    (inGrid : p ∈ (Grid.forInput I).points) (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers)
    {B : ℕ} (ctl : RatePenaltyProducer.Registers gridFields v.registers (Grid.forInput I) B)
    (p₁ : v.registers.bank (gridFields (.inr (.point false))) = p.1)
    (p₂ : v.registers.bank (gridFields (.inr (.point true))) = p.2) :
    Σ s : RegisterState (PhysicalBank I.k I.l),
      (visitCoreRoutine solver I.k I.l ix iy).Runs (initialTapes solver I v) (visitCoreFinish solver I ix iy p v s)
        (visitCoreTime solver I ix iy p) := by
  let hk := Nat.zero_lt_of_lt ix.isLt
  let hl := Nat.zero_lt_of_lt iy.isLt
  let W := visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I)
  let B₀ := dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (visitAxisCap I)
  let base := sourceFinish solver I v hk hl
  let t := visitPreambleBank I hk hl v
  obtain ⟨loaded, input, source⟩ := visitPreamble_loaded solver I v hk hl hd p ctl p₁ p₂
  have prep := visitPreambleInTime solver I v hk hl hD p inGrid ctl p₁ p₂ loaded
  have fit₀ : I.binaryEncoding.length ≤ B₀ ∧ fieldLiteralWidth I.k I.l ≤ B₀ := by
    unfold B₀
    rw [dualSourceWidth_eq]
    unfold RationalTwoWayInput.gridOperandHeight
    omega
  have eps := (visitOperand_heights I inGrid (fieldLiteralWidth I.k I.l + 1)).2.2.mono (baseWidth_le_visit I)
  obtain ⟨pHeight, _, _, _, _, _⟩ := I.binaryInput_heights
  have pWidth (z : Fin I.k × Fin I.l) : BernsteinRatHeight (I.p z) W :=
    (pHeight z).mono (fit₀.1.trans (baseWidth_le_visit I))
  have hGrid : p ∈ I.penaltyGrid :=
    RationalTwoWayInput.solverRequestPoints_mem.mp (by rwa [Grid.forInput_points] at inGrid)
  obtain ⟨s, call⟩ := visitMatrixInTime solver I ix iy p hd hD hγ hγ₁ hp hp₁ hx hy hdiagx hdiagy hGrid
    t input source prep.2.down.1 (fit₀.2.trans (baseWidth_le_visit I)) pWidth eps
  have plugged := RoutineTapeEmbedding.inTime (visitBankWiring solver I.k I.l) _ base call
  exact ⟨s, Routine.followedByInTime _ _ prep.1 plugged⟩

theorem visitCoreFinish_reply (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l) (p : ℚ × ℚ)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (s : RegisterState (PhysicalBank I.k I.l)) :
    visitCoreFinish solver I ix iy p v s (visitTape (originalOutput solver I.k I.l)) =
      (encodeRational (solver.solve (I.programAt p))).map solver.machine.outputAlphabet.symm := by
  let base := sourceFinish solver I v (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt)
  exact (RoutineTapeEmbedding.tapes_at (visitBankWiring solver I.k I.l) base
    (withReply solver s (I.programAt p)) (solverTrack solver solver.machine.tm.k₁)).trans
    ((List.map_id _).trans (reply_word solver s (I.programAt p)))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
