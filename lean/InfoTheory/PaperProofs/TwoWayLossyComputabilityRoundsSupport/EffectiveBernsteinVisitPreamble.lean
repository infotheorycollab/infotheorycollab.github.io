import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitAxisCopy
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinVisitScalars

/-! # Time the original source, grid word, slope, and width preamble of one visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open RationalRegisters BernsteinFieldProgram TimedTransducer LPFieldProducer
open BernsteinFieldBank.Prefix (dualSourceWidth dualSourceWidth_eq sourceWidth_formula)
open RatePenaltyProducer (Cursor Grid)
open ReducerCanonicalLayout (AxisBank gridFields)

private noncomputable def visitStage (solver : KhachiyanBinarySolver) (k l : ℕ)
    (r : Routine (RationalRegisters.Alphabet solver (PhysicalBank k l))) :
    Routine (VisitAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (visitBankWiring solver k l) (withStream solver r)

private noncomputable def visitStageInTime (solver : KhachiyanBinarySolver) {k l : ℕ}
    (r : Routine (RationalRegisters.Alphabet solver (PhysicalBank k l))) (base : ∀ t, List (VisitAlphabet solver k l t))
    (s u : RegisterState (PhysicalBank k l)) {time : ℕ} (run : r.Runs (memory solver s) (memory solver u) time) :
    (visitStage solver k l r).Runs (withBank solver base s []) (withBank solver base u []) time :=
  RoutineTapeEmbedding.inTime (visitBankWiring solver k l) (withStream solver r) base (withStreamInTime solver r s u [] run)

noncomputable def visitPreambleRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (VisitAlphabet solver k l) :=
  (visitSourceRoutine solver k l).followedBy
    ((visitStage solver k l (visitDmaxRoutine solver k l)).followedBy
      ((visitAxisCopyRoutine solver k l).followedBy
        ((visitStage solver k l (visitScalarsRoutine solver k l)).followedBy
          (visitStage solver k l (visitWidthRoutine solver k l)))))

private def baseWidth (I : RationalTwoWayInput) : ℕ :=
  dualSourceWidth I.k I.l (fieldLiteralWidth I.k I.l + 1) I.binaryEncoding.length (visitAxisCap I)

noncomputable def visitPreambleTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) : ℕ :=
  let B := baseWidth I
  let afterMax := 2 * B + 1
  let afterScalars := listHeight 1 (RateEnvelopeInput.width afterMax)
  let W := visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I)
  (2 * I.binaryEncoding.length + 3 + originalSetupTime solver I hk hl) +
    (visitDmaxTime solver I.k I.l B +
      ((4 * (3 * (4 * afterMax + 7) + 3) + 1) +
        (visitScalarsTime solver afterMax + visitWidthTime solver I.k I.l afterScalars W)))

noncomputable def visitPreambleBank (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) : RegisterState (PhysicalBank I.k I.l) :=
  visitWidthState (visitScalarsState (visitAxisCopyState v.registers (visitDmaxResult I (initialBank I hk hl))))

private theorem baseWidth_ge (I : RationalTwoWayInput) :
    initialWidth I.k I.l I.binaryEncoding.length ≤ baseWidth I := by
  unfold initialWidth baseWidth
  rw [sourceWidth_formula, dualSourceWidth_eq]
  unfold RationalTwoWayInput.gridOperandHeight
  omega

private theorem baseWidth_count (I : RationalTwoWayInput) (side : Bool) :
    (Grid.forInput I).count side ≤ baseWidth I := by
  have hCount : (Grid.forInput I).count side ≤ visitAxisCap I := by
    cases side <;> unfold visitAxisCap <;> omega
  unfold baseWidth
  rw [dualSourceWidth_eq]
  unfold RationalTwoWayInput.gridOperandHeight
  omega

private theorem baseWidth_alphabet (I : RationalTwoWayInput) :
    I.k * I.l ≤ baseWidth I ∧ 3 ≤ baseWidth I := by
  unfold baseWidth
  rw [dualSourceWidth_eq]
  unfold RationalTwoWayInput.gridOperandHeight
  omega

/-- The private program has prepared the full arithmetic bank from one
original input word, the exact current penalty words and the two axis counts. -/
noncomputable def visitPreambleInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (v : Cursor (AxisBank I.k I.l) RateReplyClient.Buffers) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (p : ℚ × ℚ) (hp : p ∈ (Grid.forInput I).points)
    {B : ℕ} (ctl : RatePenaltyProducer.Registers gridFields v.registers (Grid.forInput I) B)
    (p₁ : v.registers.bank (gridFields (.inr (.point false))) = p.1)
    (p₂ : v.registers.bank (gridFields (.inr (.point true))) = p.2)
    (load : BernsteinAffineHeight.Loaded (physicalHeight I.k I.l).arithmetic
      (visitScalarsState (visitAxisCopyState v.registers (visitDmaxResult I (initialBank I hk hl))))
      I.binaryEncoding.length (visitAxisCap I)) :
    let W := visitWidth I.k I.l I.binaryEncoding.length (visitAxisCap I)
    let t := visitPreambleBank I hk hl v
    let base := sourceFinish solver I v hk hl
    (visitPreambleRoutine solver I.k I.l).Runs (initialTapes solver I v) (withBank solver base t [])
      (visitPreambleTime solver I hk hl) ×
    PLift (BankFits W t ∧ t.bank (BernsteinTerminalSetup.sourceHeight (physicalTerminal I.k I.l)) = (W : ℚ)) := by
  intro W t base
  let b := baseWidth I
  let s := initialBank I hk hl
  let m := visitDmaxResult I s
  let c := visitAxisCopyState v.registers m
  let e := visitScalarsState c
  have fit := (initialBank_fits I hk hl (fieldLiteralWidth I.k I.l + 1)).mono (baseWidth_ge I)
  have source := visitSourceInTime solver I v hk hl hD
  have maximum := visitDmaxInTime solver I s fit (initialWidth_loaded I hk hl).right (initialBank_source I hk hl)
  have maxRun := visitStageInTime solver _ base s m maximum.1
  have pWords := visitOperand_heights I hp (fieldLiteralWidth I.k I.l + 1)
  have spare : b ≤ 2 * b + 1 := by omega
  have penalty (side : Bool) :
      BernsteinRatHeight (v.registers.bank (gridFields (.inr (.point side)))) (2 * b + 1) := by
    cases side
    · rw [p₁]
      exact pWords.1.mono spare
    · rw [p₂]
      exact pWords.2.1.mono spare
  have count (side : Bool) :
      BernsteinRatHeight (v.registers.bank (gridFields (.inl (.count side)))) (2 * b + 1) := by
    rw [ctl.parameter]
    apply BernsteinRatHeight.natCast
    exact ((baseWidth_count I side).trans (show b ≤ 2 * b + 1 by omega)).trans Nat.lt_two_pow_self.le
  obtain ⟨copyFit, copyClock⟩ := visitAxisCopyBounds v.registers m maximum.2.down.1 penalty count
  have copy := enlargeTime (visitAxisCopyInTime solver I v hk hl m) copyClock
  have bFacts := baseWidth_alphabet I
  have scalar := visitScalarsInTime solver c copyFit (bFacts.1.trans (by omega)) (bFacts.2.trans (by omega))
  have scalarRun := visitStageInTime solver _ base c e scalar.1
  have width := visitWidthInTime solver e load scalar.2.down
    (visitWidth_dominatesScalars I.k I.l I.binaryEncoding.length (visitAxisCap I))
  have widthRun := visitStageInTime solver _ base e t width.1
  have finish := Routine.followedByInTime _ _ maxRun
    (Routine.followedByInTime _ _ copy (Routine.followedByInTime _ _ scalarRun widthRun))
  rw [sourceFinish_withBank] at finish
  exact ⟨Routine.followedByInTime _ _ source finish, width.2⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
