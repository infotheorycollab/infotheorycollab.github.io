import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSourcePrecision
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogHeight

/-! # Timed precision and endpoint-width preamble for the cut-set entropy fold -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCutSetPreparation

open RationalRegisters
open ReducerSourcePrecision (Field precisionFields termInstruction)
open ReducerNormalizedLog (WidthField widthInstructions)

variable {R : Type} [DecidableEq R] [Fintype R]

/-- Both source preambles run on the same physically loaded canonical bank. -/
def routine (solver : KhachiyanBinarySolver) (source : Field ↪ R) (width : WidthField ↪ R) :
    Routine (Alphabet solver R) :=
  ((RationalRegisters.routine solver (ReducerSourcePrecision.instructions source)).followedBy
    (ReducerPrecisionExecution.precisionRoutine solver (precisionFields source))).followedBy
    ((compileInstruction solver (termInstruction source)).followedBy
      (RationalRegisters.routine solver (widthInstructions width)))

def withTerms (source : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) : RegisterState R :=
  (ReducerSourcePrecision.precisionResult source s I).next (termInstruction source)

def result (source : Field ↪ R) (width : WidthField ↪ R) (s : RegisterState R)
    (I : RationalTwoWayInput) : RegisterState R :=
  sequenceResult (widthInstructions width) (withTerms source s I)

omit [Fintype R] in
theorem withTerms_preserves (source : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) {f : R}
    (hInit : ∀ i ∈ ReducerSourcePrecision.instructions source, f ≠ i.destination)
    (hRatio : f ≠ source .ratio) (hCount : f ≠ source .precision) (hFlag : f ≠ source .difference)
    (hTerms : f ≠ source .termCount) :
    (withTerms source s I).bank f = s.bank f := by
  change (termInstruction source).execute (ReducerSourcePrecision.precisionResult source s I).bank f = _
  rw [Instruction.execute_other _ _ hTerms]
  exact ReducerSourcePrecision.precisionResult_other source s I hInit hRatio hCount hFlag

omit [Fintype R] in
theorem result_preserves (source : Field ↪ R) (width : WidthField ↪ R) (s : RegisterState R)
    (I : RationalTwoWayInput) {f : R}
    (hInit : ∀ i ∈ ReducerSourcePrecision.instructions source, f ≠ i.destination)
    (hRatio : f ≠ source .ratio) (hCount : f ≠ source .precision) (hFlag : f ≠ source .difference)
    (hTerms : f ≠ source .termCount) (hWidth : ∀ i ∈ widthInstructions width, f ≠ i.destination) :
    (result source width s I).bank f = s.bank f := by
  unfold result
  rw [sequenceResult_other _ _ _ hWidth]
  exact withTerms_preserves source s I hInit hRatio hCount hFlag hTerms

omit [Fintype R] in
theorem withTerms_term (source : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hTwo : s.bank (source .two) = 2) :
    (withTerms source s I).bank (source .termCount) = (binaryPrecision (I.tolerance / 32) + 2 : ℕ) := by
  apply ReducerSourcePrecision.termInstruction_value source s I
  refine (ReducerSourcePrecision.precisionResult_other source s I ?_ ?_ ?_ ?_).trans hTwo
  · intro i hi
    simp only [ReducerSourcePrecision.instructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact source.injective.ne (by decide)
  all_goals exact source.injective.ne (by decide)

omit [Fintype R] in
theorem withTerms_height (source : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hLength : s.bank (source .inputLength) = I.binaryEncoding.length)
    (hSize : s.bank (source .alphabetSize) = (I.k * I.l : ℕ))
    (hOne : s.bank (source .one) = 1) (hTwo : s.bank (source .two) = 2)
    (hEight : s.bank (source .eight) = 8) :
    (withTerms source s I).bank (source .height) = I.cutSetWordHeight := by
  change (termInstruction source).execute (ReducerSourcePrecision.precisionResult source s I).bank (source .height) = _
  rw [Instruction.execute_other _ _ (source.injective.ne (by decide : Field.height ≠ .termCount))]
  exact ReducerSourcePrecision.precisionResult_height source s I hLength hSize hOne hTwo hEight

omit [Fintype R] in
theorem result_terms (source : Field ↪ R) (width : WidthField ↪ R) (s : RegisterState R)
    (I : RationalTwoWayInput) (linked : width .terms = source .termCount) (hTwo : s.bank (source .two) = 2) :
    (result source width s I).bank (width .terms) = (binaryPrecision (I.tolerance / 32) + 2 : ℕ) := by
  unfold result
  rw [sequenceResult_other _ _ _ (by
    intro i hi
    simp only [widthInstructions, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a <;> subst i <;> exact width.injective.ne (by decide))]
  rw [linked, withTerms_term source s I hTwo]

def ratioHeight (B : ℕ) : ℕ := 64 * (B + 1)
def precisionHeight (B : ℕ) : ℕ := 2 * ratioHeight B + 1
def termsHeight (B : ℕ) : ℕ := precisionHeight B + precisionHeight B + 1
def finalHeight (B : ℕ) : ℕ := 32768 * (termsHeight B + 1)

def timeBudget (solver : KhachiyanBinarySolver) (N B : ℕ) : ℕ :=
  ((6 * stepBudget solver (ratioHeight B) + 1) +
    (N * (3 * stepBudget solver (16 * ratioHeight B + 16) + 3) + 2)) +
    (stepBudget solver (precisionHeight B) + (15 * stepBudget solver (finalHeight B) + 1))

/-- The precision loop has at most the stored encoded input length plus five
visits. Both circuits retain polynomial canonical operand widths. -/
def inTime (solver : KhachiyanBinarySolver) (source : Field ↪ R) (width : WidthField ↪ R)
    (s : RegisterState R) (I : RationalTwoWayInput) {B : ℕ} (fit : BankFits B s)
    (hTol : s.bank (source .tolerance) = I.tolerance) (hScale : s.bank (source .thirtyTwo) = 32)
    (hOne : s.bank (source .one) = 1) (hCount : s.bank (source .precision) = 0) (hγ : 0 < I.tolerance) :
    (routine solver source width).Runs (memory solver s) (memory solver (result source width s I))
      (timeBudget solver (I.binaryEncoding.length + 5) B) ×
    PLift (BankFits (finalHeight B) (result source width s I)) := by
  have first := ReducerSourcePrecision.precisionInTime solver source s I fit.values fit.held hTol hScale hOne hCount hγ
  have pFit : BankFits (precisionHeight B) (ReducerSourcePrecision.precisionResult source s I) :=
    ReducerSourcePrecision.precisionResult_fits source s I fit hTol hScale hγ
  have middle := ReducerSourcePrecision.termInstructionInTime solver source _ (pFit.instruction (termInstruction source))
  have tFit : BankFits (termsHeight B) (withTerms source s I) := pFit.next (termInstruction source)
  have last := ReducerNormalizedLog.widthInstructionsInTime solver width (withTerms source s I) tFit.values tFit.held
  have all := Routine.followedByInTime _ _ first (Routine.followedByInTime _ _ middle last)
  have hCountBound := I.cutSetPrecision_le hγ
  have hBudget := Nat.mul_le_mul_right (3 * stepBudget solver (16 * ratioHeight B + 16) + 3) hCountBound
  have hLen : (widthInstructions width).length = 15 := rfl
  refine ⟨TimedTransducer.enlargeTime all ?_, ⟨?_⟩⟩
  · simp only [timeBudget, ratioHeight, precisionHeight, termsHeight, finalHeight] at *
    omega
  · simpa only [finalHeight, result, listHeight, hLen, show (2 : ℕ) ^ 15 = 32768 by decide] using
      (fixedList_bounds (widthInstructions width) (withTerms source s I) tFit).2

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCutSetPreparation
