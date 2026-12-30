import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceEncodedHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecisionExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # Compute the entropy height bound and precision guard from the source words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourcePrecision

open RationalRegisters

inductive Field where
  | inputLength | alphabetSize | tolerance | height | ratio | difference | precision | termCount | work | one | two | eight | thirtyTwo
  deriving DecidableEq

variable {R : Type} [DecidableEq R]

/-- Initialize the cut-set machine from the restored source length, the
alphabet product, and the original rational tolerance. -/
def instructions (r : Field ↪ R) : List (Instruction R) :=
  [⟨.add, r .inputLength, r .one, r .height⟩,
    ⟨.add, r .alphabetSize, r .two, r .work⟩,
    ⟨.mul, r .height, r .work, r .height⟩,
    ⟨.add, r .height, r .eight, r .height⟩,
    ⟨.div, r .tolerance, r .thirtyTwo, r .ratio⟩,
    ⟨.sub, r .ratio, r .one, r .difference⟩]

/-- The actual input length includes the tolerance, because the counting
preamble did not omit any part of the source tape. -/
theorem height_exact (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hLength : s.bank (r .inputLength) = I.binaryEncoding.length)
    (hSize : s.bank (r .alphabetSize) = (I.k * I.l : ℕ))
    (hOne : s.bank (r .one) = 1) (hTwo : s.bank (r .two) = 2) (hEight : s.bank (r .eight) = 8) :
    (sequenceResult (instructions r) s).bank (r .height) = I.cutSetWordHeight := by
  simp [sequenceResult_bank, instructions, Instruction.execute, Function.update, r.apply_eq_iff_eq,
    AtanhOperation.eval, hLength, hSize, hOne, hTwo, hEight, RationalTwoWayInput.cutSetWordHeight, mul_comm]

theorem ratio_exact (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hTol : s.bank (r .tolerance) = I.tolerance) (hScale : s.bank (r .thirtyTwo) = 32) :
    (sequenceResult (instructions r) s).bank (r .ratio) = I.tolerance / 32 := by
  simp [sequenceResult_bank, instructions, Instruction.execute, Function.update, r.apply_eq_iff_eq,
    AtanhOperation.eval, hTol, hScale]

theorem difference_exact (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hTol : s.bank (r .tolerance) = I.tolerance) (hScale : s.bank (r .thirtyTwo) = 32)
    (hOne : s.bank (r .one) = 1) :
    (sequenceResult (instructions r) s).bank (r .difference) = I.tolerance / 32 - 1 := by
  simp [sequenceResult_bank, instructions, Instruction.execute, Function.update, r.apply_eq_iff_eq,
    AtanhOperation.eval, hTol, hScale, hOne]

/-- The width and initialized precision guard are produced by six exact
rational instructions run on the actual canonical source registers. -/
def inTime [Fintype R] (solver : KhachiyanBinarySolver) (r : Field ↪ R) (s : RegisterState R) {B : ℕ}
    (hBank : ∀ f, BernsteinRatHeight (s.bank f) B) (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (routine solver (instructions r)).Runs (memory solver s) (memory solver (sequenceResult (instructions r) s))
      (6 * stepBudget solver (64 * (B + 1)) + 1) := by
  have hLen : (instructions r).length = 6 := rfl
  have hTrace := ReducerThresholds.shortSequenceFits (instructions r) s hBank hHeld
    (B := 64 * (B + 1)) (by rw [hLen]; rfl)
  simpa only [hLen] using sequenceInPolynomialTime solver (instructions r) s hTrace

/-- The configured precision stage shares the ratio, count, and guard words
already present in the source preamble bank. -/
def precisionFields (r : Field ↪ R) : ReducerPrecisionExecution.Position ↪ R where
  toFun
    | .value => r .ratio
    | .count => r .precision
    | .difference => r .difference
    | .one => r .one
  inj' := by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact False.elim (by have he := r.injective h; cases he)

def prepared (r : Field ↪ R) (s : RegisterState R) : RegisterState R := sequenceResult (instructions r) s

private theorem prepared_precision (r : Field ↪ R) (s : RegisterState R) :
    (prepared r s).bank (r .precision) = s.bank (r .precision) := by
  simp [prepared, sequenceResult_bank, instructions, Instruction.execute, Function.update, r.apply_eq_iff_eq]

private theorem prepared_one (r : Field ↪ R) (s : RegisterState R) :
    (prepared r s).bank (r .one) = s.bank (r .one) := by
  simp [prepared, sequenceResult_bank, instructions, Instruction.execute, Function.update, r.apply_eq_iff_eq]

private theorem configured (r : Field ↪ R) (s : RegisterState R) (q : ℚ)
    (hValue : s.bank (r .ratio) = q) (hCount : s.bank (r .precision) = 0)
    (hDiff : s.bank (r .difference) = q - 1) :
    ReducerPrecisionExecution.stateAt (precisionFields r) s.bank s.held q 0 = s := by
  cases s with
  | mk bank held =>
    change RegisterState.mk _ _ = RegisterState.mk _ _
    rw [RegisterState.mk.injEq]
    constructor
    · change Function.update (Function.update (Function.update bank (r .ratio) (ReducerPrecisionExecution.scaled q 0))
        (r .precision) (0 : ℚ)) (r .difference) (ReducerPrecisionExecution.scaled q 0 - 1) = bank
      simp only [ReducerPrecisionExecution.scaled, pow_zero, mul_one]
      have hRatio : Function.update bank (r .ratio) q = bank := by
        rw [← hValue]
        exact Function.update_eq_self _ _
      have hZero : Function.update bank (r .precision) (0 : ℚ) = bank := by
        rw [← hCount]
        exact Function.update_eq_self _ _
      have hGuard : Function.update bank (r .difference) (q - 1) = bank := by
        rw [← hDiff]
        exact Function.update_eq_self _ _
      rw [hRatio, hZero, hGuard]
    · rfl

def precisionResult (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) : RegisterState R :=
  let v := prepared r s
  ReducerPrecisionExecution.stateAt (precisionFields r) v.bank v.held (I.tolerance / 32)
    (binaryPrecision (I.tolerance / 32))

theorem precisionResult_value (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) :
    (precisionResult r s I).bank (r .precision) = (binaryPrecision (I.tolerance / 32) : ℚ) :=
  ReducerPrecisionExecution.bankAt_count (precisionFields r) (prepared r s).bank (I.tolerance / 32)
    (binaryPrecision (I.tolerance / 32))

theorem precisionResult_height (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hLength : s.bank (r .inputLength) = I.binaryEncoding.length)
    (hSize : s.bank (r .alphabetSize) = (I.k * I.l : ℕ))
    (hOne : s.bank (r .one) = 1) (hTwo : s.bank (r .two) = 2) (hEight : s.bank (r .eight) = 8) :
    (precisionResult r s I).bank (r .height) = I.cutSetWordHeight := by
  have hKeep := ReducerPrecisionExecution.bankAt_other (precisionFields r) (prepared r s).bank
    (I.tolerance / 32) (binaryPrecision (I.tolerance / 32)) (r .height)
    (r.injective.ne (by decide : Field.height ≠ .ratio)) (r.injective.ne (by decide : Field.height ≠ .precision))
    (r.injective.ne (by decide : Field.height ≠ .difference))
  exact hKeep.trans (height_exact r s I hLength hSize hOne hTwo hEight)

/-- The stored height and the exact cut-set precision originate from the
canonical source inputs and require no externally precomputed log counter. -/
def precisionInTime [Fintype R] (solver : KhachiyanBinarySolver) (r : Field ↪ R) (s : RegisterState R)
    (I : RationalTwoWayInput) {B : ℕ} (hBank : ∀ f, BernsteinRatHeight (s.bank f) B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7)
    (hTol : s.bank (r .tolerance) = I.tolerance) (hScale : s.bank (r .thirtyTwo) = 32)
    (hOne : s.bank (r .one) = 1) (hCount : s.bank (r .precision) = 0) (hγ : 0 < I.tolerance) :
    let W := 64 * (B + 1)
    ((routine solver (instructions r)).followedBy
      (ReducerPrecisionExecution.precisionRoutine solver (precisionFields r))).Runs (memory solver s)
      (memory solver (precisionResult r s I))
      ((6 * stepBudget solver W + 1) +
        (binaryPrecision (I.tolerance / 32) * (3 * stepBudget solver (16 * W + 16) + 3) + 2)) := by
  let q := I.tolerance / 32
  let W := 64 * (B + 1)
  let v := prepared r s
  have hV : BankFits W v := (fixedList_bounds (instructions r) s ⟨hBank, hHeld⟩).2
  have hRatio : v.bank (r .ratio) = q := ratio_exact r s I hTol hScale
  have hQ : BernsteinRatHeight q W := hRatio ▸ hV.values (r .ratio)
  have hInit := configured r v q hRatio ((prepared_precision r s).trans hCount) (difference_exact r s I hTol hScale hOne)
  have hRun := ReducerPrecisionExecution.precisionInTime solver (precisionFields r) v.bank v.held
    (show 0 < q by dsimp [q]; positivity) hQ hV.values ((prepared_one r s).trans hOne) hV.held
  rw [hInit] at hRun
  simpa only [precisionResult, q, W, v, prepared] using
    Routine.followedByInTime _ _ (inTime solver r s hBank hHeld) hRun

theorem precisionResult_other (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput) {f : R}
    (hWritten : ∀ i ∈ instructions r, f ≠ i.destination)
    (hValue : f ≠ r .ratio) (hCount : f ≠ r .precision) (hFlag : f ≠ r .difference) :
    (precisionResult r s I).bank f = s.bank f := by
  change ReducerPrecisionExecution.bankAt (precisionFields r) (prepared r s).bank (I.tolerance / 32)
    (binaryPrecision (I.tolerance / 32)) f = _
  rw [ReducerPrecisionExecution.bankAt_other _ _ _ _ f hValue hCount hFlag]
  exact sequenceResult_other (instructions r) s f hWritten

/-- The bank certificate covers the actually retained scaled ratio, exact
precision count, and the prior operand cache. -/
theorem precisionResult_fits (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    {B : ℕ} (fit : BankFits B s) (hTol : s.bank (r .tolerance) = I.tolerance)
    (hScale : s.bank (r .thirtyTwo) = 32) (hγ : 0 < I.tolerance) :
    BankFits (2 * (64 * (B + 1)) + 1) (precisionResult r s I) := by
  let W := 64 * (B + 1)
  let q := I.tolerance / 32
  let n := binaryPrecision q
  have hc : (instructions r).length = 6 := rfl
  have vFit : BankFits W (prepared r s) := by
    simpa only [W, listHeight, hc, prepared, show (2 : ℕ) ^ 6 = 64 by decide] using (fixedList_bounds (instructions r) s fit).2
  have hQ : BernsteinRatHeight q W := by
    have h := vFit.values (r .ratio)
    change BernsteinRatHeight ((sequenceResult (instructions r) s).bank (r .ratio)) W at h
    rwa [ratio_exact r s I hTol hScale] at h
  have hN : n ≤ W := binaryPrecision_bound (by dsimp [q]; positivity) hQ.2
  exact ⟨ReducerPrecisionExecution.stateAt_bank_height (precisionFields r) _ _ hQ hN vFit.values,
    ReducerPrecisionExecution.stateAt_held_bound (precisionFields r) _ _ hQ hN vFit.held⟩

/-- Leave the exact precision intact and write the common atanh truncation
count in its own canonical register. -/
def termInstruction (r : Field ↪ R) : Instruction R :=
  ⟨.add, r .precision, r .two, r .termCount⟩

theorem termInstruction_value (r : Field ↪ R) (s : RegisterState R) (I : RationalTwoWayInput)
    (hTwo : (precisionResult r s I).bank (r .two) = 2) :
    ((precisionResult r s I).next (termInstruction r)).bank (r .termCount) =
      ((binaryPrecision (I.tolerance / 32) + 2 : ℕ) : ℚ) := by
  have hCount := precisionResult_value r s I
  change (termInstruction r).execute (precisionResult r s I).bank (r .termCount) = _
  simp [termInstruction, Instruction.execute, AtanhOperation.eval, hCount, hTwo]

/-- Feed the exact count to both series expansion and dyadic rounding through
one bounded arithmetic call. -/
def termInstructionInTime [Fintype R] (solver : KhachiyanBinarySolver) (r : Field ↪ R) (s : RegisterState R)
    {B : ℕ} (h : Fits B (termInstruction r) s) :
    (compileInstruction solver (termInstruction r)).Runs (memory solver s)
      (memory solver (s.next (termInstruction r))) (stepBudget solver B) :=
  TimedTransducer.enlargeTime (instructionInTime solver (termInstruction r) s h.1 h.2.1) (instructionCost_le solver h)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourcePrecision
