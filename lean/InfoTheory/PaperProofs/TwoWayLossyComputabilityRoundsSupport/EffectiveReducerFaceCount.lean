import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdTargets

/-! # Count the active exact-zero distortion constraints on the binary machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerFaceCount

open RationalRegisters TimedTransducer

variable {R : Type} [DecidableEq R] [Fintype R]

private def addOne (one count : R) : Instruction R := ⟨.add, count, one, count⟩

def countZero (solver : KhachiyanBinarySolver) (target one count : R) : Routine (Alphabet solver R) :=
  OrderingGuard.routine (compileInstruction solver (addOne one count)) (slot target) (Equiv.refl Bool)
    OrderingGuard.isZero

def countState (s : RegisterState R) (target one count : R) : RegisterState R :=
  if s.bank target = 0 then s.next (addOne one count) else s

omit [Fintype R] in
@[simp] theorem countState_value (s : RegisterState R) (target one count : R) :
    (countState s target one count).bank count = s.bank count + (if s.bank target = 0 then s.bank one else 0) := by
  by_cases h : s.bank target = 0 <;>
    simp [countState, addOne, RegisterState.next, Instruction.execute, AtanhOperation.eval, h]

omit [Fintype R] in
@[simp] theorem countState_other (s : RegisterState R) (target one count other : R) (h : other ≠ count) :
    (countState s target one count).bank other = s.bank other := by
  by_cases hz : s.bank target = 0 <;>
    simp [countState, addOne, RegisterState.next, Instruction.execute, Function.update, h, hz]

def countZeroInTime (solver : KhachiyanBinarySolver) (target one count : R) (s : RegisterState R) {B : ℕ}
    (hFit : Fits B (addOne one count) s) :
    (countZero solver target one count).Runs (memory solver s) (memory solver (countState s target one count))
      (stepBudget solver B + 3) := by
  have word : memory solver s (slot (solver := solver) target) =
      (encodeRational (s.bank target)).map (Equiv.refl Bool).symm := by simp
  have countRun := instructionInTime solver (addOne one count) s hFit.1 hFit.2.1
  have run := OrderingGuard.inTime (compileInstruction solver (addOne one count)) (slot (solver := solver) target)
    (Equiv.refl Bool) OrderingGuard.isZero word
    (fun _ => enlargeTime countRun (instructionCost_le solver hFit))
  rw [countState, apply_ite (memory solver)]
  simpa only [countZero, OrderingGuard.isZero_iff] using run

/-- Both guards inspect the original thresholds. A zero count is permitted
when neither threshold needs relaxation. -/
def faceCountState (s : RegisterState R) (first second one count : R) : RegisterState R :=
  countState (countState s first one count) second one count

omit [Fintype R] in
theorem faceCountState_exact (s : RegisterState R) (first second one count : R)
    (hSecond : second ≠ count) (hOneSlot : one ≠ count) (hOne : s.bank one = 1) (hCount : s.bank count = 0) :
    (faceCountState s first second one count).bank count =
      (rationalHardZeroCount (s.bank first, s.bank second) : ℕ) := by
  simp [faceCountState, countState_other s first one count second hSecond, countState_other s first one count one hOneSlot,
    hOne, hCount, rationalHardZeroCount, Nat.cast_add]

/-- Each test costs at most three transitions plus one bounded addition. -/
def faceCountInTime (solver : KhachiyanBinarySolver) (first second one count : R) (s : RegisterState R)
    {B : ℕ} (hFirst : Fits B (addOne one count) s) (hSecond : Fits B (addOne one count) (countState s first one count)) :
    ((countZero solver first one count).followedBy (countZero solver second one count)).Runs
      (memory solver s) (memory solver (faceCountState s first second one count)) (2 * (stepBudget solver B + 3)) := by
  exact enlargeTime (Routine.followedByInTime _ _ (countZeroInTime solver first one count s hFirst)
    (countZeroInTime solver second one count _ hSecond)) (by omega)

omit [Fintype R] in
theorem faceCountState_other (s : RegisterState R) (first second one count other : R) (h : other ≠ count) :
    (faceCountState s first second one count).bank other = s.bank other :=
  (countState_other _ second one count other h).trans (countState_other s first one count other h)

omit [Fintype R] in
private theorem count_fits (s : RegisterState R) (target one count : R) {B : ℕ} (h : BankFits B s) :
    BankFits (B + B + 1) (countState s target one count) := by
  unfold countState
  split
  · exact h.next (addOne one count)
  · exact h.mono (by omega)

def faceCountRoutine (solver : KhachiyanBinarySolver) (first second one count : R) : Routine (Alphabet solver R) :=
  (countZero solver first one count).followedBy (countZero solver second one count)

/-- The two threshold tests and guarded additions have a common bound in
the original width of the physically loaded source words. -/
def faceCountInTimeWithBounds (solver : KhachiyanBinarySolver) (first second one count : R)
    (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (faceCountRoutine solver first second one count).Runs (memory solver s)
      (memory solver (faceCountState s first second one count)) (2 * (stepBudget solver (B + B + 1) + 3)) ×
    PLift (BankFits ((B + B + 1) + (B + B + 1) + 1) (faceCountState s first second one count)) := by
  have hFirst := count_fits s first one count h
  have hSecond := count_fits (countState s first one count) second one count hFirst
  exact ⟨faceCountInTime solver first second one count s ((h.mono (by omega)).instruction (addOne one count))
    (hFirst.instruction (addOne one count)), ⟨hSecond⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerFaceCount
