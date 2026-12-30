import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerAtanhExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding

/-! # Share the same arithmetic tapes between two exact atanh expansions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhPair

open RationalRegisters

variable {R : Type}

/-- Both series are compiled into a single bank and reuse the same arithmetic work tapes. -/
def routine (solver : KhachiyanBinarySolver) (first second : ReducerAtanhLoop.Register ↪ R) :
    Routine (Alphabet solver R) :=
  (RoutineTapeEmbedding.routine (registerWiring solver first) (ReducerAtanhLoop.atanhRoutine solver)).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver second) (ReducerAtanhLoop.atanhRoutine solver))

noncomputable def result (first second : ReducerAtanhLoop.Register ↪ R) (base : RegisterState R)
    (q₁ q₂ : ℚ) (terms : ℕ) : RegisterState R :=
  installed second (installed first base.bank (ReducerAtanhLoop.atanhResult q₁ terms)).bank
    (ReducerAtanhLoop.atanhResult q₂ terms)

@[simp] theorem result_first (first second : ReducerAtanhLoop.Register ↪ R) (base : RegisterState R)
    (q₁ q₂ : ℚ) (terms : ℕ) (r : ReducerAtanhLoop.Register)
    (h : ∀ a b, first a ≠ second b) :
    (result first second base q₁ q₂ terms).bank (first r) = (ReducerAtanhLoop.atanhResult q₁ terms).bank r := by
  unfold result
  rw [installed_other second _ _ (by rintro ⟨i, hi⟩; exact h r i hi.symm), installed_at]

@[simp] theorem result_second (first second : ReducerAtanhLoop.Register ↪ R) (base : RegisterState R)
    (q₁ q₂ : ℚ) (terms : ℕ) (r : ReducerAtanhLoop.Register) :
    (result first second base q₁ q₂ terms).bank (second r) = (ReducerAtanhLoop.atanhResult q₂ terms).bank r :=
  installed_at _ _ _ _

@[simp] theorem result_other (first second : ReducerAtanhLoop.Register ↪ R) (base : RegisterState R)
    (q₁ q₂ : ℚ) (terms : ℕ) {r : R} (h₁ : ¬ ∃ i, first i = r) (h₂ : ¬ ∃ i, second i = r) :
    (result first second base q₁ q₂ terms).bank r = base.bank r := by
  unfold result
  rw [installed_other second _ _ h₂, installed_other first _ _ h₁]

def clockBound (solver : KhachiyanBinarySolver) (B terms : ℕ) : ℕ :=
  let step := 5 * stepBudget solver (32 * (ReducerAtanhLoop.visitHeight B terms + 1)) + 1
  step + (terms * (2 + step) + 2 + step)

private theorem encodedLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

/-- The final arithmetic instruction caches `2` and the bounded partial sum.
Those are admissible operands for the next series on the same arithmetic tapes. -/
theorem held_after {q : ℚ} {B : ℕ} (hq : BernsteinRatHeight q B) (terms : ℕ) :
    ∀ side, ((ReducerAtanhLoop.atanhResult q terms).held side).length ≤ 4 * ReducerAtanhLoop.visitHeight B terms + 7 := by
  intro side
  cases side
  · have h := ReducerAtanhLoop.bank_height hq (show 0 ≤ terms by omega) .two
    simpa [ReducerAtanhLoop.atanhResult, ReducerAtanhLoop.finish, RationalRegisters.sequenceResult,
      RationalRegisters.RegisterState.next, RationalRegisters.Instruction.execute, Function.update,
      RationalPrimitiveTemplate.operands, ReducerAtanhLoop.state] using encodedLength_le h
  · have h := ReducerAtanhLoop.bank_height hq (show 0 ≤ terms by omega) .sum
    simpa [ReducerAtanhLoop.atanhResult, ReducerAtanhLoop.finish, RationalRegisters.sequenceResult,
      RationalRegisters.RegisterState.next, RationalRegisters.Instruction.execute, Function.update,
      RationalPrimitiveTemplate.operands, ReducerAtanhLoop.state] using encodedLength_le h

/-- The two prepared mantissas are expanded with no extra transition for the
ambient wiring. The first series' cached operands are the second series' start. -/
noncomputable def inTime [DecidableEq R] (solver : KhachiyanBinarySolver)
    (first second : ReducerAtanhLoop.Register ↪ R) (disjoint : ∀ a b, first a ≠ second b)
    (base : RegisterState R) {q₁ q₂ : ℚ} {B : ℕ} (h₁ : BernsteinRatHeight q₁ B) (h₂ : BernsteinRatHeight q₂ B)
    (terms : ℕ) (bank₁ : ∀ r, base.bank (first r) = ReducerAtanhLoop.inputBank q₁ terms r)
    (bank₂ : ∀ r, base.bank (second r) = ReducerAtanhLoop.inputBank q₂ terms r)
    (heldBound : ∀ side, (base.held side).length ≤ 4 * ReducerAtanhLoop.visitHeight B terms + 7) :
    (routine solver first second).Runs (memory solver base) (memory solver (result first second base q₁ q₂ terms))
      (clockBound solver B terms + clockBound solver B terms) := by
  let s := installed first base.bank (ReducerAtanhLoop.atanhResult q₁ terms)
  have firstRun := registerRunFromInTime solver first (ReducerAtanhLoop.atanhRoutine solver) base
    (ReducerAtanhLoop.atanhInTime solver h₁ terms base.held heldBound) bank₁ rfl
  have hBank (r : ReducerAtanhLoop.Register) : s.bank (second r) = ReducerAtanhLoop.inputBank q₂ terms r := by
    rw [installed_other first _ _ (by rintro ⟨i, hi⟩; exact disjoint i r hi), bank₂]
  have secondRun := registerRunFromInTime solver second (ReducerAtanhLoop.atanhRoutine solver) s
    (ReducerAtanhLoop.atanhInTime solver h₂ terms s.held (held_after h₁ terms)) hBank rfl
  simpa only [routine, result, clockBound, s] using Routine.followedByInTime _ _ firstRun secondRun

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerAtanhPair
