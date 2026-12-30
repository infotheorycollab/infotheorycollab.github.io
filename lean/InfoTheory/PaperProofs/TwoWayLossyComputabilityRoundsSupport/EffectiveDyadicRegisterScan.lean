import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDyadicRoundingSpec
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop

/-! # A fixed timed register routine for one signed midpoint digit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

open StateTransition Turing TimedTransducer RationalRegisters

inductive Field where
  | value | lower | step | counter | candidate | difference | zero | one | two
  deriving DecidableEq

instance : Fintype Field :=
  ⟨{.value, .lower, .step, .counter, .candidate, .difference, .zero, .one, .two},
    by intro field; cases field <;> simp⟩

variable {R : Type} [DecidableEq R] [Fintype R]

def compareInstructions (a : Field ↪ R) : List (Instruction R) :=
  [⟨.add, a .lower, a .step, a .candidate⟩, ⟨.sub, a .value, a .candidate, a .difference⟩]

def acceptInstructions (a : Field ↪ R) : List (Instruction R) :=
  [⟨.add, a .candidate, a .zero, a .lower⟩]

def advanceInstructions (a : Field ↪ R) : List (Instruction R) :=
  [⟨.div, a .step, a .two, a .step⟩, ⟨.sub, a .counter, a .one, a .counter⟩]

def compared (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (compareInstructions a) s

def accepted (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  if 0 ≤ (compared a s).bank (a .difference) then
    sequenceResult (acceptInstructions a) (compared a s)
  else compared a s

def stepState (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (advanceInstructions a) (accepted a s)

/-- The digit executes the midpoint and comparison, conditionally installs it,
then halves the step and decrements the exact counter. -/
def stepRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (compareInstructions a)).followedBy
    ((NonnegativeGuard.routine (RationalRegisters.routine solver (acceptInstructions a))
      (slot (a .difference)) (Equiv.refl Bool)).followedBy
      (RationalRegisters.routine solver (advanceInstructions a)))

def digitFits (a : Field ↪ R) (B : ℕ) (s : RegisterState R) : Prop :=
  Routine.validTrace (fun i v => v.next i) (Fits B) (compareInstructions a) s ∧
    (0 ≤ (compared a s).bank (a .difference) →
      Routine.validTrace (fun i v => v.next i) (Fits B) (acceptInstructions a) (compared a s)) ∧
    Routine.validTrace (fun i v => v.next i) (Fits B) (advanceInstructions a) (accepted a s)

def digitBudget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  5 * stepBudget solver B + 6

def digitInTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) (s : RegisterState R) {B : ℕ}
    (h : digitFits a B s) :
    (stepRoutine solver a).Runs (memory solver s) (memory solver (stepState a s)) (digitBudget solver B) := by
  have hCompare := sequenceInPolynomialTime solver (compareInstructions a) s h.1
  have hAdvance := sequenceInPolynomialTime solver (advanceInstructions a) (accepted a s) h.2.2
  have word : memory solver (compared a s) (slot (a .difference)) =
      (encodeRational ((compared a s).bank (a .difference))).map (Equiv.refl Bool).symm := by
    simp
  have hBranch := NonnegativeGuard.inTime (RationalRegisters.routine solver (acceptInstructions a))
    (slot (a .difference)) (Equiv.refl Bool) word
    (fun hp => sequenceInPolynomialTime solver (acceptInstructions a) (compared a s) (h.2.1 hp))
  have hEnd :
      (if 0 ≤ (compared a s).bank (a .difference) then
        memory solver (sequenceResult (acceptInstructions a) (compared a s))
      else memory solver (compared a s)) = memory solver (accepted a s) := by
    by_cases hSign : 0 ≤ (compared a s).bank (a .difference) <;> simp [accepted, hSign]
  rw [hEnd] at hBranch
  have run := Routine.followedByInTime _ _ hCompare (Routine.followedByInTime _ _ hBranch hAdvance)
  refine enlargeTime run ?_
  simp [digitBudget, compareInstructions, acceptInstructions, advanceInstructions]
  omega

omit [Fintype R] in
theorem compared_bank (a : Field ↪ R) (s : RegisterState R) :
    let candidate := s.bank (a .lower) + s.bank (a .step)
    (compared a s).bank =
      Function.update (Function.update s.bank (a .candidate) candidate) (a .difference)
        (s.bank (a .value) - candidate) := by
  simp [compared, sequenceResult_bank, compareInstructions, Instruction.execute, AtanhOperation.eval,
    Function.update, a.apply_eq_iff_eq]

omit [Fintype R] in
theorem accept_bank (a : Field ↪ R) (s : RegisterState R) :
    (sequenceResult (acceptInstructions a) s).bank =
      Function.update s.bank (a .lower) (s.bank (a .candidate) + s.bank (a .zero)) := by
  simp [sequenceResult_bank, acceptInstructions, Instruction.execute, AtanhOperation.eval]

omit [Fintype R] in
theorem advance_bank (a : Field ↪ R) (s : RegisterState R) :
    (sequenceResult (advanceInstructions a) s).bank =
      Function.update (Function.update s.bank (a .step) (s.bank (a .step) / s.bank (a .two)))
        (a .counter) (s.bank (a .counter) - s.bank (a .one)) := by
  simp [sequenceResult_bank, advanceInstructions, Instruction.execute, AtanhOperation.eval,
    Function.update, a.apply_eq_iff_eq]

/-- The four mutable parts of the arithmetic search at the start of a round. -/
structure ScanModel (a : Field ↪ R) (s : RegisterState R) (q : ℚ) (n : ℕ) (lo : ℤ) : Prop where
  value : s.bank (a .value) = q
  lower : s.bank (a .lower) = (lo : ℚ)
  step : s.bank (a .step) = (2 : ℚ) ^ n / 2
  counter : s.bank (a .counter) = (n : ℚ)
  zero : s.bank (a .zero) = 0
  one : s.bank (a .one) = 1
  two : s.bank (a .two) = 2

omit [Fintype R] in
theorem step_model {a : Field ↪ R} {s : RegisterState R} {q : ℚ} {n : ℕ} {lo : ℤ}
    (h : ScanModel a s q (n + 1) lo) : ScanModel a (stepState a s) q n (advance q n lo) := by
  have hStep : s.bank (a .step) = (2 : ℚ) ^ n := by
    rw [h.step, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
  have hCandidate : s.bank (a .lower) + s.bank (a .step) = (midpoint n lo : ℚ) := by
    rw [h.lower, hStep, midpoint_cast]
  have hCompared := compared_bank a s
  dsimp only at hCompared
  rw [hCandidate, h.value] at hCompared
  have hBranch : 0 ≤ (compared a s).bank (a .difference) ↔ (midpoint n lo : ℚ) ≤ q := by
    rw [hCompared, Function.update_self, sub_nonneg]
  have hAdvance := advance_bank a (accepted a s)
  by_cases hMid : (midpoint n lo : ℚ) ≤ q
  · have hAccept : (accepted a s).bank =
        Function.update ((compared a s).bank) (a .lower) ((compared a s).bank (a .candidate) +
          (compared a s).bank (a .zero)) := by
      rw [accepted, ite_eq_left (hBranch.mpr hMid), accept_bank]
    rw [advance, ite_eq_left hMid]
    constructor <;> simp [stepState, hAdvance, hAccept, hCompared, Function.update, a.apply_eq_iff_eq, h.zero, h.one, h.two,
      h.value, hStep, h.counter, Nat.cast_succ]
  · have hAccept : (accepted a s).bank = (compared a s).bank := by
      rw [accepted, ite_eq_right (fun hp => hMid (hBranch.mp hp))]
    rw [advance, ite_eq_right hMid]
    constructor <;> simp [stepState, hAdvance, hAccept, hCompared, Function.update, a.apply_eq_iff_eq, h.zero, h.one, h.two,
      h.value, h.lower, hStep, h.counter, Nat.cast_succ]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
