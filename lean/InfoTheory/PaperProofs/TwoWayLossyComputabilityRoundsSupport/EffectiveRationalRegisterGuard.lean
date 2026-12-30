import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveControl

/-! # One nondestructive rational branch around a timed shared-tape routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open StateTransition Turing TimedTransducer

namespace OrderingGuard

inductive Control where
  | test | enter | exit
  deriving DecidableEq

instance : Fintype Control := ⟨{.test, .enter, .exit}, by intro p; cases p <;> simp⟩

variable {K : Type} {Γ : K → Type}

def registerOrdering (q : ℚ) : Ordering := if q = 0 then .eq else if q < 0 then .lt else .gt

private def afterTest {L : Type} (accept : Ordering → Bool) (order : Ordering) : L ⊕ Control :=
  .inr (if accept order then .enter else .exit)

private def program (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool)
    (accept : Ordering → Bool) :
    body.Label ⊕ Control → TM2.Stmt Γ (body.Label ⊕ Control) (body.State × Bool × Bool)
  | .inl l => SharedTapeCall.program body.code (fun _ : Control => .halt) (some .exit) none (.inl l)
  | .inr .test => RationalRegisterBranch.inspect slot alphabet (afterTest accept)
  | .inr .enter => .load (fun _ => (body.initialState, false, false)) (.goto (fun _ => .inl body.entry))
  | .inr .exit => .load (fun _ => (body.finalState, false, false)) .halt

/-- Run the body if the policy accepts the inspected ordering relative to zero. -/
def routine (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool)
    (accept : Ordering → Bool) : Routine Γ where
  Label := body.Label ⊕ Control
  State := body.State × Bool × Bool
  entry := .inr .test
  initialState := (body.initialState, false, false)
  finalState := (body.finalState, false, false)
  code := program body slot alphabet accept

variable [DecidableEq K]

/-- The guard adds at most three transitions and preserves all tapes when it rejects the word. -/
def inTime (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool) (accept : Ordering → Bool)
    {before after : ∀ k, List (Γ k)} {q : ℚ} {time : ℕ}
    (word : before slot = (encodeRational q).map alphabet.symm)
    (run : accept (registerOrdering q) → body.Runs before after time) :
    (routine body slot alphabet accept).Runs before (if accept (registerOrdering q) then after else before)
      (time + 3) := by
  let reading := (body.initialState, false, false)
  let observed := (body.initialState, decide (q < 0), decide (q ≠ 0))
  have hInspect := RationalRegisterBranch.inspect_encoded slot alphabet
    (afterTest (L := body.Label) accept) reading before q word
  change TM2.stepAux (RationalRegisterBranch.inspect slot alphabet (afterTest accept)) reading before =
    ⟨some (afterTest accept (registerOrdering q)), observed, before⟩ at hInspect
  by_cases h : accept (registerOrdering q)
  · have hTest : TM2.step (routine body slot alphabet accept).code
        ((routine body slot alphabet accept).initial before) = some ⟨some (.inr .enter), observed, before⟩ := by
      simpa [routine, Routine.initial, program, afterTest, h, reading, observed] using
        congrArg some hInspect
    have hEnter : TM2.step (routine body slot alphabet accept).code ⟨some (.inr .enter), observed, before⟩ =
        some (SharedTapeCall.firstConfig (some Control.exit) (false, false) (body.initial before)) := rfl
    have hBody := SharedTapeCall.firstInTimeOn body.code (fun _ : Control => .halt)
      (some .exit) none (false, false) (program body slot alphabet accept) (fun _ => rfl) (run h)
    rw [ite_eq_left h]
    exact enlargeTime (thenRun (thenRun (thenRun (oneStep hTest) (oneStep hEnter)) hBody) (oneStep rfl)) (by omega)
  · have hTest : TM2.step (routine body slot alphabet accept).code
        ((routine body slot alphabet accept).initial before) = some ⟨some (.inr .exit), observed, before⟩ := by
      simpa [routine, Routine.initial, program, afterTest, h, reading, observed] using
        congrArg some hInspect
    rw [ite_eq_right h]
    exact enlargeTime (thenRun (oneStep hTest) (oneStep rfl)) (by omega)

/-- The exact zero branch used by the active-face and source-minimum scans. -/
def isZero : Ordering → Bool
  | .eq => true
  | _ => false

@[simp] theorem isZero_iff (q : ℚ) : isZero (registerOrdering q) ↔ q = 0 := by
  by_cases hz : q = 0
  · simp [isZero, registerOrdering, hz]
  · by_cases hn : q < 0 <;> simp [isZero, registerOrdering, hz, hn]

end OrderingGuard

namespace NonnegativeGuard

variable {K : Type} {Γ : K → Type}

private def accepts : Ordering → Bool
  | .lt => false
  | _ => true

private theorem accepts_iff (q : ℚ) : accepts (OrderingGuard.registerOrdering q) ↔ 0 ≤ q := by
  by_cases hn : q < 0
  · simp [accepts, OrderingGuard.registerOrdering, hn, hn.ne, not_le_of_gt hn]
  · by_cases hz : q = 0 <;> simp [accepts, OrderingGuard.registerOrdering, hn, hz, le_of_not_gt hn]

/-- Run the body precisely when the canonical signed register is nonnegative. -/
def routine (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool) : Routine Γ :=
  OrderingGuard.routine body slot alphabet accepts

/-- The guard adds at most three transitions. On a negative value, every tape is preserved. -/
def inTime [DecidableEq K] (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool)
    {before after : ∀ k, List (Γ k)} {q : ℚ} {time : ℕ}
    (word : before slot = (encodeRational q).map alphabet.symm)
    (run : 0 ≤ q → body.Runs before after time) :
    (routine body slot alphabet).Runs before (if 0 ≤ q then after else before) (time + 3) := by
  have h := OrderingGuard.inTime body slot alphabet accepts word (fun h => run ((accepts_iff q).mp h))
  simpa only [routine, accepts_iff] using h

end NonnegativeGuard

namespace PositiveGuard

variable {K : Type} {Γ : K → Type}

private def accepts : Ordering → Bool
  | .gt => true
  | _ => false

private theorem accepts_iff (q : ℚ) : accepts (OrderingGuard.registerOrdering q) ↔ 0 < q := by
  by_cases hn : q < 0
  · simp [accepts, OrderingGuard.registerOrdering, hn, hn.ne, not_lt_of_ge hn.le]
  · by_cases hz : q = 0
    · simp [accepts, OrderingGuard.registerOrdering, hz]
    · simp [accepts, OrderingGuard.registerOrdering, hn, hz, lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)]

/-- Run the body only for a strictly positive canonical rational register. -/
def routine (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool) : Routine Γ :=
  OrderingGuard.routine body slot alphabet accepts

def inTime [DecidableEq K] (body : Routine Γ) (slot : K) (alphabet : Γ slot ≃ Bool)
    {before after : ∀ k, List (Γ k)} {q : ℚ} {time : ℕ}
    (word : before slot = (encodeRational q).map alphabet.symm)
    (run : 0 < q → body.Runs before after time) :
    (routine body slot alphabet).Runs before (if 0 < q then after else before) (time + 3) := by
  have h := OrderingGuard.inTime body slot alphabet accepts word (fun h => run ((accepts_iff q).mp h))
  simpa only [routine, accepts_iff] using h

end PositiveGuard
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
