import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuation

/-! # Run an exact constraint field only on a valid padded Bernstein row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinRowField

open BernsteinRowContinuation (GuardWords activeMode)
open StateTransition TimedTransducer

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

structure Layout (k l : ℕ) (R : Type) where
  row : BernsteinRowContinuation.Layout k l R
  output : R
  outputOutside : output ∉ row.footprint

private def clearCode (a : Layout k l R) : List (Instruction R) :=
  [⟨.sub, a.output, a.output, a.output⟩]

def ready (a : Layout k l R) (s : RegisterState R) (H K : ℕ) : RegisterState R :=
  sequenceResult (clearCode a) (BernsteinRowContinuation.result a.row s H K)

omit [Fintype R] in
theorem ready_zero (a : Layout k l R) (s : RegisterState R) (H K : ℕ) : (ready a s H K).bank a.output = 0 := by
  simp [ready, clearCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval]

omit [Fintype R] in
theorem ready_other (a : Layout k l R) (s : RegisterState R) (H K : ℕ) {r : R} (h : r ≠ a.output) :
    (ready a s H K).bank r = (BernsteinRowContinuation.result a.row s H K).bank r := by
  simp [ready, clearCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_of_ne h]

omit [DecidableEq R] [Fintype R] in
theorem validity_separate (a : Layout k l R) : a.row.validity .verdict ≠ a.output := by
  intro h
  apply a.outputOutside
  simp [BernsteinRowContinuation.Layout.footprint, ← h]

def routine (solver : KhachiyanBinarySolver) (a : Layout k l R) (valid : Routine (Alphabet solver R)) :
    Routine (Alphabet solver R) :=
  (BernsteinRowContinuation.continuationRoutine solver a.row).followedBy
    ((RationalRegisters.routine solver (clearCode a)).followedBy
      (PositiveGuard.routine valid (slot (a.row.validity .verdict)) (Equiv.refl Bool)))

def width (a : Layout k l R) (K : ℕ) : ℕ := listHeight 1 (BernsteinRowContinuation.continuationHeight a.row K)

def time (solver : KhachiyanBinarySolver) (a : Layout k l R) (B H K validTime : ℕ) : ℕ :=
  BernsteinRowContinuation.continuationTime solver a.row B H K +
    ((stepBudget solver (width a K) + 1) + (validTime + 3))

noncomputable def result (a : Layout k l R) (i : Fin (paddedBernsteinRowCount k l n N J))
    (s : RegisterState R) (H K : ℕ) (accept : RegisterState R → RegisterState R) : RegisterState R :=
  if (paddedBernsteinRow i).isSome then accept (ready a s H K) else ready a s H K

private theorem guard_word (solver : KhachiyanBinarySolver) (a : Layout k l R)
    (i : Fin (paddedBernsteinRowCount k l n N J)) (s : RegisterState R) {B H K : ℕ}
    (load : BernsteinRowContinuation.Loaded a.row s n N J i.val B H K) :
    memory solver (ready a s H K) (slot (a.row.validity .verdict)) =
      encodeRational (if (paddedBernsteinRow i).isSome then 1 else 0) := by
  have mark := BernsteinRowContinuation.result_verdict solver i load
  rw [memory_slot, ready_other a s H K (validity_separate a), ← memory_slot (solver := solver)]
  exact mark

/-- The exact arithmetic coefficient or RHS program runs only for a genuine
constraint. The padded slots emit the zero field using the same machine. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (a : Layout k l R) (valid : Routine (Alphabet solver R))
    (i : Fin (paddedBernsteinRowCount k l n N J)) (s : RegisterState R) {B H K W validTime : ℕ}
    (load : BernsteinRowContinuation.Loaded a.row s n N J i.val B H K)
    (accept : RegisterState R → RegisterState R) (value : BernsteinLPRow k l n N J → ℚ)
    (hRun : (paddedBernsteinRow i).isSome → BankFits (width a K) (ready a s H K) →
      valid.Runs (memory solver (ready a s H K)) (memory solver (accept (ready a s H K))) validTime)
    (hValue : ∀ row, paddedBernsteinRow i = some row → BankFits (width a K) (ready a s H K) →
      (accept (ready a s H K)).bank a.output = value row ∧ BankFits W (accept (ready a s H K))) :
    (routine solver a valid).Runs (memory solver s) (memory solver (result a i s H K accept))
      (time solver a B H K validTime) ×
      PLift ((result a i s H K accept).bank a.output = ((paddedBernsteinRow i).map value).getD 0 ∧
        BankFits (max W (width a K)) (result a i s H K accept)) := by
  let decoded := BernsteinRowContinuation.result a.row s H K
  let init := ready a s H K
  have dFit := BernsteinRowContinuation.result_fit load
  have zFit : BankFits (width a K) init := (fixedList_bounds (clearCode a) decoded dFit).2
  have hStart := BernsteinRowContinuation.continuationInTime solver a.row s load
  have hClear : (RationalRegisters.routine solver (clearCode a)).Runs (memory solver decoded)
      (memory solver init) (stepBudget solver (width a K) + 1) := by
    have h := fixedListInTime solver (clearCode a) decoded dFit
    have len : (clearCode a).length = 1 := rfl
    simpa only [len, Nat.one_mul, width, init, ready, decoded] using h
  have actual := PositiveGuard.inTime valid (slot (a.row.validity .verdict)) (Equiv.refl Bool)
    (q := if (paddedBernsteinRow i).isSome then 1 else 0)
    (by simpa using guard_word solver a i s load)
    (fun h => hRun (by split at h <;> simp_all) zFit)
  have routed : (PositiveGuard.routine valid (slot (a.row.validity .verdict)) (Equiv.refl Bool)).Runs
      (memory solver init) (memory solver (result a i s H K accept)) (validTime + 3) := by
    by_cases h : (paddedBernsteinRow i).isSome <;> simpa [result, init, h] using actual
  refine ⟨Routine.followedByInTime _ _ hStart (Routine.followedByInTime _ _ hClear routed), ⟨?_, ?_⟩⟩
  · cases hr : paddedBernsteinRow i with
    | none => simpa [result, hr] using ready_zero a s H K
    | some row => simpa [result, hr] using (hValue row hr zFit).1
  · cases hr : paddedBernsteinRow i with
    | none => simpa [result, hr] using zFit.mono (le_max_right W (width a K))
    | some row => simpa [result, hr] using (hValue row hr zFit).2.mono (le_max_left W (width a K))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinRowField
