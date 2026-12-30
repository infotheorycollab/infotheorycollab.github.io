import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRegisterReset
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamCounted

/-! # One exact LP field visit, with the counter advanced and scratch reset -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

open StateTransition TimedTransducer

variable {R : Type} [DecidableEq R] [Fintype R]

structure VisitLayout (R : Type) where
  ordinal : R
  remaining : R
  one : R
  zero : R
  field : R
  scratch : List R
  ordinal_ne_remaining : ordinal ≠ remaining
  one_ne_remaining : one ≠ remaining
  one_ne_ordinal : one ≠ ordinal
  zero_ne_remaining : zero ≠ remaining
  zero_ne_ordinal : zero ≠ ordinal
  field_ne_remaining : field ≠ remaining
  field_ne_ordinal : field ≠ ordinal
  ordinal_kept : ordinal ∉ scratch
  remaining_kept : remaining ∉ scratch
  one_kept : one ∉ scratch
  zero_kept : zero ∉ scratch

structure CounterAt (layout : VisitLayout R) (size i : ℕ) (s : RegisterState R) : Prop where
  ordinal : s.bank layout.ordinal = (i : ℚ)
  remaining : s.bank layout.remaining = ((size - i : ℕ) : ℚ)
  one : s.bank layout.one = 1
  zero : s.bank layout.zero = 0

def advance (layout : VisitLayout R) : List (Instruction R) :=
  [⟨.sub, layout.remaining, layout.one, layout.remaining⟩,
   ⟨.add, layout.ordinal, layout.one, layout.ordinal⟩]

omit [Fintype R] in
theorem advance_other (layout : VisitLayout R) (s : RegisterState R) (r : R)
    (hOrdinal : r ≠ layout.ordinal) (hRemaining : r ≠ layout.remaining) :
    (sequenceResult (advance layout) s).bank r = s.bank r := by
  simp [advance, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
    Function.update_of_ne, hOrdinal, hRemaining]

omit [Fintype R] in
theorem advance_counter (layout : VisitLayout R) (s : RegisterState R) {size i : ℕ}
    (inRange : i < size) (h : CounterAt layout size i s) :
    CounterAt layout size (i + 1) (sequenceResult (advance layout) s) := by
  have subtraction : size - (i + 1) = size - i - 1 := by omega
  have positive : 1 ≤ size - i := by omega
  constructor
  · simp [advance, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_of_ne,
      layout.ordinal_ne_remaining, layout.one_ne_remaining, h.ordinal, h.one]
  · simp [advance, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_of_ne,
      layout.ordinal_ne_remaining.symm, h.remaining, h.one, subtraction, Nat.cast_sub positive]
  · exact (advance_other layout s _ layout.one_ne_ordinal layout.one_ne_remaining).trans h.one
  · exact (advance_other layout s _ layout.zero_ne_ordinal layout.zero_ne_remaining).trans h.zero

def visitRoutine (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (compute : Routine (Alphabet solver R)) :
    Routine (StreamAlphabet solver R) :=
  (routine solver (compute.followedBy (RationalRegisters.routine solver (advance layout))) layout.field).followedBy
    (withStream solver (RationalRegisters.routine solver (RegisterReset.code layout.zero layout.scratch)))

def visitResult (layout : VisitLayout R) (computed : RegisterState R) : RegisterState R :=
  sequenceResult (RegisterReset.code layout.zero layout.scratch) (sequenceResult (advance layout) computed)

def visitTime (solver : KhachiyanBinarySolver) (layout : VisitLayout R) (computeTime W : ℕ) : ℕ :=
  let A := listHeight 2 W
  let reset := (RegisterReset.code layout.zero layout.scratch).length
  (computeTime + (2 * stepBudget solver A + 1) + (8 * A + 16)) +
    (reset * stepBudget solver (listHeight reset A) + 1)

omit [Fintype R] in
theorem visitResult_keeps (layout : VisitLayout R) (computed : RegisterState R) (hZero : computed.bank layout.zero = 0)
    (r : R) (kept : r ∉ layout.scratch) (hOrdinal : r ≠ layout.ordinal) (hRemaining : r ≠ layout.remaining) :
    (visitResult layout computed).bank r = computed.bank r := by
  have z := (advance_other layout computed _ layout.zero_ne_ordinal layout.zero_ne_remaining).trans hZero
  unfold visitResult
  rw [(RegisterReset.output layout.zero layout.scratch _ z).1]
  simpa only [kept, ite_false] using advance_other layout computed r hOrdinal hRemaining

structure VisitExecution (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (compute : Routine (Alphabet solver R)) (start computed : RegisterState R) (previous : List Bool)
    (value : ℚ) (size i computeTime W B : ℕ) where
  run : (visitRoutine solver layout compute).Runs (store solver start previous)
    (store solver (visitResult layout computed) ((encodeRational value).reverse ++ previous))
    (visitTime solver layout computeTime W)
  counter : CounterAt layout size (i + 1) (visitResult layout computed)
  fits : BankFits B (visitResult layout computed)

def visitInTime (solver : KhachiyanBinarySolver) (layout : VisitLayout R)
    (compute : Routine (Alphabet solver R)) (start computed : RegisterState R) (previous : List Bool)
    {value : ℚ} {size i computeTime W B : ℕ}
    (computeRun : compute.Runs (memory solver start) (memory solver computed) computeTime)
    (height : BankFits W computed) (hValue : computed.bank layout.field = value)
    (counter : CounterAt layout size i computed) (inRange : i < size)
    (zeroFits : BernsteinRatHeight 0 B)
    (retainedFits : ∀ r ∉ layout.scratch,
      BernsteinRatHeight ((sequenceResult (advance layout) computed).bank r) B) :
    VisitExecution solver layout compute start computed previous value size i computeTime W B := by
  let advanced := sequenceResult (advance layout) computed
  have step := fixedListInTime solver (advance layout) computed height
  have stepFits : BankFits (listHeight 2 W) advanced := (fixedList_bounds (advance layout) computed height).2
  have counts := advance_counter layout computed inRange counter
  have valueAt : advanced.bank layout.field = value :=
    (advance_other layout computed _ layout.field_ne_ordinal layout.field_ne_remaining).trans hValue
  have emit := inTime solver (compute.followedBy (RationalRegisters.routine solver (advance layout))) layout.field
    start advanced previous (Routine.followedByInTime _ _ computeRun step)
  simp only [valueAt] at emit
  have word : (encodeRational value).length ≤ 4 * listHeight 2 W + 7 := by
    rw [← valueAt]
    simpa only [encodeRational_length, bernsteinRatBitLength] using (stepFits.values layout.field).bitLength_le
  have charge : 2 * (encodeRational value).length + 2 ≤ 8 * listHeight 2 W + 16 := by omega
  have hEmit := enlargeTime emit (Nat.add_le_add_left charge (computeTime + (2 * stepBudget solver (listHeight 2 W) + 1)))
  have clear := RegisterReset.inTime solver layout.zero layout.scratch advanced stepFits
  have run := Routine.followedByInTime _ _ hEmit
    (withStreamInTime solver _ _ _ ((encodeRational value).reverse ++ previous) clear)
  have kept := (RegisterReset.output layout.zero layout.scratch advanced counts.zero).1
  refine ⟨run, ?_, RegisterReset.outputFits layout.zero layout.scratch advanced counts.zero zeroFits retainedFits⟩
  change CounterAt layout size (i + 1)
    (sequenceResult (RegisterReset.code layout.zero layout.scratch) advanced)
  constructor
  · simpa only [kept, layout.ordinal_kept, ite_false] using counts.ordinal
  · simpa only [kept, layout.remaining_kept, ite_false] using counts.remaining
  · simpa only [kept, layout.one_kept, ite_false] using counts.one
  · simpa only [kept, layout.zero_kept, ite_false] using counts.zero

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
