import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldCounter
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamExecution

/-! # Initialize the actual serializer counter directly from the LP headers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer

variable {R : Type} [DecidableEq R] [Fintype R]

structure CounterLayout (R : Type) where
  visit : VisitLayout R
  view : LPFieldCounter.Register ↪ R
  ordinal : view .ordinal = visit.ordinal
  remaining : view .remaining = visit.remaining
  one : view .one = visit.one
  zero : visit.zero ∉ Set.range view

private def counterState (layout : CounterLayout R) (s : RegisterState R) : RegisterState LPFieldCounter.Register :=
  ⟨fun r => s.bank (layout.view r), s.held⟩

noncomputable def initialized (layout : CounterLayout R) (s : RegisterState R) : RegisterState R :=
  installed layout.view s.bank (sequenceResult LPFieldCounter.initializeCounter (counterState layout s))

private def counterRoutine (solver : KhachiyanBinarySolver) (layout : CounterLayout R) :
    Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver layout.view)
    (RationalRegisters.routine solver LPFieldCounter.initializeCounter)

def startMatrixRoutine (solver : KhachiyanBinarySolver) (layout : CounterLayout R) :
    Routine (StreamAlphabet solver R) := withStream solver (counterRoutine solver layout)

def startMatrixTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  5 * stepBudget solver (listHeight 5 B) + 1

def startMatrixWidth (B : ℕ) : ℕ := B + listHeight 5 B

omit [DecidableEq R] [Fintype R] in
theorem initialized_other (layout : CounterLayout R) (s : RegisterState R) {r : R} (outside : r ∉ Set.range layout.view) :
    (initialized layout s).bank r = s.bank r :=
  installed_other layout.view _ _ outside

noncomputable def startMatrixInTime (solver : KhachiyanBinarySolver) (layout : CounterLayout R) (lp : EncodedRationalLP)
    (s : RegisterState R) {B : ℕ} (fit : BankFits B s)
    (vars : s.bank (layout.view .variables) = (lp.numVariables : ℚ))
    (rows : s.bank (layout.view .constraints) = (lp.numConstraints : ℚ))
    (one : s.bank layout.visit.one = 1) (zero : s.bank layout.visit.zero = 0) :
    (startMatrixRoutine solver layout).Runs (store solver s (LPStreamAppend.headerBuffer lp))
      (store solver (initialized layout s) (LPStreamAppend.headerBuffer lp)) (startMatrixTime solver B) ×
      PLift (CounterAt layout.visit lp.entries.length 0 (initialized layout s) ∧
        BankFits (startMatrixWidth B) (initialized layout s)) := by
  let z := counterState layout s
  let code := LPFieldCounter.initializeCounter
  let next := sequenceResult code z
  have zFit : BankFits B z := ⟨fun r => fit.values (layout.view r), fit.held⟩
  have hOne : z.bank .one = 1 := by change s.bank (layout.view .one) = _; rwa [layout.one]
  have values := LPFieldCounter.initialize_exact lp z vars rows hOne
  have len : code.length = 5 := rfl
  have localRun := fixedListInTime solver code z zFit
  have enlarged := registerRunFromInTime solver layout.view (RationalRegisters.routine solver code) s localRun
    (fun _ => rfl) rfl
  have run := withStreamInTime solver _ _ _ (LPStreamAppend.headerBuffer lp) enlarged
  have limit : BankFits (listHeight 5 B) next := by
    simpa only [len] using (fixedList_bounds code z zFit).2
  have copied (r : LPFieldCounter.Register) :
      (initialized layout s).bank (layout.view r) = next.bank r := installed_at layout.view _ _ _
  have nextOne : next.bank .one = 1 := by
    simp [next, code, sequenceResult_bank, LPFieldCounter.initializeCounter, Instruction.execute, AtanhOperation.eval, hOne]
  refine ⟨by simpa only [startMatrixRoutine, counterRoutine, startMatrixTime, len, initialized, code, z] using run, ⟨?_, ?_⟩⟩
  · constructor
    · rw [← layout.ordinal, copied]
      exact values.2.2.2
    · rw [← layout.remaining, copied, Nat.sub_zero]
      exact values.2.2.1
    · rw [← layout.one, copied]
      exact nextOne
    · exact (initialized_other layout s layout.zero).trans zero
  · refine ⟨?_, fun side => (limit.held side).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_add_left (listHeight 5 B) B)) 7)⟩
    intro r
    by_cases used : r ∈ Set.range layout.view
    · obtain ⟨c, rfl⟩ := used
      rw [copied]
      exact (limit.values c).mono (Nat.le_add_left _ _)
    · rw [initialized_other layout s used]
      exact (fit.values r).mono (Nat.le_add_right _ _)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldProducer
