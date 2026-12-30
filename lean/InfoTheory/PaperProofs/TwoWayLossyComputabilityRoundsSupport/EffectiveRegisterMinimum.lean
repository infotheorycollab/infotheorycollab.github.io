import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerSelection
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Timed minimum of two stored Bayes scores -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterMinimum

open StateTransition TimedTransducer

variable {R : Type} [DecidableEq R]

structure Layout (R : Type) where
  candidate : R
  best : R
  comparison : R
  candidate_ne_best : candidate ≠ best
  comparison_ne_candidate : comparison ≠ candidate
  comparison_ne_best : comparison ≠ best

private def difference (layout : Layout R) : List (Instruction R) :=
  [⟨.sub, layout.best, layout.candidate, layout.comparison⟩]

def output (layout : Layout R) (s : RegisterState R) : RegisterState R :=
  let compared := sequenceResult (difference layout) s
  if 0 ≤ compared.bank layout.comparison then replaceRegister compared layout.candidate layout.best else compared

private theorem comparison_value (layout : Layout R) (s : RegisterState R) :
    (sequenceResult (difference layout) s).bank layout.comparison = s.bank layout.best - s.bank layout.candidate := by
  simp [difference, sequenceResult_bank, Instruction.execute, AtanhOperation.eval]

private theorem comparison_other (layout : Layout R) (s : RegisterState R) (r : R) (h : r ≠ layout.comparison) :
    (sequenceResult (difference layout) s).bank r = s.bank r := by
  simp [difference, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_of_ne h]

theorem best_exact (layout : Layout R) (s : RegisterState R) :
    (output layout s).bank layout.best = min (s.bank layout.best) (s.bank layout.candidate) := by
  by_cases replace : s.bank layout.candidate ≤ s.bank layout.best
  · simp [output, comparison_value, sub_nonneg.mpr replace, replaceRegister,
      comparison_other layout s _ layout.comparison_ne_candidate.symm, min_eq_right replace]
  · have skip : ¬0 ≤ s.bank layout.best - s.bank layout.candidate := fun h => replace (sub_nonneg.mp h)
    simp [output, comparison_value, skip, comparison_other layout s _ layout.comparison_ne_best.symm,
      min_eq_left (le_of_not_ge replace)]

theorem preserve (layout : Layout R) (s : RegisterState R) (r : R)
    (comparison : r ≠ layout.comparison) (best : r ≠ layout.best) : (output layout s).bank r = s.bank r := by
  simp only [output]
  split <;> simp [replaceRegister, Function.update_of_ne best, comparison_other layout s r comparison]

variable [Fintype R]

def routine (solver : KhachiyanBinarySolver) (layout : Layout R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (difference layout)).followedBy
    (selectRegister solver layout.comparison layout.candidate layout.best layout.candidate_ne_best)

theorem fits (layout : Layout R) (s : RegisterState R) {B : ℕ} (height : BankFits B s) :
    BankFits (listHeight 1 B) (output layout s) := by
  have compare : BankFits (listHeight 1 B) (sequenceResult (difference layout) s) :=
    (fixedList_bounds (difference layout) s height).2
  simp only [output]
  split
  · refine ⟨?_, compare.held⟩
    intro r
    by_cases h : r = layout.best
    · subst r
      simpa [replaceRegister] using compare.values layout.candidate
    · simpa [replaceRegister, Function.update_of_ne h] using compare.values r
  · exact compare

def time (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (stepBudget solver (listHeight 1 B) + 1) + (12 * listHeight 1 B + 27)

/-- Compare the stored candidate and best score. Copying the smaller score
preserves the candidate's canonical word. -/
def inTime (solver : KhachiyanBinarySolver) (layout : Layout R) (s : RegisterState R) {B : ℕ} (height : BankFits B s) :
    (routine solver layout).Runs (memory solver s) (memory solver (output layout s)) (time solver B) := by
  let u := sequenceResult (difference layout) s
  have compared : BankFits (listHeight 1 B) u := (fixedList_bounds (difference layout) s height).2
  have setup := fixedListInTime solver (difference layout) s height
  have choose := selectRegisterInTime solver layout.comparison layout.candidate_ne_best u
  have wBest : (encodeRational (u.bank layout.best)).length ≤ 4 * listHeight 1 B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (compared.values layout.best).bitLength_le
  have wCandidate : (encodeRational (u.bank layout.candidate)).length ≤ 4 * listHeight 1 B + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using (compared.values layout.candidate).bitLength_le
  have run := Routine.followedByInTime _ _ setup choose
  have copyTime : (encodeRational (u.bank layout.best)).length +
      2 * (encodeRational (u.bank layout.candidate)).length + 6 ≤ 12 * listHeight 1 B + 27 := by omega
  exact enlargeTime run (by
    have length : (difference layout).length = 1 := rfl
    simpa only [time, length, Nat.one_mul, u] using Nat.add_le_add_left copyTime (stepBudget solver (listHeight 1 B) + 1))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.RegisterMinimum
