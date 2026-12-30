import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPositiveMinimum
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdTargets

/-! # Turn a completed positive-minimum scan into the exact canonical source cutoff -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum

open RationalRegisters ReducerThresholdTargets

variable {R : Type} [DecidableEq R]

/-- The active-table scan uses the same positive fallback as the estimator. -/
def completed (one best : R) (s : RegisterState R) : RegisterState R := replaceZero s one best

private theorem selected_or_one (one best : R) (s : RegisterState R) (hOne : s.bank one = 1) :
    (completed one best s).bank best = if s.bank best = 0 then 1 else s.bank best := by
  simp only [completed, replaceZero_target, hOne]

theorem completedSource_exact {one best difference : R} (hOneBest : one ≠ best) (hOneDiff : one ≠ difference)
    (hBD : best ≠ difference) (sources : List (Source best difference)) (s : RegisterState R)
    (hOne : s.bank one = 1) (hStart : s.bank best = 0) :
    (completed one best (scanState sources s)).bank best = leastPositiveOrOne (sources.map fun f => s.bank f.val) := by
  have h := (scanState_other hOneBest hOneDiff sources s).trans hOne
  rw [selected_or_one _ _ _ h]
  exact scanState_minimum hBD sources s hStart

theorem completedDistortions_exact (first second : R) {one best difference : R}
    (left right : List (Source best difference)) (s : RegisterState R)
    (hOneBest : one ≠ best) (hOneDiff : one ≠ difference) (hBD : best ≠ difference)
    (hSecondBest : second ≠ best) (hSecondDiff : second ≠ difference)
    (hOne : s.bank one = 1) (hStart : s.bank best = 0) :
    (completed one best (activeScanState second right (activeScanState first left s))).bank best =
      leastPositiveOrOne (((if s.bank first = 0 then left else []) ++
        (if s.bank second = 0 then right else [])).map fun f => s.bank f.val) := by
  rw [activeDistortions_state first second left right s hSecondBest hSecondDiff]
  exact completedSource_exact hOneBest hOneDiff hBD _ s hOne hStart

/-- Physically install the fallback word only for the surviving zero sentinel. -/
def completeInTime (solver : KhachiyanBinarySolver) {one best : R} (separate : one ≠ best) (s : RegisterState R) :
    (replacementRoutine solver separate).Runs (memory solver s) (memory solver (completed one best s))
      ((encodeRational (s.bank best)).length + 2 * (encodeRational (s.bank one)).length + 6) :=
  replacementInTime solver separate s

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerPositiveMinimum
