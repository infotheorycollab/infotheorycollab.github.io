import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateOriginalCertificate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateOneLetterMachine

/-! # Error and time of the direct singleton estimate -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open Turing
open RateReplyFromSource (ValidData)

theorem theorem5_one_letter_time (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : I.k = 1) (hl : I.l = 1) (data : ValidData I) :
    Nonempty (TM2OutputsInTime oneLetterMachine I.binaryEncoding (some (encodeRational (0 : ℚ)))
      (I.binaryEncoding.length + oneLetterTimeOffset)) ∧
    withinTolerance I (by omega) (by omega) data 0 := by
  have exactZero : I.solve solver = 0 := by
    simp [RationalTwoWayInput.solve, hk, hl]
  refine ⟨⟨oneLetterOutputsInTime I.binaryEncoding⟩, ?_⟩
  simpa only [withinTolerance, exactZero] using
    I.solve_error solver (by omega) (by omega) data.nonnegative data.mass data.distortion₁ data.distortion₂
      data.diagonal₁ data.diagonal₂ data.targets data.tolerance data.tolerance_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
