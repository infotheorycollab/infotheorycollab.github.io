import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures

/-! # Kernel verification of the center entropy in the rational upper certificate -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds (log2Lower log2Enclosure_bounds)

private def centerUpperDyadic : ℚ := 454933488562315259961015489363323226673549742877 / 2 ^ 160

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem centerLogComparison : (3 / 2 - centerUpperDyadic) * (4 / 3) ≤ log2Lower 170 3 := by
  decide +kernel

/-- The center entropy is below the actual 160-bit upper endpoint used for the
printed strict-separation witness. -/
theorem leftReceiverInfo_half_le_certificate_dyadic :
    leftReceiverInfo (1 / 2) ≤ 454933488562315259961015489363323226673549742877 / 2 ^ 160 := by
  have hc : (centerUpperDyadic : ℝ) = 454933488562315259961015489363323226673549742877 / 2 ^ 160 := by
    norm_num [centerUpperDyadic]
  rw [← hc]
  have hRat : (3 / 2 - (centerUpperDyadic : ℝ)) * (4 / 3) ≤ (log2Lower 170 3 : ℝ) := by
    have hCast : (((3 / 2 - centerUpperDyadic) * (4 / 3) : ℚ) : ℝ) ≤ (log2Lower 170 3 : ℝ) :=
      Rat.cast_le.mpr centerLogComparison
    push_cast at hCast
    exact hCast
  have hReal : (log2Lower 170 3 : ℝ) ≤ BsscRtdMartonPoint.L3 := by
    simpa using (log2Enclosure_bounds 170 (q := 3) (by norm_num)).1
  have hEntropy : leftReceiverInfo (1 / 2) = 3 / 2 - 3 / 4 * BsscRtdMartonPoint.L3 := by
    unfold leftReceiverInfo
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    unfold binaryEntropy
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      BsscRtdMartonPoint.nl_quarter, BsscRtdMartonPoint.nl_three_quarters]
    ring
  rw [hEntropy]
  linarith only [hRat.trans hReal]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_half_le_certificate_dyadic
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
