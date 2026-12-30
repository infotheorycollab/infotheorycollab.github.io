import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityBounds
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIRelativeSeam
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingRatioFiniteSide

/-! The small-fading ratio of the two operational one-hop capacities. -/

open Asymptotics Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {m : ℕ} [NeZero m]

/-- When the C4 period divides the side, the ratio of uniform capacities
has the printed Taylor expansion. -/
theorem fadingCapacityRatio_period_five (hm : 6 ≤ m) (hm₅ : 5 ∣ m) :
    (fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p / fadingNoLsiUniformCapacity m p -
      fadingRatioTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^4) := by
  have hd := (fadingMeanDistance_pos (show 3 ≤ m by omega)).ne'
  have h := fadingLSI_ratio_expansion_of_noLsi hm _
    (fadingNoLsiUniformCapacity_eventually_envelope (show 3 ≤ m by omega) hm₅)
  simpa only [mul_div_mul_right _ _ hd] using h

/-- For all finite square sides at least six, the loss to the idle seam
changes the expansion by a uniform additive upper correction of 24/m. -/
theorem fadingCapacityRatio_finiteSide (hm : 6 ≤ m) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝[>] (0 : ℝ),
      fadingRatioTaylor p - C*p^4 ≤
        fadingLSIUniformCapacity (by omega : 2 ≤ m) p / fadingNoLsiUniformCapacity m p ∧
      fadingLSIUniformCapacity (by omega : 2 ≤ m) p / fadingNoLsiUniformCapacity m p ≤
        fadingRatioTaylor p + C*p^4 + 24/(m : ℝ) := by
  let throughput := fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m
  let baseline := fun p => fadingNoLsiUniformCapacity m p * twoHopMeanDistance m
  have hd := (fadingMeanDistance_pos (show 3 ≤ m by omega)).ne'
  have hs : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      fadingLeafSquareBound p ≤ throughput p ∧ throughput p ≤ fadingUpperBound p := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact ⟨fadingLSI_leafSquare_lower (by omega) hp.1.le hp.2.le, fadingLSI_upper hm hp.1.le hp.2.le⟩
  have hn : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 ≤ throughput p := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    dsimp only [throughput]
    rw [fadingLSIUniformCapacity_eq_expected (show 3 ≤ m by omega) _ hp.1.le hp.2.le]
    unfold fadingExpectedMatching fadingExpectation
    exact div_nonneg (Finset.sum_nonneg fun ω _ =>
      mul_nonneg (fadingBondMass_nonneg hp.1.le hp.2.le ω) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h := fadingThroughput_ratio_finiteSide hm throughput baseline hs hn
    (fadingNoLsiUniformCapacity_eventually_seam_envelope (show 3 ≤ m by omega))
  simpa only [throughput, baseline, mul_div_mul_right _ _ hd] using h

open Lean Elab Command in
run_cmd do
  for n in [``fadingCapacityRatio_period_five, ``fadingCapacityRatio_finiteSide] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
