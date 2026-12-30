import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityEndpoints
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusUpper
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusLeafLower
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingAsymptotics

/-! The collision-aware fading bounds and fourth-order asymptotics for LSI capacity. -/

open Asymptotics Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

theorem fadingLSI_upper (hm : 6 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m ≤ fadingUpperBound p := by
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ m) _ hp₀ hp₁]
  exact fadingTorus_upper hm hp₀ hp₁

theorem fadingLSI_leafSquare_lower (hm : 5 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingLeafSquareBound p ≤ fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m := by
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ m) _ hp₀ hp₁]
  exact fadingTorusLeafSquare_expected_lower hm hp₀ hp₁

theorem fadingLSI_combined_periodic_lower (hm : 8 ≤ m) (hdiv : 4 ∣ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    max (fadingLeafSquareBound p) (fadingStripeBound p) ≤
      fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m := by
  refine max_le (fadingLSI_leafSquare_lower (by omega) hp₀ hp₁) ?_
  obtain ⟨k,rfl⟩ := hdiv
  letI : NeZero k := ⟨by omega⟩
  exact fadingLSI_stripe_periodic_lower k p hp₀ hp₁

theorem fadingLSI_fourth_order (hm : 6 ≤ m) :
    (fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m - fadingThroughputTaylor p) =O[𝓝[>] 0]
      (fun p : ℝ => p^5) := by
  apply fadingThroughput_expansion
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  exact ⟨fadingLSI_leafSquare_lower (by omega) hp.1.le hp.2.le, fadingLSI_upper hm hp.1.le hp.2.le⟩

theorem fadingLSI_ratio_expansion_of_noLsi (hm : 6 ≤ m) (normalizedBaseline : ℝ → ℝ)
    (hb : normalizedBaseline =ᶠ[𝓝[>] (0 : ℝ)] fadingNoLsiEnvelope) :
    (fun p => fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m / normalizedBaseline p -
      fadingRatioTaylor p) =O[𝓝[>] 0] (fun p : ℝ => p^4) := by
  apply fadingThroughput_ratio_expansion _ _ ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  exact ⟨fadingLSI_leafSquare_lower (by omega) hp.1.le hp.2.le, fadingLSI_upper hm hp.1.le hp.2.le⟩

open Lean Elab Command in
run_cmd do
  for n in [``fadingLSI_upper, ``fadingLSI_leafSquare_lower,
      ``fadingLSI_combined_periodic_lower, ``fadingLSI_fourth_order,
      ``fadingLSI_ratio_expansion_of_noLsi] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
