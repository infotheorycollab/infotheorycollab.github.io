import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent

open MeasureTheory Filter
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Positive finite mean of the actual nonnegative gain law makes the
supporting-tangent coefficient strictly positive. -/
theorem gaussian_gain_slope_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s)
    (hmean : 0 < ∫ s, s ∂μ) {P : ℝ} (hP : 0 ≤ P) :
    0 < ∫ s, s/(1+s*P) ∂μ := by
  have hi := gaussian_gain_slope_integrable μ hμ hpos hP
  have hn : 0 ≤ᵐ[μ] (fun s : ℝ => s/(1+s*P)) := by
    filter_upwards [hpos] with s hs
    exact div_nonneg hs (by positivity)
  have hnint := integral_nonneg_of_ae hn
  by_contra h
  have hz : (∫ s, s/(1+s*P) ∂μ) = 0 := le_antisymm (le_of_not_gt h) hnint
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  have hs : id =ᵐ[μ] 0 := by
    filter_upwards [hpos, hae] with s hs hslope
    change s = 0
    have hd : 1+s*P ≠ 0 := by positivity
    exact (div_eq_zero_iff).mp hslope |>.resolve_right hd
  have hm : (∫ s, s ∂μ) = 0 := by
    have := integral_congr_ae hs
    simpa using this
  linarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_slope_pos).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_slope_pos depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
